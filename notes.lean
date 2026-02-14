import Mathlib.tactic

noncomputable section
namespace math

/-- Set. -/
axiom Set : Type

/-- Membership. -/
axiom membership : Set → Set → Prop

/-- Enabling X ∈ Y notation -/
instance : Membership Set Set where
  mem := membership

example {a b : Set} : membership a b = (a ∈ b) := by
  change membership a b = (membership b a)

/-- Define subset in terms of membership -/
@[simp]
abbrev subset (A B : Set) : Prop :=
  ∀ x, x ∈ A → x ∈ B

/-- Enable ⊆ notation for subset -/
instance : HasSubset Set where
  Subset := subset

/-- theorem for rewriting ⊆ notation into its full form -/
theorem subset_def {A B : Set} : (A ⊆ B) ↔ subset A B := by rfl

/- transitivity -/
@[trans, simp]
theorem subset_trans {A B C : Set} : A ⊆ B → B ⊆ C → A ⊆ C := by
  rintro h₁ h₂
  -- simp_all [subset_def] suffices, this is simple logic
  rw [subset_def, subset] at h₁ h₂ ⊢
  rintro x x_in_A
  exact h₂ x (h₁ x x_in_A)

/-- Axiom of Extensionality -/
axiom extensionality (A B : Set) : (A = B) ↔ ∀ x, (x ∈ A) ↔ (x ∈ B)

/-- `ext x` turns A = B into a proof that every element in A is in B and vice versa -/
@[ext]
theorem ext_set {A B : Set} (h : ∀ x, (x ∈ A) ↔ (x ∈ B)) : (A = B) :=
  by simpa [extensionality]

/-- With this, we can now prove a subset theorem for equality -/
theorem subset_antisymm {A B : Set} (h₁ : A ⊆ B) (h₂ : B ⊆ A) : A = B := by
  ext x
  simp_all [subset_def]
  grind only

/-- Axiom of Empty -/
axiom empty : ∃ x : Set, ∀ y : Set, ¬(y ∈ x)

/-- Defining ∅ to be this Empty set -/
instance : EmptyCollection Set where
  emptyCollection := Classical.choose empty

/-- ∅ contains no elements -/
@[simp]
theorem mem_empty_iff_false (x : Set) : x ∈ (∅ : Set) ↔ False :=
  ⟨Classical.choose_spec empty x, False.elim⟩

/-- S ≠ ∅ implies there exists some element in S -/
theorem not_empty_iff_exists_elem (S : Set) : S ≠ ∅ ↔ ∃ x, x ∈ S := by
  constructor
  · rintro is_not_empty
    by_contra! hp
    have : S = ∅ := by ext x; simp_all
    contradiction
  · rintro ⟨x, h⟩
    by_contra hp
    simp_all

/-- no element exists in S implies S = ∅ -/
theorem empty_iff_not_exists_elem (S : Set) : (S = ∅) ↔ (∀ x, x ∉ S) := by
  apply not_iff_not.mp; simp_all [not_empty_iff_exists_elem]

/-- Axiom of Separation -/
axiom separation (S : Set) (P : Set → Prop) : ∃ (T : Set), ∀ x, (x ∈ T) ↔ ((x ∈ S) ∧ P x)

/- Make separation use syntax {x ∈ S : P x} -/
section separation_syntax

def separationSet (S : Set) (P : Set → Prop) : Set :=
  Classical.choose (separation S P)

syntax "{" Lean.Parser.Term.funBinder " ∈ " term " : " term "}" : term

macro_rules
  | `({ $x:funBinder ∈ $S:term : $P:term }) => `(separationSet $S (fun $x => $P))

@[app_unexpander separationSet]
def unexpandSeparation : Lean.PrettyPrinter.Unexpander
  | `($_ $S fun $x => $P) => `({ $x ∈ $S : $P})
  | _ => throw ()
end separation_syntax

/-- member of a separation must be member of original set and satisfy the proposition -/
@[simp]
theorem mem_sep_iff (S : Set) (P : Set → Prop) (x : Set) :
  x ∈ {y ∈ S : P y} ↔ (x ∈ S ∧ P x) := by
  simp [separationSet]
  grind

/- other helpful lemmas -/
@[simp]
theorem subset_sep_iff (S x : Set) (P : Set → Prop) : x ⊆ {y ∈ S : P y} ↔ x ⊆ S ∧ ∀ e ∈ x, P e := by
  simp_all [subset_def]
  grind only
@[simp]
theorem sep_subset_set (S : Set) (P : Set → Prop) : {x ∈ S : P x} ⊆ S := by
  simp_all [subset_def]

/- separation is enough to define intersection -/
@[simp]
abbrev intersectionSet (a b : Set) := {x ∈ a : x ∈ b}

/-- Use ∩ for intersection -/
instance set_intersection_instance : Inter Set where inter a b := intersectionSet a b

/- some helpful lemmas -/
theorem intersection_def (a b : Set) : a ∩ b = intersectionSet a b := by rfl
@[simp]
theorem mem_intersection_iff (a b c : Set) : a ∈ b ∩ c ↔ a ∈ b ∧ a ∈ c := by simp [intersection_def]
/- TODO: FIX todo : fix -/
/- we define A ∩ B = ∅ to be the normal form for disjointness -/
@[simp]
theorem mem_both_disjoint {A B x : Set} (h₂ : x ∈ A) (h₃ : x ∈ B) : A ∩ B ≠ ∅ := by
  rw [not_empty_iff_exists_elem]
  use x
  simp_all

/-- there is no universal set -/
theorem no_universe : ¬∃ (S : Set), ∀ x, x ∈ S := by
  by_contra! hp -- contradiction; assume it exists
  obtain ⟨U, h⟩ := hp -- let the set be U, and h be the hypothesis that everything is in U
  let russell := {x ∈ U : x ∉ x}
  /- If the russell set is a member of itself, it cannot be a member of itself -/
  have mem_no : russell ∈ russell → russell ∉ russell := by
    rintro r_in_r
    rw [mem_sep_iff]
    simp_all
  /- If the russell set is not a member of itself, it must be a member of itself -/
  have no_mem_no : russell ∉ russell → russell ∈ russell := by
    rintro not_in
    rw [mem_sep_iff]
    exact ⟨h russell, not_in⟩
  /- the Russell set is either a member of itself or not -/
  have : russell ∈ russell ∨ russell ∉ russell := by grind only
  grind only -- automate finding the contradiction from here

/-- Axiom of Pairing -/
axiom pairing (a b : Set) : ∃ (X : Set), ∀ y, (y ∈ X ↔ (y = a) ∨ (y = b))

/-- pair a b = {a b} -/
def pair (a b : Set) : Set := Classical.choose (pairing a b)

/-- singleton a = {a} -/
def singleton (a : Set) : Set := Classical.choose (pairing a a)

/- simp lemmas for membership in pair or singleton -/
@[simp]
theorem mem_pair_iff (a b x : Set) : x ∈ pair a b ↔ x = a ∨ x = b :=
  Classical.choose_spec (pairing a b) x
@[simp]
theorem mem_singleton_iff (a x : Set) : x ∈ singleton a ↔ x = a := by
  have := Classical.choose_spec (pairing a a) x
  simp_all [singleton]

/-- Axiom of Union -/
axiom union (S : Set) : ∃ (U : Set), ∀ x, (x ∈ U) ↔ ∃ s ∈ S, x ∈ s

/-- unionSet S = ⋃ S -/
def unionSet (S : Set) := Classical.choose (union S)

/-- Implemention ⋃ S (\bigcup) notation -/
notation:90 "⋃ " S:90 => unionSet S

/-- Keep notation pretty printed for ⋃ -/
@[app_unexpander unionSet]
def unexpandUnion : Lean.PrettyPrinter.Unexpander
  | `($_ $S) => `(⋃ $S)
  | _ => throw ()

/-- a ∪ b = ⋃ {a, b} -/
@[simp]
abbrev biunionSet (a b : Set) := ⋃ (pair a b)

/-- Implementing ∪ notation -/
instance set_union_instance : Union Set where union a b := biunionSet a b

/- simp lemmas for ⋃ (\bigcup) and ∪ (\cup), refered to as union and biunion respectively -/
@[simp]
theorem mem_union_iff (S x : Set) : x ∈ (⋃ S) ↔ ∃ s ∈ S, x ∈ s := Classical.choose_spec (union S) x
@[simp]
theorem mem_biunion_iff (a b x : Set) : x ∈ a ∪ b ↔ x ∈ a ∨ x ∈ b := by
  change x ∈ biunionSet a b ↔ x ∈ a ∨ x ∈ b
  simp
@[simp]
theorem union_same (a : Set) : a ∪ a = a := by ext x; simp

/- helpful lemmas relating subset to biunion, pair, singleton -/
@[simp]
theorem union_subset_iff (a b x : Set) : (a ∪ b) ⊆ x ↔ a ⊆ x ∧ b ⊆ x := by
  simp [subset_def]
  grind only
@[simp]
theorem singleton_subset_iff (a b : Set) : singleton a ⊆ b ↔ a ∈ b := by simp [subset_def]
@[simp]
theorem pair_subset_iff (a b x : Set) : pair a b ⊆ x ↔ a ∈ x ∧ b ∈ x := by simp [subset_def]
@[simp]
theorem singleton_eq_iff_elem_eq {a b} : singleton a = singleton b ↔ a = b := by
  constructor
  · rintro hp
    rw [extensionality] at hp
    simp only [mem_singleton_iff] at hp
    apply (hp a).mp
    rfl
  · simp_all
@[simp]
theorem union_biunion (a b) : (⋃ (a ∪ b)) = (⋃ a) ∪ (⋃ b) := by
  ext x; simp; grind only
@[simp]
theorem sep_biunion (a b) (P : Set → Prop) : {x ∈ (a ∪ b) : P x} =
  {x ∈ a : P x} ∪ {x ∈ b : P x} := by ext x; simp; grind only
@[simp]
theorem biunion_intersection (a b c : Set) : (a ∪ b) ∩ c = (a ∩ c) ∪ (b ∩ c) := by
  ext x; simp; tauto


/-
From pairing and union, we can construct any finite set of elements.
The following allows for notation {e₁, e₂, ..., eₖ} to construct a set of only those elements.
It also makes `singleton a` look like `{a}`.
This is like really cool. like really really cool. i am so proud of my baby.
If set stuff doesn't work, try wrapping it in parenthesis like `({a})`.
-/
section set_builder_syntax
open Lean
open Lean.Elab
open Lean.Elab.Term
open Lean.Meta
open Lean.PrettyPrinter
open Delaborator SubExpr


declare_syntax_cat set_cons
declare_syntax_cat set
syntax (priority := high + 100) "{" set_cons "}" : set
syntax (priority := high + 100) "{" "}" : set
syntax term : set_cons
syntax term ", " set_cons : set_cons
syntax set : term


partial def elab_set_cons :
    Syntax → TermElabM (TSyntax `term)
  -- parenthesis
  | `(set| {}) => `(∅)
  | `(set| {$a:set_cons}) => elab_set_cons a
  | `(set_cons| $a:term) => `(singleton $a)
  | `(set_cons| $a:term, $b:set_cons) => do
    let b ← elab_set_cons b
    `((singleton $a) ∪ $b)
  | _ => do
  throwError "Failed to elaborate expression."

elab e:set : term => do
  elabTerm (← elab_set_cons e) none

/-- Keep notation pretty printed for singleton -/
@[app_unexpander singleton]
def unexpandSingleton : Lean.PrettyPrinter.Unexpander
  | `($_ $S) => `({$S:term})
  | _ => throw ()

/-- delaborator checks whenever we have (singleton x) ∪ (singleton x) -/
partial def delab_set_cons : DelabM (TSyntax `set_cons) := do
  let e ← getExpr
  -- Try to match: (singleton a) ∪ rest
  if e.isAppOf ``Union.union then
    let lhs := e.appFn!.appArg!
    -- Check if LHS is singleton
    if lhs.isAppOfArity ``singleton 1 then
      -- Delaborate the element inside singleton
      let aStx ← withAppFn (withAppArg (withAppArg delab))
      -- Recursively process RHS
      let restStx ← withAppArg delab_set_cons
      -- Build: a, rest
      `(set_cons| $aStx:term, $restStx:set_cons)
    else
      failure
  -- Base case: just singleton a (no more unions)
  else if e.isAppOfArity ``singleton 1 then
    let aStx ← withAppArg delab
    `(set_cons| $aStx:term)
  else
    failure

@[app_delab biunionSet, app_delab Union, app_delab set_union_instance, app_delab Union.union]
def delabSetBuilder : Delab := do
  let stx ← delab_set_cons
  let termStx : TSyntax `term := ⟨← `(set| {$stx})⟩  -- unwrap and rewrap
  `($termStx)

end set_builder_syntax


/-- example demonstration -/
example : {∅, {∅}} ⊆ {∅, {∅}, {∅, {∅}}} := by
  simp

/-- Axiom of Powerset -/
axiom powerset (S : Set) : ∃ (T : Set), ∀ x, ((x ∈ T) ↔ (x ⊆ S))

/- Extracting `powerset` -/
def powersetSet (S : Set) := Classical.choose (powerset S)

/-- Implemention 𝒫 S (\powerset) notation -/
notation (priority := high) "𝒫 " S:100 => powersetSet S

/-- Keep notation pretty printed for 𝒫 -/
@[app_unexpander powersetSet]
def unexpandPowerset : Lean.PrettyPrinter.Unexpander
  | `($_ $S) => `(𝒫 $S)
  | _ => throw ()

/- simp lemmas for `powerset` -/
@[simp]
theorem mem_powerset_iff (S x : Set) : x ∈ 𝒫 S ↔ x ⊆ S := Classical.choose_spec (powerset S) x
@[simp]
theorem subset_powerset_iff (S x : Set) : x ⊆ 𝒫 S ↔ ∀ a ∈ x, a ⊆ S := by simp_all [subset_def]
/-- any separation is a member of the powerset -/
@[simp]
theorem separation_mem_powerset (S : Set) (P : Set → Prop) : {x ∈ S : P x} ∈ 𝒫 S := by
  simp_all
/-- bituple x y = (x, y) is an ordered tuple -/
def bituple (x y : Set) := {{x}, {x, y}}

/- simp lemmas -/
@[simp]
theorem mem_bituple_iff (a b x : Set) : x ∈ bituple a b ↔ x = {a} ∨ x = {a,b} := by simp [bituple]
/- if anyone can make this a lot faster to compile, i would be very happy -/
@[simp]
theorem bituple_injectivity (a b c d : Set) : bituple a b = bituple c d ↔ a = c ∧ b = d := by
  constructor
  · have : ∀ (x y z : Set), ({z} = {x, y}) ↔ x = z ∧ y = z := by
      rintro x y z
      constructor
      · rintro hp
        rw [extensionality] at hp
        have := hp x
        have := hp y
        simp_all
      · simp_all
    have abc : ∀ (x y z : Set), ({x, y} = {x, z}) → y = z := by
      rintro x y z eq
      rw [extensionality] at eq
      have := eq y
      have := eq z
      by_cases hp : z = x
      · simp_all
      · simp_all
    rintro eq
    simp_rw [extensionality, mem_bituple_iff] at eq
    have h₁ := eq ({a})
    have h₂ := eq ({a, b})
    simp_all
    rw [eq_comm] at h₂
    simp_all [eq_comm]
    have : a = c := by cases h₁ <;> simp_all
    constructor
    · assumption
    · simp_all
      cases h₂ with
      | inl hp => simp_all
      | inr hp => simp_all; exact abc c b d hp
  · simp_all

/-- cartesian product is set of bituple a b ∀ a ∈ A, b ∈ B -/
def cartesian (A B : Set) : Set :=
  {p ∈ 𝒫(𝒫(A ∪ B)) : ∃ a ∈ A, ∃ b ∈ B, p = bituple a b}

/-- notation for cartesian product is × (\times, NOT \cross) -/
infixr:65 " × " => cartesian

/- simp lemmas -/
theorem mem_cartesian_iff_bituple (A B x : Set) : x ∈ A × B ↔
  ∃ a ∈ A, ∃ b ∈ B, x = bituple a b := by
  simp_all [cartesian]

@[simp]
theorem bituple_mem_cartesian_iff_mem_sets (A B a b : Set) :
  bituple a b ∈ (A × B) ↔ a ∈ A ∧ b ∈ B := by
  simp_all [mem_cartesian_iff_bituple]
@[simp]
theorem prop_mem_cartesian {a b : Set} {P : Set → Prop} : (∀ x ∈ (a × b), P x) =
  ∀ p q, bituple p q ∈ (a × b) → P (bituple p q) := by
  simp_all [mem_cartesian_iff_bituple]
  grind only
@[simp]
theorem empty_cartesian {a : Set} : (∅ × a) = ∅ := by ext x; revert x; simp
@[simp]
theorem cartesian_empty {a : Set} : (a × ∅) = ∅ := by ext x; revert x; simp
@[simp]
theorem cartesian_subset_cartesian_iff (A B C D : Set) :
  (A × B) ⊆ C × D ↔ (A = ∅ ∨ B = ∅) ∨ (A ⊆ C ∧ B ⊆ D) := by
  simp_all [subset_def, empty_iff_not_exists_elem]
  grind only
@[simp]
theorem biunion_cartesian {a b x : Set} : ((a ∪ b) × x) = (a × x) ∪ (b × x)  := by
  ext x
  simp_all [mem_cartesian_iff_bituple]
  grind only


/-
we define functions using sets of bituples
-/
section function

/-- relation is a set of tuples -/
def relation (S : Set) : Prop := ∀ x ∈ S, ∃ a b, x = bituple a b
/-- domain of a relation is set of first elements of every tuple, but can be defined for anything -/
def domain (S : Set) := {x ∈ (⋃ ⋃ S) : ∃ y ∈ S, ∃ b, y = bituple x b}
/-- range is set of second element -/
def range (S : Set) := {x ∈ (⋃ ⋃ S) : ∃ y ∈ S, ∃ a, y = bituple a x}
/-- function is relation but every domain element has a uniquely mapped range element -/
def function (S : Set) : Prop := relation S ∧ ∀ a b c, bituple a b ∈ S → bituple a c ∈ S → b = c

/--
applying a set as a function to an element
if the set is a relation containing `x`, an arbitrary element in range that `x` maps to is chosen
otherwise, the `∅` is returned
-/
def apply (f x : Set) := by
  by_cases h : ∃ b, bituple x b ∈ f
  · exact Classical.choose h
  · exact ∅

/-- extending function application machinery to Set -/
instance : CoeFun Set (fun _ => Set → Set) where
  coe := apply

/-- Keep notation pretty printed for function application -/
@[app_unexpander apply]
def unexpandApply : Lean.PrettyPrinter.Unexpander
  | `($_ $f $x) => `($f $x)
  | _ => throw ()

/- theorems about when something is a relation or a function -/
theorem union_relation {A B : Set} : relation (A ∪ B) ↔ relation A ∧ relation B := by
  simp [relation]; grind only
theorem subset_relation {A B : Set} (h : A ⊆ B) (h : relation B) : relation A := by
  simp_all [relation, subset_def]

/- theorems about manually constructed functions and calculating domain / range using simp -/
@[simp]
theorem union_domain (A B : Set) : domain (A ∪ B) = (domain A) ∪ (domain B) := by
  ext x
  simp only [domain, mem_biunion_iff, union_biunion, mem_sep_iff]
  -- aesop suffices here but takes forever
  constructor
  · rintro (⟨h₁, y, h₂, ⟨b, hb⟩⟩)
    · cases h₂ with
      | inl hp =>
        simp_all
        left
        constructor
        · exact ⟨{x, b}, ⟨bituple x b, (by assumption), (by simp)⟩, (by simp)⟩
        · use b
      | inr hp =>
        simp_all
        right
        constructor
        · exact ⟨{x, b}, ⟨bituple x b, (by assumption), (by simp)⟩, (by simp)⟩
        · use b
  · rintro (⟨hin, ⟨y, yin, b, bh⟩⟩ | ⟨hin, ⟨y, yin, b, bh⟩⟩)
    · constructor
      · left; assumption
      · use y; simp_all
    · constructor
      · right; assumption
      · use y; simp_all
@[simp]
theorem set_bituple_domain (a b : Set) : domain ({bituple a b}) = {a} := by ext x; simp_all [domain]
theorem mem_domain_if_bituple_mem {a b S : Set} (h : bituple a b ∈ S) : a ∈ domain S := by
  simp [domain]
  constructor
  · use {a, b}
    constructor
    · use bituple a b; simp_all
    · simp
  · use b
@[simp]
theorem union_function (A B : Set) (f₁ : function A) (f₂ : function B)
  (h : (domain A) ∩ (domain B) = ∅) : (function (A ∪ B)) := by
  simp [function]
  constructor
  · exact union_relation.mpr ⟨f₁.1, f₂.1⟩
  · rintro a b c (h₁ | h₁) (h₂ | h₂)
    · exact f₁.2 _ _ _  h₁ h₂
    · have h₁ := mem_domain_if_bituple_mem h₁
      have h₂ := mem_domain_if_bituple_mem h₂
      absurd mem_both_disjoint h₁ h₂ h
      simp
    · have h₁ := mem_domain_if_bituple_mem h₁
      have h₂ := mem_domain_if_bituple_mem h₂
      absurd mem_both_disjoint h₂ h₁ h
      simp
    · exact f₂.2 _ _ _ h₁ h₂




/- theorems about apply, domain, range -/
@[simp]
theorem apply_spec (f x : Set) (h : ∃ b, bituple x b ∈ f) : bituple x (f x) ∈ f := by
  simp_all [apply]
  grind

@[simp]
theorem apply_none (f x : Set) (h : ∀ b, bituple x b ∉ f) : f x = ∅ := by
  simp_all [apply]

/-- If x ∈ domain f, we have bituple x (f x) ∈ f -/
theorem mem_domain_iff_bituple_mem_function (f x : Set) : x ∈ domain f ↔ bituple x (f x) ∈ f := by
  simp_all [domain]
  constructor
  · rintro ⟨_, h⟩
    exact apply_spec f x h
  · rintro mem
    constructor
    · use {x}
      constructor
      · use bituple x (f x)
        simp_all
      · simp
    · use (f x)

/-- if x is in the domain, f x is in the range -/
@[simp]
theorem apply_domain_range {f x} (h : x ∈ domain f) : f x ∈ range f := by
  simp_all [range, mem_domain_iff_bituple_mem_function]
  constructor
  · use {x, f x}
    simp_all
    use bituple x (f x)
    simp_all
  · use x

/-- if f is a function and x is in the domain, f x is the unique element in the range -/
@[simp]
theorem bituple_mem_iff_apply_fun (f x b : Set) (h : function f) (d : x ∈ domain f) :
  bituple x b ∈ f ↔ f x = b := by
  simp_all [function, mem_domain_iff_bituple_mem_function]
  grind only

/- We now define injection and surjection based on apply -/

/-- injection means elements in domain maps to unique element in B, only makes sense for function -/
def injection (S : Set) : Prop := ∀ x y, S x = S y → x = y
/--
surjection means range is the entire set
(note: because of ∅ shenanigans we need preimage ∈ domain)
-/
def surjection (S B : Set) : Prop := ∀ y ∈ B, ∃ x, S x = y ∧ x ∈ domain S
/-- bijection means function maps from domain to range and is invertible -/
def bijection (S A B : Set) : Prop := function S ∧ domain S = A ∧ injection S ∧ surjection S B

/-- theorem that no surjection from set to powerset exists by diagonalization -/
theorem no_surjection_powerset (S : Set) :
  ¬∃ f, function f ∧ surjection f (𝒫 S) ∧ domain f = S := by
  by_contra ⟨f, func, surj, dom⟩ -- say a surjection did exist
  let bx := {x ∈ S : x ∉ f x} -- let us construct the set of all elements where x is not in f x
  obtain ⟨preimage, h⟩ := surj bx (by simp [bx]) -- bx ∈ 𝒫 S, so there exists a preimage
  by_cases hp : preimage ∈ bx -- casework on whether this preimage is in the set it maps to
  · have : preimage ∉ bx := by unfold bx; simp_all -- if preimage ∈ bx we can derive preimage ∉ bx
    contradiction
  · have : preimage ∈ bx := by unfold bx; simp_all -- if preimage ∉ bx we can derive preimage ∈ bx
    contradiction

/-- theorem that no injection from powerset to set exists by diagonalization -/
theorem no_injection_powerset (S : Set) :
  ¬∃ f, function f ∧ injection f ∧ domain f = 𝒫 S ∧ range f = S := by
  by_contra ⟨f, func, inj, dom, ran⟩
  let bx := {x ∈ S : ∀ y ∈ 𝒫 S, f y = x → x ∉ y}
  have : bx ∈ domain f := by unfold bx; simp_all
  have : f bx ∈ range f := by simp [this]
  --#check apply_domain_range (dom ▸ this)
  by_cases hp : f bx ∈ bx
  · have : f bx ∉ bx := by simp_all [bx]
    contradiction
  · have : f bx ∈ bx := by
      change f bx ∈ {x ∈ S : ∀ y ∈ 𝒫 S, f y = x → x ∉ y}
      simp_all
      rintro y _ hp
      rw [inj _ _ hp]
      assumption
    contradiction


end function

/-- define successor of a set as follows -/
def succ (x : Set) := x ∪ {x}
def Inductive (S : Set) : Prop := ∅ ∈ S ∧ ∀ x ∈ S, succ x ∈ S

/-- Axiom of Infinity -/
axiom infinity : ∃ S, Inductive S

/-- the inductive set guaranteed to exist -/
def infinitySet := Classical.choose infinity
theorem inductive_infinitySet : Inductive infinitySet := Classical.choose_spec infinity

/-- minimal inductive set ω (∀ S, Inductive S → w ⊆ S) -/
def ω := {x ∈ infinitySet : ∀ S, Inductive S → x ∈ S}

/-- ω is indeed inductive -/
theorem inductive_ω : Inductive ω := by
  simp [Inductive, ω]
  constructor
  · constructor
    · exact inductive_infinitySet.1
    · rintro S h _
      exact h
  · rintro x x_in_infinity h
    constructor
    · exact inductive_infinitySet.2 x x_in_infinity
    · rintro S hp hpsucc
      exact hpsucc x (h S hp hpsucc)


/- simplification lemmas for ω -/
@[simp]
theorem empty_mem_ω : ∅ ∈ ω := inductive_ω.1
@[simp]
theorem succ_mem_ω {x} (h : x ∈ ω) : succ x ∈ ω := inductive_ω.2 x h

/-- ω can also be defined as the set containing ∅ and anything that is a repeated successor of ∅ -/
theorem mem_ω_iff {x} : x ∈ ω ↔ x = ∅ ∨ ∃ y ∈ ω, x = succ y := by
  constructor
  · rintro x_in_ω
    by_cases hp : x = ∅
    · simp_all
    · right -- if x ≠ ∅ and ¬∃ y, x = succ y, we can construct smaller inductive set {y ∈ ω : x ≠ y}
      by_contra! hc
      let ω' := {y ∈ ω : x ≠ y}
      have : Inductive ω' := by -- the new ω' we created is inductive
        constructor <;> simp_all [ω']
      simp [ω] at x_in_ω
      have := x_in_ω.2 ω' this
      simp [ω'] at this
  · rintro (empty | ⟨y, hp⟩) <;> simp_all

/-- a set is finite if it is in bijection with some set in ω -/
def finite (S : Set) := ∃ n ∈ ω, ∃ f, bijection f S n


example : finite ({∅, {∅, {∅}}}) := by
  rw [finite]
  use succ (succ ∅)
  simp
  use {bituple ∅ ∅, bituple ({∅, {∅}}) ({∅})}
  rw [bijection]
  constructor
  · grind
  · constructor
    · grind
    · rw [injection]
      grind




-- say  a set is inductive if ∅ ∈ S and ∀ x ∈ S, succ x ∈ S
-- ∃ Inductive set (axiom)
-- have omega be the minimal inductive set: omega is inductive and it is a subset of S
-- must exist: let U be inductive, let w = { x in S, x is in every inductive set}...
-- we have defined natural number as element of omega
-- finite means bijection with element in natural
-- bijection from functions from pairs
end math

end
