import Mathlib.Tactic
import Sets.Core.Defs
import Sets.Core.Basic

noncomputable section
namespace ZFC

/-!
### Functions

We first define ordered tuples of two elements (called `bituple`).
Then we define the cartesian product `a ×ˢ b` (\xs).
From this we define relations, functions, function application, so on and so forth.
-/

/-- bituple x y is an ordered tuple -/
def bituple (x y : Set) := {{x}, {x, y}}

@[simp]
theorem mem_bituple_iff (a b x : Set) : x ∈ bituple a b ↔ x = {a} ∨ x = {a,b} := by simp [bituple]

@[simp, grind =]
theorem bituple_inj (a b c d : Set) : bituple a b = bituple c d ↔ a = c ∧ b = d := by
  constructor
  · have hp : ∀ x y z, {x} = {y, z} ↔ x = y ∧ x = z := by
      rintro x y z
      constructor
      · rw [extensionality]
        rintro fn
        have a := fn y
        have b := fn z
        simp at a b
        tauto
      · simp_all
    by_cases h₁ : a = b
    · simp_all only [bituple, biunion_self]; rw [extensionality]; simp_all
    · by_cases h₂ : c = d
      · simp_all only [bituple, biunion_self]
        rw [show {{a}, {a, b}} = {{d}} ↔ {{d}} = {{a}, {a, b}} from eq_comm]
        simp_all
      · rintro eq
        rw [extensionality] at eq
        have h₁ := eq {a}
        have h₂ := eq {a, b}
        simp_all only [mem_bituple_iff, and_false, or_false, single_inj, true_iff, biunion_eq_left,
          single_subset_iff, mem_single_iff, or_true]
        rw [extensionality, extensionality] at h₂; simp_all only [mem_biunion, mem_single_iff]
        have : a = c := by cases h₁ with | inl h₁ => exact h₁ | inr h₁ => exact h₁.1
        cases h₂ with
        | inl h₂ => have := h₂ a; have := h₂ b; simp_all
        | inr h₂ => have := h₂ a; have := h₂ b; simp_all; cases this <;> simp_all
  · simp_all

@[simp]
theorem mem_mem_bituple {a ab c d} (h : ab ∈ bituple c d) (h' : a ∈ ab) : a = c ∨ a = d := by
  simp only [mem_bituple_iff] at h; cases h <;> simp_all

@[simp]
theorem empty_neq_bituple {a b} : ∅ ≠ bituple a b := by
  have : {a} ∈ bituple a b := by simp
  by_contra h; rw [← h] at this; simp at this

/-- cartesian product is set of bituple a b ∀ a ∈ A, b ∈ B -/
def cartesianSet (A B : Set) : Set :=
  {p ∈ 𝒫(𝒫(A ∪ B)) : ∃ a ∈ A, ∃ b ∈ B, p = bituple a b}

/-- notation for cartesian product is ×ˢ (\xs) -/
infixr:80 (priority := high) " ×ˢ " => cartesianSet


theorem mem_cartesian_iff {A B x : Set} : x ∈ A ×ˢ B ↔ ∃ a ∈ A, ∃ b ∈ B, x = bituple a b := by
  simp_all [cartesianSet, bituple]

theorem mem_subset_cartesian_imp {A B S x : Set} (h : S ⊆ A ×ˢ B) (hx : x ∈ S) :
  ∃ a ∈ A, ∃ b ∈ B, x = bituple a b := by
  simp_all [cartesianSet, bituple, subset]

@[simp]
theorem bituple_mem_cartesian_iff {A B a b : Set} : bituple a b ∈ A ×ˢ B ↔ a ∈ A ∧ b ∈ B := by
  simp_all [mem_cartesian_iff]

@[simp]
theorem forall_mem_cartesian {a b : Set} {P : Set → Prop} :
  (∀ x ∈ a ×ˢ b, P x) ↔ ∀ p q, bituple p q ∈ a ×ˢ b → P (bituple p q) := by
  simp_all [mem_cartesian_iff]
  grind only


@[simp]
theorem empty_cartesian {a : Set} : ∅ ×ˢ a = ∅ := by
  ext x; revert x; simp [forall_mem_cartesian]

@[simp]
theorem cartesian_empty {a : Set} : a ×ˢ ∅ = ∅ := by
  ext x; revert x; simp [forall_mem_cartesian]

@[simp]
theorem cartesian_subset_cartesian {A B C D : Set} :
  A ×ˢ B ⊆ C ×ˢ D ↔ (A = ∅ ∨ B = ∅) ∨ (A ⊆ C ∧ B ⊆ D) := by
  simp_all [subset, eq_empty_iff_forall_notMem]
  grind only

@[simp]
theorem cartesian_biunion_left {a b x : Set} : ((a ∪ b) ×ˢ x) = a ×ˢ x ∪ b ×ˢ x := by
  ext x
  simp_all [mem_cartesian_iff]
  grind only

@[simp]
theorem empty_notmem_cartesian {A B : Set} : ∅ ∉ A ×ˢ B := by
  rw [mem_cartesian_iff]; simp

/-- relation is a set of tuples -/
def relation (S : Set) : Prop := ∀ x ∈ S, ∃ a b, x = bituple a b
/-- domain of a relation is set of first elements of every tuple, but can be defined for anything -/
def domain (S : Set) := {x ∈ (⋃ ⋃ S) : ∃ y ∈ S, ∃ b, y = bituple x b}
/-- range is set of second element -/
def range (S : Set) := {x ∈ (⋃ ⋃ S) : ∃ y ∈ S, ∃ a, y = bituple a x}
/-- function is relation but every domain element has a uniquely mapped range element -/
def function (S : Set) : Prop := relation S ∧ ∀ {a b c}, bituple a b ∈ S → bituple a c ∈ S → b = c

@[simp]
theorem domain_bituple {a b} : domain {bituple a b} = {a} := by ext x; simp_all [domain]

@[simp]
theorem range_bituple {a b} : range {bituple a b} = {b} := by ext x; simp_all [range]

theorem bituple_mem_domain {a b S} (h : bituple a b ∈ S) : a ∈ domain S := by
  simp only [domain, ↓existsAndEq, and_true, mem_sep_iff, mem_union_iff]
  exact ⟨⟨{a, b}, ⟨⟨bituple a b, (by simpa)⟩, (by simp)⟩⟩, ⟨b, h⟩⟩

theorem bituple_mem_range {a b S} (h : bituple a b ∈ S) : b ∈ range S := by
  simp only [range, ↓existsAndEq, and_true, mem_sep_iff, mem_union_iff]
  exact ⟨⟨{a, b}, ⟨⟨bituple a b, (by simpa)⟩, (by simp)⟩⟩, ⟨a, h⟩⟩

theorem mem_domain_iff {a S} : a ∈ domain S ↔ ∃ b, bituple a b ∈ S := by
  simp only [domain, ↓existsAndEq, and_true, mem_sep_iff, mem_union_iff, and_iff_right_iff_imp,
    forall_exists_index]; rintro x bax; exact ⟨{a, x}, ⟨⟨bituple a x, (by simpa)⟩, (by simp)⟩⟩

theorem mem_range_iff {b S} : b ∈ range S ↔ ∃ a, bituple a b ∈ S := by
  simp only [range, ↓existsAndEq, and_true, mem_sep_iff, mem_union_iff, and_iff_right_iff_imp,
    forall_exists_index]; rintro x bax; exact ⟨{x, b}, ⟨⟨bituple x b, (by simpa)⟩, (by simp)⟩⟩

theorem domain_subset_iff {S A} : domain S ⊆ A ↔ ∀ a b, (bituple a b ∈ S → a ∈ A) := by
  simp [subset, mem_domain_iff]

theorem subset_domain_iff {S A} : A ⊆ domain S ↔ ∀ a ∈ A, ∃ b, bituple a b ∈ S := by
  simp_all [subset, mem_domain_iff]

theorem domain_eq_iff {S A} : domain S = A ↔ (∀ a b, bituple a b ∈ S → a ∈ A) ∧
  (∀ a ∈ A, ∃ b, bituple a b ∈ S) := by
  rw [subset_antisymm_iff]; simp_all [subset_domain_iff, domain_subset_iff]

theorem range_subset_iff {S B} : range S ⊆ B ↔ ∀ a b, (bituple a b ∈ S → b ∈ B) := by
  simp only [subset, mem_range_iff, forall_exists_index]
  exact Iff.intro (fun h a b => h b a) (fun h x x_1 => h x_1 x)

theorem subset_range_iff {S B} : B ⊆ range S ↔ ∀ b ∈ B, ∃ a, bituple a b ∈ S := by
  simp_all [subset, mem_range_iff]

theorem range_eq_iff {S B} : range S = B ↔ (∀ a b, bituple a b ∈ S → b ∈ B) ∧
  (∀ b ∈ B, ∃ a, bituple a b ∈ S) := by
  rw [subset_antisymm_iff]; simp_all [subset_range_iff, range_subset_iff]

@[simp]
theorem domain_empty : domain ∅ = ∅ := by simp [domain]

@[simp]
theorem range_empty : range ∅ = ∅ := by simp [range]

theorem bituple_mem_imp_mem_domain_range {a b S} (h : bituple a b ∈ S) :
  a ∈ domain S ∧ b ∈ range S := ⟨bituple_mem_domain h, bituple_mem_range h⟩

theorem relation_subset_cartesian {S} (h : relation S) : S ⊆ domain S ×ˢ range S := by
  rintro x x_in_S
  simp_all [relation, mem_cartesian_iff]
  obtain ⟨a, b, hb⟩ := h x x_in_S
  have := bituple_mem_imp_mem_domain_range (hb ▸ x_in_S)
  simp_all

theorem relation_iff_subset_cartesian {S} : relation S ↔ ∃ A B, S ⊆ A ×ˢ B := by
  constructor
  · rintro h; use domain S, range S, relation_subset_cartesian h
  · rintro ⟨A, B, hab⟩
    rintro x x_in_S
    simp only [subset, mem_cartesian_iff] at hab
    have ⟨a, _, b, _, eq⟩ := hab x x_in_S
    use a, b

theorem bituples_mem_function {S a b b'} (h : function S) (hb : bituple a b ∈ S)
  (hb' : bituple a b' ∈ S) : b = b' := by simp_all [function]; grind only

theorem relation_subset {S T} (h : relation S) (h' : T ⊆ S) : relation T := by
  simp_all [relation, subset]

theorem function_subset {S T} (h : function S) (h' : T ⊆ S) : function T := by
  simp_all [function, relation, subset]; grind only

/--
applying a set as a function to an element
if the set is a relation containing `x`, an arbitrary element in range that `x` maps to is chosen
otherwise, the `∅` is returned
-/
def apply (f x : Set) := by
  by_cases h : ∃ b, bituple x b ∈ f
  · exact Classical.choose h
  · exact ∅

/-- Keep notation pretty printed for function application -/
@[app_unexpander apply]
def unexpandApply : Lean.PrettyPrinter.Unexpander
  | `($_ $f $x) => `($f $x)
  | _ => throw ()

/-- extending function application machinery to Set -/
instance : CoeFun Set (fun _ => Set → Set) where
  coe := apply

/-- The image of a set `S` in function `f`. -/
def image (f S : Set) : Set :=
  {y ∈ (⋃ ⋃ f) : ∃ x ∈ S, f x = y}

notation:90 (priority := high) f:90 " '' " s:90 => image f s


def injection (S : Set) := function S ∧ (∀ a a' b, bituple a b ∈ S → bituple a' b ∈ S → a = a')
def surjection (S R : Set) := (function S) ∧ (range S = R)
def bijection (S A B : Set) := function S ∧ domain S = A ∧ injection S ∧ surjection S B
def inverse (S : Set) := {x ∈ (range S) ×ˢ (domain S) : ∃ a b, bituple a b ∈ S ∧ x = bituple b a}
def injection_on (S A B) := injection S ∧ (domain S = A) ∧ (range S ⊆ B)
def surjection_onto (f B : Set) := function f ∧ B ⊆ range f

@[simp]
theorem apply_spec (f x : Set) (h : ∃ b, bituple x b ∈ f) : bituple x (f x) ∈ f := by
  simp_all [apply]
  grind

@[simp]
theorem apply_none (f x : Set) (h : ∀ b, bituple x b ∉ f) : f x = ∅ := by
  simp_all [apply]

@[simp]
theorem apply_fun_bituple {f a b : Set} (h : function f) (h' : bituple a b ∈ f) :
  f a = b := by
  have : ∃! b, bituple a b ∈ f := by use b; simp_all [h.2 _ h']
  simp only [apply, dif_pos this.exists]
  exact (this.unique (Classical.choose_spec this.exists) h')

theorem apply_domain_range {f a : Set} (h : a ∈ domain f) : (f a) ∈ range f := by
  rw [mem_domain_iff] at h
  have := apply_spec _ _ h
  exact bituple_mem_range this

@[simp]
theorem apply_bituple_mem {f a : Set} (h : a ∈ domain f) : bituple a (f a) ∈ f := by
  rw [mem_domain_iff] at h; exact apply_spec f a h

theorem injectionOn_iff {S A B} : injection_on S A B ↔ function S ∧ (domain S = A) ∧
  (∀ a a' b, bituple a b ∈ S → bituple a' b ∈ S → a = a' ∧ a ∈ A ∧ b ∈ B) := by
  simp only [injection_on, injection, range_subset_iff]
  constructor
  · rintro h; simp_all only [true_and]; rintro a a' b hab ha'b; use h.1.2 a a' b hab ha'b;
    use h.2.1 ▸ bituple_mem_domain hab, h.2.2 a b hab
  · rintro h; simp_all only [true_and]
    use (fun a a' b h₁ h₂ => (h.2.2 a a' b h₁ h₂).1); use (fun a b n => (h.2.2 a a b n n).2.2)

theorem range_subset_injectionOn {S A B} (h : injection_on S A B) : range S ⊆ B := by
  simp_all only [injectionOn_iff, range_subset_iff]
  exact fun a b h' => (h.2.2 a a b h' h').2.2


theorem surjectionOnto_iff {S B} : surjection_onto S B ↔
  function S ∧ (∀ b ∈ B, ∃ a, bituple a b ∈ S) := by
  simp_all only [surjection_onto, subset_range_iff]

theorem bijection_iff {S A B} : bijection S A B ↔
  relation S ∧
  (∀ a b b', bituple a b ∈ S → bituple a b' ∈ S → b = b' ∧ a ∈ A ∧ b ∈ B) ∧
  (∀ a a' b, bituple a b ∈ S → bituple a' b ∈ S → a = a') ∧
  (∀ a ∈ A, ∃ b, bituple a b ∈ S) ∧
  (∀ b ∈ B, ∃ a, bituple a b ∈ S) := by
  simp only [bijection, domain_eq_iff, injection, surjection, range_eq_iff]
  constructor
  · rintro ⟨func, ⟨h₁, ⟨_, h₂⟩, ⟨_, h₃, h₄⟩⟩⟩; constructor
    · exact func.1
    constructor
    · rintro a b b' gh₁ gh₂; exact ⟨func.2 gh₁ gh₂, h₁.1 a b gh₁, h₃ a b gh₁⟩
    · use h₂, h₁.2, h₄
  · rintro ⟨rel, func, inj, dom, ran⟩;
    have fh : function S := ⟨rel, fun h₁ h₂ => (func _ _ _ h₁ h₂).1⟩
    use fh, ⟨fun a b h => (func a b b h h).2.1, dom⟩,
      ⟨fh, inj⟩, fh, fun a b h => (func a b b h h).2.2


@[simp]
theorem bituples_mem_injection {a a' b S} (h : injection S) (ha : bituple a b ∈ S)
  (ha' : bituple a' b ∈ S) : a = a' := by simp_all [injection]; grind only

@[simp]
theorem bituples_mem_bijection {a a' b b' S A B} (h : bijection S A B) (h₁ : bituple a b ∈ S)
  (h₂ : bituple a' b' ∈ S) : (a = a') ↔ (b = b') := by
  rw [bijection] at h; constructor
  · rintro rfl; exact bituples_mem_function h.1 h₁ h₂
  · rintro rfl; exact bituples_mem_injection h.2.2.1 h₁ h₂

theorem bituple_mem_inverse_iff {S a b} : bituple a b ∈ inverse S ↔ bituple b a ∈ S := by
  simp only [inverse, mem_sep_iff, bituple_mem_cartesian_iff, bituple_inj, ↓existsAndEq,
    true_and, exists_eq_right', and_iff_right_iff_imp]
  rintro h; exact ⟨bituple_mem_range h, bituple_mem_domain h⟩

theorem apply_injectionOn_range {S A B a} (h : injection_on S A B) (ha : a ∈ A) :
  S a ∈ B := by
  rw [← h.2.1] at ha; have := apply_domain_range ha; have h' := range_subset_injectionOn h
  exact h' _ this


theorem bijection_injectionOn {S A B} (h : bijection S A B) : injection_on S A B := by
  simp_all only [bijection, injection_on, true_and]; rw [h.2.2.2.2]

@[simp]
theorem domain_injectionOn {S A B} (h : injection_on S A B) : domain S = A := h.2.1

@[simp]
theorem apply_bijection_range {S A B a} (h : bijection S A B) (ha : a ∈ A) :
  S a ∈ B := by have := bijection_injectionOn h; exact apply_injectionOn_range this ha

@[simp]
theorem domain_bijection {S A B} (h : bijection S A B) : domain S = A := by exact h.2.1

@[simp]
theorem range_bijection {S A B} (h : bijection S A B) : range S = B := by exact h.2.2.2.2

@[simp]
theorem apply_bituple_mem_injectionOn {S A B a} (h : injection_on S A B) (ha : a ∈ A) :
  bituple a (S a) ∈ S := by rw [← domain_injectionOn h] at ha; exact apply_bituple_mem ha

@[simp]
theorem apply_bituple_mem_bijection {S A B a} (h : bijection S A B) (ha : a ∈ A) :
  bituple a (S a) ∈ S := by rw [← domain_bijection h] at ha; exact apply_bituple_mem ha

@[simp]
theorem relation_inverse {S} : relation (inverse S) := by
  simp [inverse, relation]

theorem bituple_mem_inverse {S a b} : bituple b a ∈ (inverse S) ↔ bituple a b ∈ S := by
  simp only [inverse, mem_sep_iff, bituple_mem_cartesian_iff, bituple_inj, ↓existsAndEq,
    true_and, exists_eq_right', and_iff_right_iff_imp]
  rintro h; simp [bituple_mem_domain h, bituple_mem_range h]

theorem bijection_inverse {S A B} (h : bijection S A B) : (bijection (inverse S) B A) := by
  rw [bijection_iff] at ⊢ h; simp [bituple_mem_inverse]; grind only


/-- `func A B f` is a subset of `A ×ˢ B` where `a ↦ b` if `f a = b` and `b ∈ B`. -/
def func (A B) (f : Set → Set) := {x ∈ A ×ˢ B : ∃ a, x = bituple a (f a) ∧ (f a) ∈ B}

/-- `rel A B f` is a subset of `A ×ˢ B` where `bituple a b ∈ S ↔ a ∈ A ∧ b ∈ B ∧ P a b`. -/
def rel (A B) (P : Set → Set → Prop) := {x ∈ A ×ˢ B : ∃ a b, x = bituple a b ∧ P a b}

/-
Use notation {A → B, a ↦ f a} for building a function.
Use notation {a ∈ A, b ∈ B : P a b} for building a relation
-/
section function_notation

syntax:max "{" term:100 " → " term:max ", " Lean.Parser.Term.funBinder " ↦ " term "}" : term
syntax:max "{" Lean.Parser.Term.funBinder " ∈ " term ", " Lean.Parser.Term.funBinder
  " ∈ " term " : " term "}" : term

macro_rules
  | `({ $a:term → $b:term, $x:funBinder ↦ $f:term }) => `(func $a $b (fun $x => $f))
  | `({ $a:funBinder ∈ $b, $c:funBinder ∈ $d : $P }) => `(rel $b $d (fun $a $c => $P))

@[app_unexpander func]
def unexpandFunc : Lean.PrettyPrinter.Unexpander
  | `($_ $a $b fun $x => $f) => `({ $a → $b, $x ↦ $f})
  | _ => throw ()

@[app_unexpander rel]
def unexpandRel : Lean.PrettyPrinter.Unexpander
  | `($_ $a $b fun $x $y => $f) => `({ $x ∈ $a, $y ∈ $b : $f})
  | _ => throw ()

end function_notation


section rel_simplification

theorem prop_mem_rel {A B x : Set} {R : Set → Set → Prop} (P : Set → Prop)
  (h : x ∈ {a ∈ A, b ∈ B : R a b})
  (Q : ∀ a ∈ A, ∀ b ∈ B, R a b → P (bituple a b)) : P x := by
  simp only [rel, mem_sep_iff, mem_cartesian_iff] at h
  obtain ⟨⟨a, a_in_A, b, b_in_B, x₁⟩, ⟨a', x₂, ii⟩⟩ := h
  simp_all

@[simp]
theorem relation_rel {A B : Set} {R : Set → Set → Prop} :
  relation {a ∈ A, b ∈ B : R a b} := by simp [relation, rel]

@[simp]
theorem bituple_mem_rel_iff {A B x y : Set} {R : Set → Set → Prop} :
  bituple x y ∈ {a ∈ A, b ∈ B : R a b} ↔ x ∈ A ∧ y ∈ B ∧ R x y := by simp_all [rel]; tauto

theorem function_rel {A B : Set} {R : Set → Set → Prop} :
  function {a ∈ A, b ∈ B : R a b} ↔ ∀ a ∈ A, ∀ b ∈ B, ∀ b' ∈ B,
  R a b → R a b' → b = b' := by simp [function]; grind only

theorem domain_rel {A B : Set} {R : Set → Set → Prop} :
  domain {a ∈ A, b ∈ B : R a b} = {a ∈ A : ∃ b ∈ B, R a b} := by
  ext x; simp [mem_domain_iff]

theorem range_rel {A B : Set} {R : Set → Set → Prop} :
  range {a ∈ A, b ∈ B : R a b} = {b ∈ B : ∃ a ∈ A, R a b} := by
  ext x; simp [mem_range_iff]; grind only [#ba8e, #c584, #9d47]

theorem injection_rel {A B : Set} {R : Set → Set → Prop}
  (h : function {a ∈ A, b ∈ B : R a b}) :
  injection {a ∈ A, b ∈ B : R a b} ↔ ∀ a ∈ A, ∀ a' ∈ A, ∀ b ∈ B,
  R a b → R a' b → a = a' := by
    simp [injection]; grind only

theorem surjection_self_rel {A B : Set} {R : Set → Set → Prop} :
  surjection {a ∈ A, b ∈ B : R a b} B ↔
  (function {a ∈ A, b ∈ B : R a b}) ∧ ∀ b ∈ B, ∃ a ∈ A, R a b := by
  simp_all [surjection, range_eq_iff]

theorem bijection_rel {A B : Set} {R : Set → Set → Prop} :
  bijection {a ∈ A, b ∈ B : R a b} A B ↔
  (∀ a ∈ A, ∃ b ∈ B, R a b) ∧ (∀ b ∈ B, ∃ a ∈ A, R a b) ∧
  ∀ a ∈ A, ∀ a' ∈ A, ∀ b ∈ B, ∀ b' ∈ B, R a b → R a' b' → (a = a' ↔ b = b') := by
  constructor
  · rintro ⟨hf, hd, hi, hs⟩
    simp_all [domain_rel, injection_rel hf, surjection_self_rel, function_rel]
    grind only
  · rintro ⟨hd, hr, h⟩
    have : function {a ∈ A, b ∈ B : R a b} := by apply function_rel.mpr; grind only
    simp_all [bijection, domain_rel, surjection_self_rel, injection_rel this]
    grind only


end rel_simplification

/-
Simplifications for `func`.
In normal form, `a ∈ domain {A → B, a ↦ f a}` becomes `a ∈ A ∧ f a ∈ B`
-/
section func_simplification

/--
Essentially induction for functions, given function notation, instead of
proving something on the whole function it suffices to prove it for binary tuples.
-/
theorem prop_mem_func {A B x : Set} {f : Set → Set} (P : Set → Prop)
  (h : x ∈ {A → B, a ↦ f a})
  (Q : ∀ a ∈ A, f a ∈ B → P (bituple a (f a))) : P x := by
  simp only [func, mem_sep_iff, mem_cartesian_iff] at h
  obtain ⟨⟨a, a_in_A, b, b_in_B, x₁⟩, ⟨a', x₂, ii⟩⟩ := h
  simp_all

theorem empty_notmem_func {A B} {f : Set → Set} : ∅ ∉ {A → B, a ↦ f a} := by
  simp_all [func]

theorem bituple_mem_func_iff' {A B a b} {f : Set → Set} :
  bituple a b ∈ {A → B, a ↦ f a} ↔ a ∈ A ∧ b ∈ B ∧ f a = b := by simp_all [func]; grind only

theorem bituple_mem_func_iff {A B a} {f : Set → Set} :
  bituple a (f a) ∈ {A → B, a ↦ f a} ↔ a ∈ A ∧ f a ∈ B := by simp_all [func];

@[simp]
theorem relation_func {A B} {f : Set → Set} : relation {A → B, a ↦ f a} := by
  simp [relation, func]

@[simp]
theorem function_func {A B} {f : Set → Set} : function {A → B, a ↦ f a} := by
  constructor
  · simp
  · simp_all [func]

open Classical in
theorem apply_func {A B a} {f : Set → Set} : {A → B, a ↦ f a} a =
  if a ∈ A ∧ (f a) ∈ B then (f a) else ∅ := by
  by_cases h : a ∈ A ∧ f a ∈ B
  · simp_all only [and_self, ↓reduceIte]
    rw [apply_fun_bituple (by simp)]; simp_all [bituple_mem_func_iff']
  · rw [if_neg h, apply_none]
    simp only [bituple_mem_func_iff', not_and]; rintro b _ _; by_contra hc; simp_all

@[simp]
theorem bituple_func_mem_func {A B a} {f : Set → Set} :
  bituple a ({A → B, a ↦ f a} a) ∈ {A → B, a ↦ f a} ↔
  bituple a (f a) ∈ {A → B, a ↦ f a} := by
  constructor
  · rintro h
    apply bituple_mem_func_iff.mpr
    rw [bituple_mem_func_iff'] at h
    simp_all
  · rintro h
    apply bituple_mem_func_iff'.mpr
    rw [bituple_mem_func_iff] at h
    simp_all [apply_func]

/-@[simp]
theorem domain_func {A B : Set} {f : Set → Set} : domain {A → B, a ↦ f a} = {a ∈ A : f a ∈ B} := by
  ext x; rw [mem_domain_iff, bituple_func_mem_func, bituple_mem_func_iff']; simp_all-/

/-@[simp]
theorem injection_func {A B : Set} {f : Set → Set} : injection {A → B, a ↦ f a} ↔-/

end func_simplification

section composition

/-- Composition of functions : (g ∘ f) x = g (f x) -/
def comp (g f : Set) :=
  {a ∈ domain f, c ∈ range g : ∃ b, bituple a b ∈ f ∧ bituple b c ∈ g}

infixr:90 (priority := high) " ∘ " => comp

variable {f g : Set}

@[simp]
theorem function_comp (hf : function f) (hg : function g) :
  function (g ∘ f) := by
  simp only [comp, function_rel, forall_exists_index, and_imp]
  rintro a ad b br b' br' x btax btxb y btay btyb'
  simp_all [bituples_mem_function hf btax btay]
  simp_all [bituples_mem_function hg btxb btyb']

@[simp]
theorem apply_comp (x) (hf : function f) (hg : function g)
  (wf : range f ⊆ domain g) (h : x ∈ domain f) :
  (g ∘ f) x = g (f x) := by
  have hcopy := h
  rw [mem_domain_iff] at h; obtain ⟨b, bxb⟩ := h
  have fn := function_comp hf hg
  have br : b ∈ range f := bituple_mem_range bxb
  have ⟨c, hc⟩ := mem_domain_iff.mp (wf _ br)
  simp only [apply_fun_bituple hf bxb, apply_fun_bituple hg hc]
  have : bituple x c ∈ g ∘ f := by
    simp_all only [comp, bituple_mem_rel_iff, bituple_mem_range hc, true_and]; use b
  rw [apply_fun_bituple fn this]

@[simp]
theorem bituple_mem_comp_iff (a c) : bituple a c ∈ (g ∘ f) ↔ ∃ b, bituple a b ∈ f ∧
  bituple b c ∈ g := by simp_all [comp, mem_domain_iff, mem_range_iff]; grind only

@[simp]
theorem domain_comp (wf : range f ⊆ domain g) :
  domain (g ∘ f) = domain f := by
  ext x; simp_all [mem_domain_iff, range_subset_iff]; grind only

end composition

theorem bijection_injection {f g A B C} (hf : bijection f A B) (hg : injection_on g B C) :
  injection_on (g ∘ f) A C := by
  simp only [injectionOn_iff]
  use function_comp hf.1 hg.1.1, (by rw [← domain_bijection hf, domain_comp]; rw [
    range_bijection hf,domain_injectionOn hg])
  simp only [bituple_mem_comp_iff, forall_exists_index, and_imp]
  rintro a a' c x hax hxc y ha'y hyc; constructor
  · rw [bituples_mem_injection hg.1 hxc hyc] at hax; rw [bituples_mem_bijection hf hax ha'y]
  · use (domain_bijection hf) ▸ bituple_mem_domain hax,
      (range_subset_injectionOn hg) _ (bituple_mem_range hxc)

theorem injection_bijection {f g A B C} (hf : injection_on f A B) (hg : bijection g B C) :
  injection_on (g ∘ f) A C := by
  have := function_comp hf.1.1 hg.1
  simp only [comp, injection_on, injection_rel this, domain_rel, range_rel]
  constructor
  · rintro a af a' a'f c cr ⟨b, hb₁, hb₂⟩ ⟨b' ,hb₁', hb₂'⟩
    have := bituples_mem_bijection hg hb₂ hb₂'; simp_all only [iff_true]
    exact bituples_mem_injection hf.1 hb₁ hb₁'
  constructor
  · simp only [domain_injectionOn hf, range_bijection hg, sep_eq_self_iff_mem_true]
    rintro a ha; rw [← domain_injectionOn hf, mem_domain_iff] at ha;
    obtain ⟨b, bbh⟩ := ha; have br := bituple_mem_range bbh;
    apply range_subset_injectionOn (hf) at br; rw [← domain_bijection hg, mem_domain_iff] at br
    obtain ⟨c, cch⟩ := br; use c, (by rw [← range_bijection hg]; exact bituple_mem_range cch), b
  · simp [range_bijection hg]


theorem mem_function {x S} (h : function S) (hx : x ∈ S) : ∃ a ∈ domain S, x = bituple a (S a) := by
  have rc := relation_subset_cartesian (h.1)
  obtain ⟨a, a_in_dom, b, b_in_ran, x_eq⟩ := mem_subset_cartesian_imp rc hx
  use a, a_in_dom
  have : bituple a (S a) ∈ S := apply_spec S a (⟨b, x_eq ▸ hx⟩)
  exact (h.2 (x_eq ▸ hx) this) ▸ x_eq

theorem prop_mem_cartesian {A B x} (P : Set → Prop) (h : x ∈ A ×ˢ B)
  (Q : ∀ a ∈ A, ∀ b ∈ B, P (bituple a b)) : P x := by
  rw [mem_cartesian_iff] at h
  obtain ⟨a, a_in_A, b, b_in_B, habx⟩ := h
  exact habx ▸ Q a a_in_A b b_in_B

theorem prop_mem_relation {S x} (P : Set → Prop) (h : x ∈ S) (hr : relation S)
  (Q : ∀ a ∈ domain S, ∀ b ∈ range S, P (bituple a b)) : P x := by
  have := (relation_subset_cartesian hr) x h
  exact prop_mem_cartesian P this Q

theorem prop_mem_function {S x} (P : Set → Prop) (h : x ∈ S) (hr : function S)
  (Q : ∀ a ∈ domain S, P (bituple a (S a))) : P x := by
  obtain ⟨a, ha, xeq⟩ := mem_function hr h
  exact xeq ▸ Q a ha

@[simp]
theorem empty_domain_iff_empty {S} (h : relation S) : (domain S = ∅) ↔ S = ∅ := by
  constructor
  · rintro hp
    have : ∀ x, ¬ (x ∈ S) := by
      rintro x
      by_contra hc
      apply prop_mem_relation (fun _ => False) hc h
      simp_all
    simpa [eq_empty_iff_forall_notMem]
  · simp_all [domain]

@[simp]
theorem empty_range_iff_empty {S} (h : relation S) : (range S = ∅) ↔ S = ∅ := by
  constructor
  · rintro hp
    have : ∀ x, ¬ (x ∈ S) := by
      rintro x
      by_contra hc
      apply prop_mem_relation (fun _ => False) hc h
      simp_all
    simpa [eq_empty_iff_forall_notMem]
  · simp_all [range]


@[simp]
theorem diff_relation {S t} (h : relation S) : relation (S \ t) := by simp_all [relation]

@[simp]
theorem diff_function {S} (t) (h : function S) : function (S \ t) := by
  rw [function] at ⊢ h; simp_all; grind only

@[simp]
theorem diff_injection {S} (T) (h : injection S) : injection (S \ T) := by
  rw [injection] at h ⊢; simp_all; grind only

@[simp]
theorem diff_domain_function_subset {S} (T) (h : function S) (h' : T ⊆ S) :
  domain (S \ T) = domain S \ domain T := by
  ext x; have ft : function T := function_subset h h'
  simp_all only [mem_domain_iff, mem_diff, not_exists]; constructor
  · rintro ⟨b, h₁, h₂⟩
    use ⟨b, h₁⟩
    rintro b'; by_contra hc; rw [← bituples_mem_function h h₁ (h' _ hc)] at hc; contradiction
  · grind

@[simp]
theorem diff_range_injection_subset {S} (T) (h : injection S) (h' : T ⊆ S) :
  range (S \ T) = range S \ range T := by
  ext x; have ft : function T := function_subset h.1 h'
  simp_all only [mem_range_iff, mem_diff, not_exists]; constructor
  · rintro ⟨b, h₁, h₂⟩
    use ⟨b, h₁⟩
    rintro b'; by_contra hc; rw [← bituples_mem_injection h h₁ (h' _ hc)] at hc; contradiction
  · grind

@[simp]
theorem diff_injectionOn {S A B} (T) (h : injection_on S A B) (h' : T ⊆ S) :
  injection_on (S \ T) (domain S \ domain T) (range S \ range T) := by
  rw [injection_on]
  simp_all [diff_injection T (h.1), diff_domain_function_subset T (h.1.1),
    diff_range_injection_subset T (h.1)]


/-
@[simp]
theorem diff_function_domain {S T} (h : function S) (hs : T ⊆ S) :
  domain (S \ T) = (domain S) \ (domain T) := by
  ext x
  simp only [mem_domain_imp_bituple, mem_diff, not_exists]
  constructor
  · rintro ⟨b, hb₁, hb₂⟩; constructor
    · use b
    · rintro b'
      by_contra hc
      have : bituple x b' ∈ S := hs _ hc
      have : b = b' := h.2 hb₁ this
      simp_all
  · rintro ⟨⟨b, hb⟩, hn⟩
    grind only


theorem mem_domain_imp_bituple {a S} : (a ∈ domain S) ↔ ∃ b, bituple a b ∈ S := by
  constructor
  · rintro h; use S a; exact bituple_mem_domain.mp h
  · rintro ⟨b, hb⟩
    simp only [domain, ↓existsAndEq, and_true, mem_sep_iff, mem_union_iff]
    constructor
    · use {a, b}; simp only [mem_biunion, mem_single_iff, true_or, and_true];
      use bituple a b; simp_all
    · use b

/-theorem is_injection {S} (h : function S) : injection S ↔ ∀ a b c,
  (bituple a c) ∈ S → (bituple b c ∈ S) → a = b := by
  constructor
  · rintro inj a b c hac hbc
    have : S a = c := apply_fun_bituple h hac
    have : S b = c := apply_fun_bituple h hbc
    exact inj a _ b _ (by simp_all)
  · rintro fh a b eq-/

theorem apply_sep_cartesian_dom {S} {A B} (a) {P : Set → Set → Set → Prop}
  (heq : S = {x ∈ A ×ˢ B : ∃ a b, x = bituple a b ∧ P x a b}) (hi : a ∈ domain S) :
  P (bituple a (S a)) a (S a) := by
  have ⟨b, bt⟩ := mem_domain_imp_bituple.mp hi
  have hexis : ∃ b, bituple a b ∈ S := ⟨b, bt⟩
  have := apply_spec S a hexis
  nth_rw 2 [heq] at this
  simp only [mem_sep_iff, bituple_mem_cartesian_iff, bituple_injEq,
    ↓existsAndEq, and_true, exists_eq_left'] at this
  exact this.2

@[simp]
theorem bituple_mem_sep_cartesian_iff {a b A B} {P : Set → Set → Set → Prop} :
  bituple a b ∈ {x ∈ A ×ˢ B : ∃ a b, x = bituple a b ∧ P x a b} ↔
  a ∈ A ∧ b ∈ B ∧ P (bituple a b) a b := by constructor <;> simp_all

@[simp]
theorem domain_sep_cartesian {A B} {P : Set → Set → Set → Prop} :
  domain {x ∈ A ×ˢ B : ∃ a b, x = bituple a b ∧ P x a b} =
  {a ∈ A : ∃ b ∈ B, P (bituple a b) a b} := by
  ext x
  simp_all only [mem_sep_iff]
  constructor
  · rintro hd
    simp_all only [domain, ↓existsAndEq, mem_sep_iff, bituple_mem_cartesian_iff,
      bituple_injEq, and_true, exists_eq_left', mem_union_iff, true_and, mem_bituple_iff]
    obtain ⟨s, ⟨a, b, hab⟩⟩ := hd
    use b.1, a, b.2
  · rintro ⟨x_in_A, ⟨b, b_in, Pb⟩⟩
    simp only [domain, ↓existsAndEq, mem_sep_iff, bituple_mem_cartesian_iff,
      bituple_injEq, and_true, exists_eq_left', mem_union_iff, true_and, mem_bituple_iff]
    constructor
    · use {x, b}; simp only [mem_biunion, mem_single_iff, true_or, and_true]; use x, b; simp_all
    · use b

/-@[simp]
theorem injection_sep_cartesian {A B S} {P : Set → Set → Set → Prop} (hf : function S)
  (heq : S = {x ∈ A ×ˢ B : ∃ a b, x = bituple a b ∧ P x a b}):
  injection S ↔
  ∀ a ∈ A, ∀ a' ∈ A, ∀ b ∈ B, P (bituple a b) a b → P (bituple a' b) a' b → a = a' := by
  constructor
  · rintro inj a a_in_A a' a'_in_A b b_in_B p₁ p₂
    have a_in_dom : a ∈ domain S := by
      simp [a_in_A, heq]; use b
    have a'_in_dom : a' ∈ domain S := by
      simp [a'_in_A, heq]; use b
    have bt₁ : bituple a b ∈ S := by simp_all
    have bt₂ : bituple a' b ∈ S := by simp_all
    have := inj a a_in_dom a' a'_in_dom
    simpa [apply_fun_bituple hf bt₁, apply_fun_bituple hf bt₂]
  · rintro fn a a_in_dom a' a'_in_dom seq
    have a_agr := (apply_sep_cartesian_dom a heq) a_in_dom
    have a'_agr := (apply_sep_cartesian_dom a' heq) a'_in_dom
    have : a ∈ A ∧ a' ∈ A := by simp_all only [domain_sep_cartesian, mem_sep_iff, and_self]
    #check fn a this.1 a' this.2 (S a)-/












/-theorem mem_domain_range_if_bituple_mem_relation {a b S} (h : relation S) (hp : bituple a b ∈ S) :
  a ∈ domain S ∧ b ∈ range S := by
  constructor
  · simp [domain]
    constructor
    · constructor

theorem relation_subset_cartesian {S} (h : relation S) : S ⊆ (domain S ×ˢ range S) := by
  rintro x x_in_S
  apply mem_cartesian_iff.mpr
  obtain ⟨a, b, hab⟩ := h x x_in_S
  use a
  constructor
  · simp [domain]


theorem prop_mem_relation {x S} (P : Set → Prop) (hr : relation S) (h : x ∈ S)
  (Q : ∀ a b, bituple a b ∈ (domain S) ×ˢ (range S) → P (bituple a b)) : P x := by
  rw [relation] at hr
  exact prop_mem_cartesian P


@[simp]
theorem empty_domain_iff_empty_range {S} (h : function S) : (domain S = ∅) ↔ (range S = ∅) := by
  simp [function] at h-/

/-
theorem image_subset_range {f S} (h : S ⊆ domain f) : f '' S ⊆ range f := by
  simp_all [image, range]
  rintro x y z z_in_f y_in_z x_in_y p p_in_S apply
  use p
  simp_all [apply_spec f x]

theorem union_relation {A B : Set} : relation (A ∪ B) ↔ relation A ∧ relation B := by
  simp [relation]; grind only
theorem subset_relation {A B : Set} (h : A ⊆ B) (h : relation B) : relation A := by
  simp_all [relation, subset]-/
-/
end ZFC
end
