/- Basic theorems about Sets -/
import Sets.Core.Defs

namespace ZFC

/-! ### Extensionality -/
@[ext]
def ext_set {A B} (h : ∀ x, x ∈ A ↔ x ∈ B) : A = B := by simp_all [extensionality]

@[simp]
def forall_eq_iff_eq_iff_eq {A B : Set} : (∀ x, x = A ↔ x = B) ↔ A = B := by
  constructor
  · rintro f; exact (f A).mp (by rfl)
  · simp_all

/-! ### Subset -/
theorem mem_of_subset_of_mem {s₁ s₂ a} (h : s₁ ⊆ s₂) : a ∈ s₁ → a ∈ s₂ := by simp_all [subset]

@[refl, simp]
def subset_refl (A) : A ⊆ A := by simp [subset]

theorem subset_trans {a b c} (ab : a ⊆ b) (bc : b ⊆ c) : a ⊆ c := by simp_all [subset]

theorem subset_antisymm {a b} (h₁ : a ⊆ b) (h₂ : b ⊆ a) : a = b := by simp_all [subset, extensionality]; exact fun x => ⟨h₁ x, h₂ x⟩

theorem subset_antisymm_iff {a b} : a = b ↔  a ⊆ b ∧ b ⊆ a := by constructor <;> simp_all; exact fun h₁ h₂ => subset_antisymm h₁ h₂

theorem not_subset {s t} : ¬(s ⊆ t) ↔ ∃ x ∈ s, x ∉ t := by simp [subset]

/-! ### Empty set -/

@[simp, grind =]
theorem mem_empty_iff_false (x ) : x ∈ ∅ ↔ False := by simp [Classical.choose_spec empty]

@[simp, grind =]
theorem setOf_false {S} : { _ ∈ S : False } = ∅ := by simp [separationSet]

@[simp, grind .]
theorem empty_subset (s : Set) : ∅ ⊆ s := by simp [subset]
/-! ### my theorems -/
@[simp, grind =]
theorem subset_empty_iff {s : Set} : s ⊆ ∅ ↔ s = ∅ := by simp [subset, extensionality]

theorem eq_empty_iff_forall_notMem {s : Set} : s = ∅ ↔ ∀ x, x ∉ s := by simp [extensionality]

theorem eq_empty_of_forall_notMem {s : Set} (h : ∀ x, x ∉ s) : s = ∅ := by simp_all [extensionality]

/-! ### Single sets -/

@[simp]
theorem mem_single_iff {x y : Set} : x ∈ {y} ↔ x = y := by
  have := Classical.choose_spec (pairing y y)
  simp_all [extensionality, single]

@[simp]
theorem single_ne_empty (a : Set) : {a} ≠ ∅ := by simp [extensionality]; exact ⟨a, by simp⟩

@[simp]
theorem single_subset_iff {a : Set} {s : Set} : {a} ⊆ s ↔ a ∈ s := by simp [subset]

@[simp]
theorem single_inj {x y : Set} : {x} = {y} ↔ x = y := by rw [extensionality]; simp_all

/-! ### Pair sets -/

@[simp]
theorem mem_pair_iff {x a b : Set} : x ∈ pair a b ↔ x = a ∨ x = b := by
  have := Classical.choose_spec (pairing a b)
  simp_all [extensionality, pair]

theorem pair_ne_empty (a b : Set) : pair a b ≠ ∅ := by simp [extensionality]; exact ⟨a, by simp⟩

@[simp]
theorem pair_subset_iff {a b : Set} {s : Set} : pair a b ⊆ s ↔ a ∈ s ∧ b ∈ s := by simp [subset]

/-! ### Union of family (⋃) -/

@[simp]
theorem mem_union_iff {x S : Set} : x ∈ ⋃ S ↔ ∃ s ∈ S, x ∈ s := by
  simp_all [unionSet, Classical.choose_spec (union S)]

theorem subset_union_of_mem {s S : Set} (h : s ∈ S) : s ⊆ ⋃ S := by
  simp_all [subset]; rintro x x_in_s; exact ⟨s, h, x_in_s⟩


theorem union_subset_iff {s t : Set} : ⋃ s ⊆ t ↔ ∀ x ∈ s, x ⊆ t := by simp_all [subset]; grind only

@[simp]
theorem union_empty : ⋃ (∅ : Set) = ∅ := by ext x; simp

@[simp]
theorem union_single {s : Set} : ⋃ {s} = s := by ext x; simp

theorem union_mono {S T : Set} (h : S ⊆ T) : ⋃ S ⊆ ⋃ T := by simp_all [subset]; grind only

/-! ### Binary union (∪) -/

@[simp]
theorem mem_biunion {x a b : Set} : x ∈ a ∪ b ↔ x ∈ a ∨ x ∈ b := by
  have := Classical.choose_spec (union (pair a b))
  simp_all [biunionSet]

theorem mem_biunion_left {x s : Set} (t : Set) : x ∈ s → x ∈ s ∪ t := by simp_all

theorem mem_biunion_right {x t : Set} (s : Set) : x ∈ t → x ∈ s ∪ t := by simp_all

theorem biunion_subset {s₁ s₂ t : Set} (h₁ : s₁ ⊆ t) (h₂ : s₂ ⊆ t) : s₁ ∪ s₂ ⊆ t := by
  simp_all [subset]; exact fun x => fun | Or.inl h => h₁ x h | Or.inr h => h₂ x h

@[simp]
theorem biunion_subset_iff {s t u : Set} : s ∪ t ⊆ u ↔ s ⊆ u ∧ t ⊆ u := by simp_all [subset]; grind only

@[simp]
theorem subset_biunion_left (s t : Set) : s ⊆ s ∪ t := by simp_all [subset]

@[simp]
theorem subset_biunion_right (s t : Set) : t ⊆ s ∪ t := by simp_all [subset]

theorem biunion_comm (s t : Set) : s ∪ t = t ∪ s := by ext x; simp_all [Or.comm]

@[simp]
theorem biunion_self (s : Set) : s ∪ s = s := by ext x; simp

@[simp]
theorem biunion_empty (s : Set) : s ∪ ∅ = s := by ext x; simp

@[simp]
theorem empty_biunion (s : Set) : ∅ ∪ s = s := by ext x; simp

theorem biunion_assoc (s₁ s₂ s₃ : Set) : s₁ ∪ s₂ ∪ s₃ = s₁ ∪ (s₂ ∪ s₃) := by ext x; simp; grind only

theorem biunion_subset_biunion {s₁ s₂ t₁ t₂ : Set}
  (h₁ : s₁ ⊆ s₂) (h₂ : t₁ ⊆ t₂) : s₁ ∪ t₁ ⊆ s₂ ∪ t₂ := by simp_all [subset]; grind only

theorem biunion_subset_biunion_left {s₁ s₂ : Set} (t) (h : s₁ ⊆ s₂) : s₁ ∪ t ⊆ s₂ ∪ t := by simp_all [subset]; grind only

theorem biunion_subset_biunion_right (s) {t₁ t₂ : Set} (h : t₁ ⊆ t₂) : s ∪ t₁ ⊆ s ∪ t₂ := by simp_all [subset]; grind only

@[simp]
theorem biunion_eq_left {s t : Set} : s ∪ t = s ↔ t ⊆ s := by simp_all [subset, extensionality]

@[simp]
theorem biunion_eq_right {s t : Set} : s ∪ t = t ↔ s ⊆ t := by simp_all [subset, extensionality]

/-! ### Separation (set-builder notation) -/

@[simp]
theorem mem_sep_iff {x S : Set} {P : Set → Prop} :
  x ∈ {y ∈ S : P y} ↔ x ∈ S ∧ P x := by simp_all [separationSet, Classical.choose_spec (separation S P)]

@[simp]
theorem sep_subset (S : Set) (P : Set → Prop) : {x ∈ S : P x} ⊆ S := by simp_all [subset]

@[simp]
theorem sep_eq_self_iff_mem_true {s : Set} {P : Set → Prop} :
  {x ∈ s : P x} = s ↔ ∀ x ∈ s, P x := by simp_all [extensionality]

@[simp]
theorem sep_empty (P : Set → Prop) : {x ∈ ∅ : P x} = ∅ := by simp_all

theorem sep_biunion {s t : Set} {P : Set → Prop} :
  {x ∈ s ∪ t : P x} = {x ∈ s : P x} ∪ {x ∈ t : P x} := by ext x; simp_all; grind only

theorem sep_inter {s t : Set} {P : Set → Prop} :
  {x ∈ s ∩ t : P x} = {x ∈ s : P x} ∩ {x ∈ t : P x} := by ext x; simp_all [inter]; grind only

@[simp]
theorem sep_subset_sep_iff {s : Set} {P Q : Set → Prop} :
  {x ∈ s : P x} ⊆ {x ∈ s : Q x} ↔ ∀ x ∈ s, (P x → Q x) := by simp_all [subset]

/-! ### Intersection (∩) -/

@[simp, grind =]
theorem mem_inter_iff (x a b : Set) : x ∈ a ∩ b ↔ x ∈ a ∧ x ∈ b := by simp_all [inter]

@[simp]
theorem inter_subset_left (s t : Set) : s ∩ t ⊆ s := by simp_all [subset]

@[simp]
theorem inter_subset_right (s t : Set) : s ∩ t ⊆ t := by simp_all [subset]

@[simp]
theorem subset_inter_iff {s t u : Set} : s ⊆ t ∩ u ↔ s ⊆ t ∧ s ⊆ u := by simp_all [subset]; grind only

theorem inter_comm (s t : Set) : s ∩ t = t ∩ s := by ext x; simp_all [And.comm]

@[simp]
theorem inter_self (s : Set) : s ∩ s = s := by ext x; simp

@[simp]
theorem inter_empty (s : Set) : s ∩ ∅ = ∅ := by ext x; simp

@[simp]
theorem empty_inter (s : Set) : ∅ ∩ s = ∅ := by ext x; simp

theorem inter_assoc (s₁ s₂ s₃ : Set) : s₁ ∩ s₂ ∩ s₃ = s₁ ∩ (s₂ ∩ s₃) := by ext x; simp; grind only

theorem inter_subset_inter {s₁ s₂ t₁ t₂ : Set}
  (h₁ : s₁ ⊆ t₁) (h₂ : s₂ ⊆ t₂) : s₁ ∩ s₂ ⊆ t₁ ∩ t₂ := by simp_all [subset]

theorem inter_subset_inter_left {s₁ s₂ : Set} (t) (h : s₁ ⊆ s₂) : s₁ ∩ t ⊆ s₂ ∩ t := by simp_all [subset]

theorem inter_subset_inter_right (s) {t₁ t₂ : Set} (h : t₁ ⊆ t₂) : s ∩ t₁ ⊆ s ∩ t₂ := by simp_all [subset]

@[simp]
theorem inter_eq_left {s t : Set} : s ∩ t = s ↔ s ⊆ t := by simp [extensionality, subset]

@[simp]
theorem inter_eq_right {s t : Set} : s ∩ t = t ↔ t ⊆ s := by simp [extensionality, subset]

@[simp]
theorem inter_eq_self_of_subset_left {s t : Set} (h : s ⊆ t) : s ∩ t = s := by ext x; simp_all [subset]

@[simp]
theorem inter_eq_self_of_subset_right {s t : Set} (h : t ⊆ s) : s ∩ t = t := by ext x; simp_all [subset]

/-! ### Distributivity -/

theorem inter_distrib_left (s t u : Set) : s ∩ (t ∪ u) = s ∩ t ∪ s ∩ u := by ext x; simp_all; grind only

theorem inter_distrib_right (s t u : Set) : (s ∪ t) ∩ u = s ∩ u ∪ t ∩ u := by ext x; simp_all; grind only

theorem biunion_distrib_left (s t u : Set) : (s ∪ t) ∩ u = s ∩ u ∪ t ∩ u := by ext x; simp_all; grind only

theorem biunion_distrib_right (s t u : Set) : s ∩ (t ∪ u) = s ∩ t ∪ s ∩ u := by ext x; simp_all; grind only

/-! ### Diff -/

@[simp]
theorem mem_diff {x s t} : x ∈ s \ t ↔ x ∈ s ∧ x ∉ t := by simp [diff]

@[simp]
theorem union_diff {a b t} : (a ∪ b) \ t = (a \ t) ∪ (b \ t) := by ext x; simp; grind only

theorem diff_union {a s t} : a \ (s ∪ t) = (a \ s) ∩ (a \ t) := by ext x; simp; grind only

theorem sep_diff {a b} {P : Set → Prop} : {x ∈ a \ b : P x} = {x ∈ a : x ∉ b ∧ P x} := by ext x; simp; grind only

/-! ### Powerset -/

@[simp]
theorem mem_powerset_iff {s t : Set} : s ∈ 𝒫 t ↔ s ⊆ t := by simp_all [powersetSet, Classical.choose_spec (powerset t)]

theorem mem_powerset_self (s : Set) : s ∈ 𝒫 s := by simp_all [subset]

@[simp]
theorem empty_mem_powerset (s : Set) : ∅ ∈ 𝒫 s := by simp_all

theorem powerset_mono {s t : Set} (h : s ⊆ t) : 𝒫 s ⊆ 𝒫 t := by simp_all [subset]

/-! ### Succ -/
@[simp]
theorem mem_succ_iff {x s : Set} : x ∈ s⁺ ↔ x ∈ s ∨ x = s := by simp_all [succ]

@[simp]
theorem subset_succ_self (s : Set) : s ⊆ s⁺ := by simp_all [succ]

@[simp]
theorem empty_ne_succ {s : Set} : ∅ ≠ s⁺ := fun h => by
  rw [extensionality, succ] at h; have := h s; simp_all

@[simp]
theorem mem_mem_succ {s x} (h : x ∈ s) : x ∈ s⁺ := by simp_all [succ]

@[simp]
theorem mem_self_succ (x) : x ∈ x⁺ := by simp_all [succ]

theorem subset_succ_not_subset_imp {n m : Set} (h1 : n ⊆ m⁺) (h2 : ¬ n ⊆ m) : m ∈ n := by simp_all [subset]; grind only

end ZFC
