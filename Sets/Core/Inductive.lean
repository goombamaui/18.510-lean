import Mathlib.Tactic
import Sets.Core.Defs
import Sets.Core.Basic
import Sets.Core.Function

namespace ZFC

/-!
### Infinity

We use `nat` or `mem_ω`, depending on context, to refer to elements in ω
-/
/-! ### Basic Properties of ω -/

theorem ind_infinity : ind infinitySet := Classical.choose_spec (infinity)

@[simp]
theorem ω_ind : ind ω := by
  simp only [ind]
  constructor
  · simp only [ω, ind, and_imp, mem_sep_iff]
    constructor
    · exact ind_infinity.1
    · simp_all
  · rintro x x_in_ω
    simp_all only [ω, mem_sep_iff]
    constructor
    · exact ind_infinity.2 x x_in_ω.1
    · exact fun S i => i.2 x (x_in_ω.2 S i)

@[simp, grind .]
theorem zero_mem_ω : ∅ ∈ ω := ω_ind.1

@[simp, grind .]
theorem succ_mem_ω {x} (h : x ∈ ω) : x⁺ ∈ ω := ω_ind.2 x h

theorem inductive_subset_ω_iff_eq {x} (h : ind x) : x ⊆ ω ↔ x = ω := by
  simp_all [ω, ind, subset, extensionality]
  grind only

/-! ### Induction Principles -/

/--
Induction : a more structured way to do it.
-/
theorem ω_induction (P : Set → Prop) {n}
    (n_in_ω : n ∈ ω := by assumption)
    (base : P ∅)
    (step : ∀ n ∈ ω, P n → P (succ n)) :
    P n := by
  let ω' := {x ∈ ω : P x}
  have ind_ω' : ind ω' := by
    constructor
    · simp [ω', base]
    · intro x hx
      simp only [mem_sep_iff, ω'] at hx ⊢
      constructor
      · exact succ_mem_ω hx.1
      · exact step x hx.1 hx.2
  have : ω' = ω := (inductive_subset_ω_iff_eq ind_ω').mp (sep_subset ω _)
  rw [← this] at n_in_ω
  simp only [mem_sep_iff, ω'] at n_in_ω
  exact n_in_ω.2

/--
Strong Induction : a more structured way to do it.
-/
theorem ω_strong_induction (P : Set → Prop) {n}
    (n_in_ω : n ∈ ω := by assumption)
    (step : ∀ n ∈ ω, (∀ k ∈ n, P k) → P n) :
    P n := by
  let ω' := {x ∈ ω : ∀ k ∈ x, P k}
  have ind_ω' : ind ω' := by
    constructor
    · simp [ω']
    · intro x hx
      simp only [mem_sep_iff, ω'] at hx ⊢
      constructor
      · exact succ_mem_ω hx.1
      · intro k hk
        simp only [succ, mem_biunion, mem_single_iff] at hk
        cases hk with
        | inl h => exact hx.2 k h
        | inr h => rw [h]; exact step x hx.1 hx.2
  have : ω' = ω := (inductive_subset_ω_iff_eq ind_ω').mp (sep_subset ω _)
  have n'_in_ω := succ_mem_ω (n_in_ω)
  rw [← this] at n'_in_ω
  simp only [mem_sep_iff, ω'] at n'_in_ω
  exact n'_in_ω.2 n (by simp)


/-! ### Membership Closure and Characterization -/

@[simp, grind <=]
theorem mem_ω_of_mem {n x} (h : n ∈ ω) (hp : x ∈ n) : x ∈ ω := by
  apply ω_induction (fun n => ∀ x ∈ n, x ∈ ω) h
  · simp
  · rintro n n_in_ω ih x
    simp only [succ, mem_biunion, mem_single_iff]
    rintro (hp | hp)
    · exact ih x hp
    · exact hp ▸ n_in_ω
  · assumption

theorem mem_ω_iff_zero_or_succ {x} : x ∈ ω ↔ x = ∅ ∨ ∃ y ∈ ω, x = y⁺ := by
  constructor
  · rintro x_in_ω
    apply ω_induction (fun x => x = ∅ ∨ ∃ y ∈ ω, x = y⁺) x_in_ω
    · simp
    · rintro n n_in_ω ih
      right
      use n
  · rintro (empty | ⟨y, hp⟩) <;> simp_all

/-! ### Order: Transitivity -/

@[trans, grind →]
theorem ω_lt_trans {a b c} (ha : a ∈ ω) (hb : b ∈ ω) (hc : c ∈ ω) :
  a ∈ b → b ∈ c → a ∈ c := by
  apply ω_induction (fun c => ∀ a ∈ ω, ∀ b ∈ ω, a ∈ b → b ∈ c → a ∈ c) hc
  · simp
  · rintro c c_in_ω ih a a_in_ω b b_in_ω h₁ h₂
    rw [mem_succ_iff] at h₂
    cases h₂ with
    | inl h => exact mem_mem_succ (ih a a_in_ω b b_in_ω h₁ h)
    | inr h => exact mem_mem_succ (h ▸ h₁)
  all_goals assumption


/-! ### Order: ≤ Characterization (depends on transitivity) -/

@[grind =]
theorem ω_le_iff_eq_or_lt {n m} (hn : n ∈ ω) (hm : m ∈ ω) : (n ⊆ m) ↔ (n = m ∨ n ∈ m) := by
  symm; constructor
  · apply ω_induction (fun m => ∀ n ∈ ω, (n = m ∨ n ∈ m) → n ⊆ m) hm
    · simp
    · rintro n n_in_ω ih n' n'_in_ω (h | h)
      · simp [h]
      · simp only [succ, mem_biunion, mem_single_iff] at h
        cases h with
        | inl h =>
          apply subset_trans (ih n' n'_in_ω (Or.inr h))
          simp
        | inr h => simp_all
    · exact hn
  · rintro nh; rw [Or.comm]
    apply ω_induction (fun m => ∀ n ∈ ω, n ⊆ m → n ∈ m ∨ n = m) hm
    · simp
    · rintro m m_in_ω ih n n_in_ω ss
      by_cases hc : n ⊆ m
      · cases (ih n n_in_ω hc) with
        | inl h => left; apply ω_lt_trans n_in_ω m_in_ω (succ_mem_ω m_in_ω) h (by simp)
        | inr h => left; rw [h]; simp
      · right
        ext x
        have := subset_succ_not_subset_imp ss hc
        constructor
        · exact ss x
        · simp only [succ, mem_biunion, mem_single_iff]
          rintro (h | h)
          · exact ω_lt_trans (mem_ω_of_mem m_in_ω h) m_in_ω n_in_ω h this
          · exact h ▸ this
    · exact hn
    · exact nh

/-! ### Order: Irreflexivity (depends on ≤ characterization) -/

@[simp, grind <=]
theorem ω_mem_irrefl {n} (h : n ∈ ω) : n ∉ n := by
  apply ω_induction (fun n => n ∉ n) h
  · simp
  · rintro n n_in_ω n_notmem_n
    by_contra! hc
    simp only [succ, mem_biunion, mem_single_iff, biunion_eq_left, single_subset_iff] at hc
    cases hc with
    | inl h =>
      have := (ω_le_iff_eq_or_lt (succ_mem_ω n_in_ω) (n_in_ω)).mpr (Or.inr h)
      simp_all [subset, succ]
    | inr => contradiction

theorem ω_mem_asymm {a b} (ha : a ∈ ω) (hb : b ∈ ω) (hab : a ∈ b) : b ∉ a := by
  grind only [→ ω_lt_trans, <= ω_mem_irrefl]

/-! ### Order: Successor Properties -/

@[simp, grind <=]
theorem ω_succ_ne_self {n : Set} (hn : n ∈ ω) : n⁺ ≠ n := by
  simp [extensionality]; grind only [= mem_ω_iff_zero_or_succ, → ω_mem_irrefl]

@[simp, grind →]
theorem ω_succ_inj {n m} (n_in_ω : n ∈ ω) (m_in_ω : m ∈ ω) (succ_eq : n⁺ = m⁺) : n = m := by
  have h₁ : m ∈ n⁺ := by rw [succ_eq]; simp
  have h₂ : n ∈ m⁺ := by rw [← succ_eq]; simp
  rw [extensionality] at succ_eq
  simp_all only [succ, mem_biunion, mem_single_iff, or_true]
  cases h₂ with
  | inl h => have := succ_eq m; simp only [or_true, iff_true] at this; cases this with
    | inl hp => have := ω_lt_trans n_in_ω m_in_ω n_in_ω h hp; simp_all
    | inr hp => rw [eq_comm]; exact hp
  | inr h => exact h

@[simp, grind .]
theorem ω_mem_succ_self {n : Set} : n ∈ n⁺ := by simp only [mem_succ_iff, or_true]

/-! ### Order: Totality -/

theorem ω_le_total {n m : Set} (hn : n ∈ ω) (hm : m ∈ ω) : n ⊆ m ∨ m ⊆ n := by
  apply ω_induction (fun n => ∀ m ∈ ω, n ⊆ m ∨ m ⊆ n) hn
  · simp
  · rintro n n_in_ω ih m m_in_ω
    cases (ih m m_in_ω) with
    | inl h =>
      rw [ω_le_iff_eq_or_lt n_in_ω m_in_ω] at h
      cases h with
      | inl h => exact Or.inr (h ▸ (subset_succ_self m))
      | inr h =>
        left; rintro x; rw [mem_succ_iff]; rintro (h₁ | h₂)
        · exact ω_lt_trans (mem_ω_of_mem n_in_ω h₁) n_in_ω m_in_ω h₁ h
        · exact h₂ ▸ h
    | inr h => exact Or.inr (subset_trans h (subset_succ_self n))
  · exact hm

theorem ω_lt_total {n m} (hn : n ∈ ω) (hm : m ∈ ω) :
  (n ∈ m ∧ n ≠ m ∧ m ∉ n) ∨ (n ∉ m ∧ n = m ∧ m ∉ n) ∨ (n ∉ m ∧ n ≠ m ∧ m ∈ n) := by
  by_cases h₁ : n ∈ m
  · left; constructor
    · exact h₁
    · constructor
      · by_contra rfl; simp_all
      · by_contra h₂; have := ω_lt_trans hn hm hn h₁ h₂; simp_all
  · by_cases h₂ : m ∈ n
    · right; right; constructor
      · exact h₁
      · constructor
        · by_contra rfl; simp_all
        · exact h₂
    · right; left; constructor
      · exact h₁
      · constructor
        · cases (ω_le_total hn hm) with
          | inl h => rw [ω_le_iff_eq_or_lt hn hm] at h; simp_all
          | inr h => rw [ω_le_iff_eq_or_lt hm hn] at h; simp_all
        · exact h₂

theorem ω_trichotomy {n m : Set} (hn : n ∈ ω) (hm : m ∈ ω) :
  n ∈ m ∨ n = m ∨ m ∈ n := by grind only [ω_lt_total]

@[grind =]
theorem ω_not_mem_iff_le {n m : Set} (hn : n ∈ ω) (hm : m ∈ ω) :
  n ∉ m ↔ m ⊆ n := by grind only [→ ω_le_iff_eq_or_lt, → ω_lt_total]

/-! ### Derived Order Properties -/

@[grind <=]
theorem ω_subset_antisymm {n m : Set} (hn : n ∈ ω) (hm : m ∈ ω)
  (h1 : n ⊆ m) (h2 : m ⊆ n) : n = m := by grind only [→ ω_le_iff_eq_or_lt, → ω_lt_total]

theorem ω_mem_of_le_of_ne {n m : Set} (hn : n ∈ ω) (hm : m ∈ ω)
  (hle : n ⊆ m) (hne : n ≠ m) : n ∈ m := by grind only [→ ω_le_iff_eq_or_lt, → ω_lt_total]

@[grind <=]
theorem ω_ne_of_mem {a b} (ha : a ∈ ω) (hb : b ∈ ω)
  (h : a ∈ b) : a ≠ b := by grind => instantiate only [= ω_not_mem_iff_le, → ω_le_iff_eq_or_lt]

@[grind →]
theorem ω_eq_of_not_mem_of_not_mem {a b} (ha : a ∈ ω) (hb : b ∈ ω)
  (h₁ : a ∉ b) (h₂ : b ∉ a) : a = b := by grind only [= ω_not_mem_iff_le, → ω_le_iff_eq_or_lt]

/-! ### Successor and Order Interactions -/

@[grind =]
theorem ω_succ_le_iff_mem {n m : Set} (hn : n ∈ ω) (hm : m ∈ ω) :
  n⁺ ⊆ m ↔ n ∈ m := by simp_all [succ, ω_le_iff_eq_or_lt]

@[grind =]
theorem ω_lt_succ_iff_le {n m : Set} (hn : n ∈ ω) (hm : m ∈ ω) :
  n ∈ m⁺ ↔ n ⊆ m := by simp_all [succ, ω_le_iff_eq_or_lt]; tauto

@[simp, grind =]
theorem ω_succ_le_succ_iff {n m : Set} (hn : n ∈ ω) (hm : m ∈ ω) :
  n⁺ ⊆ m⁺ ↔ n ⊆ m := by grind only [→ succ_mem_ω, → ω_le_iff_eq_or_lt,
    = ω_succ_le_iff_mem, = ω_not_mem_iff_le, → ω_lt_trans]

theorem ω_lt_of_ne (n) {m : Set} (hm : m ∈ ω) (h : n ∈ m) : n ≠ m := by
  grind only [<= ω_ne_of_mem]

/-! ### Special Cases with Zero -/

@[grind →]
theorem ω_lt_empty_lt {n m : Set} (hn : n ∈ ω) (hm : m ∈ ω) (h : n ∈ m) :
  ∅ ∈ m := by
    have : ∅ ⊆ n := by simp;
    grind only [= ω_not_mem_iff_le, mem_ω_iff_zero_or_succ, → ω_le_iff_eq_or_lt, → ω_lt_trans]

@[grind →]
theorem ω_succ_iff_ne_zero {n : Set} (hn : n ∈ ω) (h : ∅ ≠ n) :
  ∃ y, n = y⁺ := by
    rw [mem_ω_iff_zero_or_succ] at hn
    cases hn with
    | inl hn => grind only [= ω_not_mem_iff_le, = mem_ω_iff_zero_or_succ, → ω_le_iff_eq_or_lt]
    | inr hn => obtain ⟨y, _, h⟩ := hn; use y



theorem ω_bijection_succ_diff {n s : Set} (hn : n ∈ ω) (hs : s ∈ n⁺) :
  ∃ f, bijection f (n⁺ \ {s}) n := by
  use {a ∈ (n⁺ \ {s}), b ∈ n : a ∈ s ∧ a = b ∨ s ∈ a ∧ a = b⁺}
  rw [bijection_rel]
  use (by simp_all; grind)
  constructor
  · simp_all only [mem_succ_iff, mem_diff, mem_single_iff]
    rintro b bn
    by_cases hc : b ∈ s
    · grind
    · use b⁺; grind
  · rintro a ha a' ha' b bn b' bn' h₁ h₂
    simp_all only [mem_succ_iff, mem_diff, mem_single_iff]
    cases h₁ <;> grind only [= ω_not_mem_iff_le, <= ω_ne_of_mem, <= mem_ω_of_mem,
    → ω_lt_trans, → ω_succ_inj, succ_mem_ω,
    = ω_succ_le_iff_mem, = ω_le_iff_eq_or_lt, = ω_lt_succ_iff_le]



theorem nat_inj_iff_le {n m : Set} (hn : n ∈ ω) (hm : m ∈ ω) :
  (∃ S, injection_on S n m) → n ⊆ m := by
  apply ω_induction (fun m => ∀ n ∈ ω, (∃ S, injection_on S n m) → n ⊆ m) hm
  · rintro n _ ⟨S, hs⟩
    simp_all; have := (empty_range_iff_empty hs.1.1.1).mp
      (by have := hs.2.2; simp_all); simp_all [injection_on]
  · rintro m m_in_ω ih n n_in_ω ⟨S, inj⟩
    by_contra hc
    by_cases ne : n = ∅
    · simp_all
    · have ⟨y, ny⟩ : ∃ y, n = y⁺ := ω_succ_iff_ne_zero n_in_ω (by symm; exact ne)
      have yinn : y ∈ n := by grind only [ω_mem_succ_self]
      have nyinω : y ∈ ω := by grind only [<= mem_ω_of_mem]
      have bt : bituple y (S y) ∈ S := apply_bituple_mem_injectionOn inj yinn
      let S' := S \ {bituple y (S y)}
      have sym : S y ∈ m⁺ := apply_injectionOn_range inj yinn
      have : injection_on S' y (m⁺ \ {S y}) := by
        constructor
        · unfold S'; exact diff_injection {bituple y (S y)} inj.1
        constructor
        · unfold S'; rw [diff_domain_function_subset _ inj.1.1 (by simp_all)];
          simp only [diff, domain_injectionOn inj, domain_bituple, mem_single_iff]; ext x;
          simp_all only [forall_exists_index, succ_mem_ω, ω_succ_le_succ_iff,
            mem_succ_iff,ω_mem_irrefl, or_true, mem_sep_iff]
          constructor
          · rintro (h | h) <;> grind only
          · rintro h; constructor
            · simp [h]
            · grind only [<= ω_ne_of_mem]
        · unfold S'; rw [diff_range_injection_subset _ inj.1 (by simp_all)];
          have := range_subset_injectionOn inj
          simp_all [subset]
      · have ⟨f, bij⟩ := ω_bijection_succ_diff m_in_ω sym
        have := injection_bijection this bij
        have := ih y nyinω (by use (f ∘ S'))
        grind only [= ω_succ_le_succ_iff]
  · assumption







/-
theorem nat_inj_iff_le {n m : Set} (hn : n ∈ ω) (hm : m ∈ ω) :
  (∃ S, function S ∧ injection S ∧ domain S = n ∧ range S ⊆ m) → n ⊆ m := by
apply ω_strong_induction (fun m => (∃ S, function S ∧ injection S ∧ domain S = n ∧ range S ⊆ m) → n ⊆ m) hm
  · rintro m m_in_ω ih ⟨S, hfun, hinj, hdom, hran⟩
    by_contra hn_not_sub_m
    rw [nat_not_le hn hm] at hn_not_sub_m
    -- m ∈ n, so there exists y such that (m, y) ∈ S
    have ⟨y, hmy⟩ : ∃ y, (m, y) ∈ S := hdom ▸ hn_not_sub_m |> function_value_exists hfun
    have y_in_ran : y ∈ range S := ⟨m, hmy⟩
    have y_in_m : y ∈ m := hran y_in_ran
    -- Restrict S to domain m
    have m_sub_n : m ⊆ n := (nat_le_iff_subset (mem_ω_if_mem_nat hn hn_not_sub_m) hn).mpr (Or.inr hn_not_sub_m)
    let S' := separationSet S (fun p => fst p ∈ m)
    have : m ⊆ y := ih y y_in_m ⟨S', fun_restriction hfun, inj_restriction hinj,
      dom_restriction hfun m_sub_n hdom, ran_restriction_subset hran⟩
    rw [nat_le_iff_subset (mem_ω_if_mem_nat hm y_in_m) (mem_ω_if_mem_nat hm y_in_m)] at this
    cases this with
    | inl h => exact nat_not_mem_self hm (nat_lt_trans (mem_ω_if_mem_nat hm y_in_m) hm hm y_in_m h)
    | inr h => exact nat_not_mem_self hm (h ▸ y_in_m)
  · exact hn
-/


/-!
### Foundation
-/
theorem not_mem_self (S) : S ∉ S := by
  rintro hp
  let T := {S}
  have : ∀ x ∈ T, x ∩ T = {S} := by simp [T, hp]
  have ⟨x, x_in_T, x_cap_T⟩ := foundation T (by simp [T])
  grind only [usr Exists.choose_spec]

end ZFC
