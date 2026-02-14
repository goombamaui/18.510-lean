import Mathlib.Tactic
import Sets.Core

namespace ZFC

theorem pset2_problem1 : ∀ S, ∃ T, T ⊆ S ∧ T ∉ S := by
  rintro S
  /-
  Give S, we must prove the existence of T by providing an example.
  We will use the russell set: the set of all elements that do not contain
  themselves in S.
  -/
  use {x ∈ S : x ∉ x}
  constructor
  /- First, this set is a subset of S because the separation is always a subset -/
  · simp only [sep_subset]
  /- Next, we show this set is not an element in S by contradiction. -/
  · by_contra hp
    /- Either the russell set contains itself or it doesn't (either P or ¬ P) -/
    by_cases hc : {x ∈ S : x ∉ x} ∈ {x ∈ S : x ∉ x}
    · have := hc
      /-
      If the russell set contains itself, then by separation, it must not contain itself,
      since x ∈ {x ∈ S : x ∉ x} → x ∉ x
      -/
      rw [mem_sep_iff] at hc
      /- a ∈ b and a ∉ b form a contradiction -/
      exact hc.2 this
    · have := hc
      /-
      If the russell set does not contain itself, we can use the same separation trick:
      since the russell set is in S, the only way it is not contained in itself (the separation)
      is if russell ∉ russell is false, ie russell ∈ russell
      -/
      rw [mem_sep_iff] at hc
      simp only [not_and, not_not] at hc
      exact this (hc hp)



theorem pset2_problem2 : ∀ n ∈ ω, ∀ m ∈ ω, n⁺ = m⁺ → n = m := by
  rintro n n_in_ω m m_in_ω succ_eq
  have h₁ : m ∈ n⁺ := by rw [succ_eq]; simp
  have h₂ : n ∈ m⁺ := by rw [← succ_eq]; simp
  rw [extensionality] at succ_eq
  simp_all only [succ, mem_biunion, mem_single_iff, ω_mem_irrefl, or_true]
  cases h₂ with
  | inl h => have := succ_eq m; simp only [or_true, iff_true] at this; cases this with
    | inl hp => have := ω_lt_trans n_in_ω m_in_ω n_in_ω h hp; simp_all
    | inr hp => rw [eq_comm]; exact hp
  | inr h => exact h

theorem pset2_problem3 {n m} (hn : n ∈ ω) (hm : m ∈ ω) (hs : n ⊆ m) : n ∈ m ∨ n = m := by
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
  · exact hs

theorem pset2_problem4 {a b c} (ha : a ∈ ω) (hb : b ∈ ω) (hc : c ∈ ω) :
  a ∈ b → b ∈ c → a ∈ c := by
  apply ω_induction (fun c => ∀ a ∈ ω, ∀ b ∈ ω, a ∈ b → b ∈ c → a ∈ c) hc
  · simp
  · rintro c c_in_ω ih a a_in_ω b b_in_ω h₁ h₂
    rw [mem_succ_iff] at h₂
    cases h₂ with
    | inl h => exact mem_mem_succ (ih a a_in_ω b b_in_ω h₁ h)
    | inr h => exact mem_mem_succ (h ▸ h₁)
  all_goals assumption

theorem pset2_problem5 {n m} (hn : n ∈ ω) (hm : m ∈ ω) :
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
        · cases (ω_lt_total hn hm) with
          | inl h => grind
          | inr h => grind
        · exact h₂

theorem pset2_problem6_helper1 {n s : Set} (hn : n ∈ ω) (hs : s ∈ n⁺) :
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



theorem pset2_problem6_helper2 {n m : Set} (hn : n ∈ ω) (hm : m ∈ ω) :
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

theorem pset2_problem6 {S T : Set} {n m : Set}
  (hn : n ∈ ω) (hm : m ∈ ω)
  (hS : ∃ f, bijection f S n)
  (hT : ∃ g, bijection g T m)
  (hlt : m ∈ n) :
  ¬∃ f, injection_on f S T := by
  by_contra ⟨h, hh⟩
  obtain ⟨f, hf⟩ := hS; obtain ⟨g, hg⟩ := hT
  have := bijection_injection (bijection_inverse hf) (injection_bijection hh hg)
  have := pset2_problem6_helper2 hn hm ⟨_, this⟩
  grind only [= ω_not_mem_iff_le]




end ZFC
