import Tao.Analysis1.Chapter02.Order

/-! §2.2. Strong and backward induction from ordinary induction. -/

namespace Tao.Analysis1.Chapter02

private theorem impossibleBounds (m n : ℕ) (h : n ≤ m) (k : m < n) : False := by
  obtain ⟨hle, hne⟩ := (p044_l32 m n).mp k
  exact hne (exercise_2_2_3_c n m hle h)

def exercise_2_2_5_prefix (m₀ : ℕ) (P : ℕ → Prop) (n : ℕ) : Prop :=
  ∀ m, m₀ ≤ m → m < n → P m

abbrev PriorCases := exercise_2_2_5_prefix

theorem exercise_2_2_5_hint (m₀ n : ℕ) (P : ℕ → Prop) (h : n ≤ m₀) :
    PriorCases m₀ P n := by
  intro m hm hmn
  exact (impossibleBounds m n (exercise_2_2_3_b m m₀ n hm h) hmn).elim

abbrev EmptyInductionPrefix := exercise_2_2_5_hint

theorem p046_l06 (m₀ : ℕ) (P : ℕ → Prop)
    (step : ∀ m, m₀ ≤ m → PriorCases m₀ P m → P m) : P m₀ :=
  step m₀ (exercise_2_2_3_a m₀) (exercise_2_2_5_hint m₀ m₀ P (exercise_2_2_3_a m₀))

abbrev FirstStrongInductionCase := p046_l06

theorem exercise_2_2_5 (m₀ : ℕ) (P : ℕ → Prop)
    (step : ∀ m, m₀ ≤ m → PriorCases m₀ P m → P m) : ∀ m, m₀ ≤ m → P m := by
  have prefixCases : ∀ n, PriorCases m₀ P n := by
    intro n
    induction n with
    | zero => exact exercise_2_2_5_hint m₀ 0 P (exercise_2_2_4_i m₀)
    | succ n ih =>
      intro m hm hlt
      have hle : m ≤ n := (exercise_2_2_3_d n m 1).mpr ((exercise_2_2_3_e m n.succ).mp hlt)
      by_cases e : n = m
      · subst m
        exact step n hm ih
      · exact ih m hm ((p044_l32 m n).mpr ⟨hle, e⟩)
  exact fun m hm => step m hm (prefixCases m)

abbrev StrongInductionByPrefixes := exercise_2_2_5

theorem proposition_2_2_14 (m₀ : ℕ) (P : ℕ → Prop)
    (step : ∀ m, m₀ ≤ m → (∀ k, m₀ ≤ k → k < m → P k) → P m) :
    ∀ m, m₀ ≤ m → P m :=
  exercise_2_2_5 m₀ P step

abbrev StrongInductionFrom := proposition_2_2_14

theorem remark_2_2_15 (P : ℕ → Prop) :
    ((∀ m, (∀ k, k < m → P k) → P m) → ∀ m, P m) ∧
    ((∀ m, 1 ≤ m → (∀ k, 1 ≤ k → k < m → P k) → P m) → ∀ m, 1 ≤ m → P m) := by
  refine ⟨?_, proposition_2_2_14 1 P⟩
  intro h m
  exact proposition_2_2_14 0 P
    (fun i _ ih => h i (fun j hj => ih j (exercise_2_2_4_i j) hj)) m (exercise_2_2_4_i m)

abbrev StrongInductionFromZeroOrOne := remark_2_2_15

theorem exercise_2_2_6 (n : ℕ) (P : ℕ → Prop) (back : ∀ m : ℕ, P m.succ → P m) :
    P n → ∀ m, m ≤ n → P m := by
  induction n with
  | zero =>
    intro h m hm
    have e := exercise_2_2_3_c m 0 (exercise_2_2_4_i m) hm
    exact e.symm ▸ h
  | succ n ih =>
    intro h m hm
    by_cases e : n.succ = m
    · exact e ▸ h
    · have hlt := (p044_l32 m n.succ).mpr ⟨hm, e⟩
      exact ih (back n h) m ((exercise_2_2_3_d n m 1).mpr ((exercise_2_2_3_e m n.succ).mp hlt))

abbrev BackwardInduction := exercise_2_2_6

end Tao.Analysis1.Chapter02
