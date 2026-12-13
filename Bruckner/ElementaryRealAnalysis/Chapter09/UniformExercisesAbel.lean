import Bruckner.ElementaryRealAnalysis.Chapter09.UniformCauchy
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Exercises 9.3.26–28. Restart each partial sum at the left end of the
block. This makes the same estimate work for both kinds of small tails. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter09

open Set

private theorem restartedAbel (a b : ℕ → ℝ) {m n : ℕ} (hmn : m ≤ n) :
    ∑ k ∈ Finset.Icc m n, a k * b k =
      (∑ j ∈ Finset.Icc m n, a j) * b (n + 1) +
      ∑ k ∈ Finset.Icc m n, (∑ j ∈ Finset.Icc m k, a j) * (b k - b (k + 1)) := by
  induction n, hmn using Nat.le_induction with
  | base => simp; ring
  | succ n hn ih =>
    simp only [Finset.sum_Icc_succ_top (hn.trans (Nat.le_succ n)), ih]
    ring

private theorem restartedAbelBound (a b : ℕ → ℝ) {m n : ℕ} (hmn : m ≤ n)
    {C : ℝ} (ha : ∀ k ≥ m, |∑ j ∈ Finset.Icc m k, a j| ≤ C) :
    |∑ k ∈ Finset.Icc m n, a k * b k| ≤
      C * (|b (n + 1)| + ∑ k ∈ Finset.Icc m n, |b k - b (k + 1)|) := by
  rw [restartedAbel a b hmn, mul_add, Finset.mul_sum]
  refine (abs_add_le ..).trans (add_le_add ?_ ((Finset.abs_sum_le_sum_abs _ _).trans ?_))
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (ha n hmn) (abs_nonneg _)
  · refine Finset.sum_le_sum fun k hk => ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (ha k (Finset.mem_Icc.mp hk).1) (abs_nonneg _)

variable {A B : ℕ → ℝ → ℝ} {E : Set ℝ} {f g : ℝ → ℝ} {M V : ℝ}

theorem exercise_9_3_28 (ha : UniformSeriesOn A f E)
    (hv : ∀ n, ∀ x ∈ E, (∑ k ∈ Finset.range n, |B k x - B (k + 1) x|) ≤ V)
    (hb : ∀ n, ∀ x ∈ E, |B n x| ≤ M) :
    ∃ s, UniformSeriesOn (fun k x => A k x * B k x) s E := by
  refine (theorem_9_14 _ _).mpr fun ε hε => ?_
  let C := |M| + |V| + 1
  have hC : 0 < C := by unfold C; positivity
  have hδ := div_pos hε hC
  obtain ⟨N, hN⟩ := (theorem_9_14 A E).mp ⟨f, ha⟩ _ hδ
  refine ⟨N, fun m hm n hn x hx => ?_⟩
  have ht : (∑ k ∈ Finset.Icc m n, |B k x - B (k + 1) x|) ≤ V := by
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun k _ _ => abs_nonneg _))
      (hv (n + 1) x hx)
    exact fun i hi => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hi).2)
  refine (restartedAbelBound (fun i => A i x) (fun i => B i x) hn
    (fun k hk => (hN m hm k hk x hx).le)).trans_lt ?_
  have hlt : |B (n + 1) x| + (∑ k ∈ Finset.Icc m n, |B k x - B (k + 1) x|) < C :=
    (add_le_add ((hb _ _ hx).trans (le_abs_self M)) (ht.trans (le_abs_self V))).trans_lt
      (lt_add_one _)
  exact (mul_lt_mul_of_pos_left hlt hδ).trans_eq (div_mul_cancel₀ ε hC.ne')

abbrev UniformAbelTestWithBoundedVariation := @exercise_9_3_28

theorem exercise_9_3_26 (ha : UniformSeriesOn A f E)
    (hmono : ∀ x ∈ E, Monotone (fun n => B n x) ∨ Antitone (fun n => B n x))
    (hb : ∀ n, ∀ x ∈ E, |B n x| ≤ M) :
    ∃ s, UniformSeriesOn (fun k x => A k x * B k x) s E := by
  refine exercise_9_3_28 (V := M + M) ha ?_ hb
  intro n x hx
  have hsub (i j : ℕ) : B i x - B j x ≤ M + M := by
    linarith [(abs_le.mp (hb i x hx)).2, (abs_le.mp (hb j x hx)).1]
  rcases hmono x hx with h | h
  · have he (k : ℕ) : |B k x - B (k + 1) x| = B (k + 1) x - B k x := by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (h (Nat.le_succ k)))]
    simp only [he, Finset.sum_range_sub (fun k => B k x) n]
    exact hsub n 0
  · have he (k : ℕ) : |B k x - B (k + 1) x| = B k x - B (k + 1) x :=
      abs_of_nonneg (sub_nonneg.mpr (h (Nat.le_succ k)))
    simp only [he, Finset.sum_range_sub' (fun k => B k x) n]
    exact hsub 0 n

abbrev UniformAbelTestWithBoundedMonotoneFactors := @exercise_9_3_26

theorem exercise_9_3_27 (ha : ∀ n, ∀ x ∈ E, |FunctionPartialSum A n x| ≤ M)
    (hv : UniformSeriesOn (fun k x => |B k x - B (k + 1) x|) g E)
    (hb : UniformLimitOn B (fun _ => 0) E) :
    ∃ s, UniformSeriesOn (fun k x => A k x * B k x) s E := by
  refine (theorem_9_14 _ _).mpr fun ε hε => ?_
  let C := |M| + |M| + 1
  have hC : 0 < C := by unfold C; positivity
  have hδ := half_pos (div_pos hε hC)
  obtain ⟨P, hP⟩ := (theorem_9_14 _ E).mp ⟨g, hv⟩ _ hδ
  obtain ⟨Q, hQ⟩ := (definition_9_9_iff _ _ _).mp hb _ hδ
  refine ⟨max P Q, fun m hm n hn x hx => ?_⟩
  have hsum (k : ℕ) (hk : m ≤ k) : |∑ j ∈ Finset.Icc m k, A j x| ≤ C := by
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sub _ (show m ≤ k + 1 from hk.trans (Nat.le_succ k))]
    have h₁ : |∑ j ∈ Finset.range (k + 1), A j x| ≤ |M| := (ha _ x hx).trans (le_abs_self M)
    have h₂ : |∑ j ∈ Finset.range m, A j x| ≤ |M| := (ha _ x hx).trans (le_abs_self M)
    rw [sub_eq_add_neg]
    refine (abs_add_le ..).trans ?_
    rw [abs_neg]
    exact (add_le_add h₁ h₂).trans (le_add_of_nonneg_right zero_le_one)
  have h₁ := hQ (n + 1) (((le_max_right P Q).trans hm).trans (hn.trans (Nat.le_succ n))) x hx
  rw [sub_zero] at h₁
  have h₂ := (le_abs_self _).trans_lt (hP m ((le_max_left P Q).trans hm) n hn x hx)
  refine (restartedAbelBound (fun i => A i x) (fun i => B i x) hn hsum).trans_lt ?_
  rw [mul_comm, ← lt_div_iff₀ hC]
  exact (add_lt_add h₁ h₂).trans_eq (add_halves _)

abbrev UniformDirichletTestWithUniformVariationTails := @exercise_9_3_27

end Bruckner.ElementaryRealAnalysis.Chapter09
