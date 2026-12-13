import Bruckner.ElementaryRealAnalysis.Chapter07.DerivativeAlgebra

/-! §7.3.1. Induction on positive powers, then the three computations in
Example 7.8. No chain rule is needed. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter07

open Filter Set
open scoped Topology

theorem note_171 {x : ℝ} {n : ℕ} (hn : 0 < n)
    (h : HasDerivAt (fun y : ℝ => y ^ n) ((n : ℝ) * x ^ (n - 1)) x) :
    HasDerivAt (fun y : ℝ => y ^ (n + 1)) (((n : ℝ) + 1) * x ^ n) x := by
  have hp := hasDerivWithinAt_univ.mp
    (theorem_7_7_iii (hasDerivWithinAt_univ.mpr (hasDerivAt_id' x))
      (hasDerivWithinAt_univ.mpr h))
  have he : x * x ^ (n - 1) = x ^ n := by
    rw [← pow_succ', Nat.sub_add_cancel hn]
  rw [show (fun y : ℝ => y ^ (n + 1)) = (fun y => y) * (fun y => y ^ n)
      from funext fun y => pow_succ' y n,
    show ((n : ℝ) + 1) * x ^ n = x * ((n : ℝ) * x ^ (n - 1)) + x ^ n * 1 by
      rw [mul_left_comm x (n : ℝ), he]; ring]
  exact hp

abbrev InductionStepBySeparatingTheIdentityFactor := @note_171

theorem exercise_7_3_5 (n : ℕ) (hn : 0 < n) (x : ℝ) :
    HasDerivAt (fun y : ℝ => y ^ n) ((n : ℝ) * x ^ (n - 1)) x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  clear hn
  induction m with
  | zero => simpa using hasDerivAt_id' x
  | succ m ih => simpa only [Nat.cast_succ, Nat.succ_sub_one] using note_171 (Nat.succ_pos m) ih

abbrev PositivePowerDerivativeByInduction := exercise_7_3_5

theorem example_7_8_1 (x : ℝ) :
    HasDerivAt (fun y : ℝ => (y ^ 3 + 1) ^ 2) (6 * x ^ 5 + 6 * x ^ 2) x := by
  rw [Chapter05.p287_l14]
  have ht : Tendsto (fun y : ℝ => y) (𝓝[≠] x) (𝓝 x) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have h₁ := ((ht.pow 2).add (ht.mul_const x)).add_const (x ^ 2)
  have h₂ := ((ht.pow 3).add_const (x ^ 3)).add_const 2
  rw [show 6 * x ^ 5 + 6 * x ^ 2 =
    (x ^ 2 + x * x + x ^ 2) * (x ^ 3 + x ^ 3 + 2) by ring]
  refine (h₁.mul h₂).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact (eq_div_iff (sub_ne_zero.mpr (show y ≠ x from hy))).mpr (by ring)

abbrev SquaredCubicByFactoringTheDifferenceQuotient := example_7_8_1

theorem example_7_8_2 (x : ℝ) :
    HasDerivAt (fun y : ℝ => (y ^ 3 + 1) ^ 2) (6 * x ^ 5 + 6 * x ^ 2) x := by
  have h₆ : HasDerivAt (fun y : ℝ => y ^ 6) (6 * x ^ 5) x := by
    simpa using exercise_7_3_5 6 (by decide) x
  have h₃ : HasDerivAt (fun y : ℝ => y ^ 3) (3 * x ^ 2) x := by
    simpa using exercise_7_3_5 3 (by decide) x
  rw [show (fun y : ℝ => (y ^ 3 + 1) ^ 2) = (fun y => y ^ 6 + 2 * y ^ 3 + 1)
      from funext fun y => by ring,
    show 6 * x ^ 5 + 6 * x ^ 2 = 6 * x ^ 5 + 2 * (3 * x ^ 2) by ring]
  exact (h₆.add (h₃.const_mul 2)).add_const 1

abbrev SquaredCubicByExpansionAndAddition := example_7_8_2

theorem example_7_8_3 (x : ℝ) :
    HasDerivAt (fun y : ℝ => (y ^ 3 + 1) ^ 2) (6 * x ^ 5 + 6 * x ^ 2) x := by
  have h₃ : HasDerivAt (fun y : ℝ => y ^ 3) (3 * x ^ 2) x := by
    simpa using exercise_7_3_5 3 (by decide) x
  have h := hasDerivWithinAt_univ.mpr (h₃.add_const 1)
  rw [show (fun y : ℝ => (y ^ 3 + 1) ^ 2) =
        (fun y => y ^ 3 + 1) * (fun y => y ^ 3 + 1) from funext fun y => sq _,
    show 6 * x ^ 5 + 6 * x ^ 2 =
      (x ^ 3 + 1) * (3 * x ^ 2) + (x ^ 3 + 1) * (3 * x ^ 2) by ring]
  exact hasDerivWithinAt_univ.mp (theorem_7_7_iii h h)

abbrev SquaredCubicByProductRule := example_7_8_3

end Bruckner.ElementaryRealAnalysis.Chapter07
