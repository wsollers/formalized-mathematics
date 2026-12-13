import Bruckner.ElementaryRealAnalysis.Chapter05.LimitCompositionDirichlet
import Mathlib.NumberTheory.DiophantineApproximation.Basic

/-! Exercise 7.2.23. The exceptional value assigned at zero in §5.2.6
matters: the function is continuous there, but its right derivative still
fails to exist. All derivatives below are relative to the closed interval. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter07

open Filter Set
open scoped Topology
open Chapter04 (RationalPoints)
open Chapter05 (DirichletOnUnitInterval p319_l15)

noncomputable section

theorem p427_l15_obstruction :
    (0 : ℝ) ∈ RationalPoints ∩ Icc (0 : ℝ) 1 ∧
    ContinuousWithinAt DirichletOnUnitInterval (Icc 0 1) 0 :=
  ⟨⟨Chapter05.p320_l04_obstruction.1, le_rfl, zero_le_one⟩, Chapter05.p320_l04_obstruction.2⟩

abbrev TheAssignedZeroIsARationalContinuityPoint := p427_l15_obstruction

theorem p427_l15_corrected {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hq : x ∈ RationalPoints) :
    ¬ ContinuousWithinAt DirichletOnUnitInterval (Icc 0 1) x ↔ x ≠ 0 := by
  rw [Chapter05.p320_l04_corrected x hx, or_iff_right (show ¬ Irrational x from fun h => h hq)]

abbrev DirichletDiscontinuityAmongRationalsExceptZero := @p427_l15_corrected

private theorem dirichletSlopeEstimate {x d : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hd : HasDerivWithinAt DirichletOnUnitInterval d (Icc 0 1) x) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ Icc (0 : ℝ) 1, y ≠ x → |y - x| < δ →
      |(DirichletOnUnitInterval y - DirichletOnUnitInterval x) / (y - x) - d| < 1 / 2 := by
  have ha : x ∈ derivedSet (Icc (0 : ℝ) 1) := by
    rwa [(Chapter04.example_4_6_2 (zero_lt_one : (0 : ℝ) < 1)).2]
  have ht := hasDerivWithinAt_iff_tendsto_slope.mp hd
  obtain ⟨δ, hδ, h⟩ := (Chapter05.definition_5_1 ha _ _).mp ht (1 / 2) (by norm_num)
  refine ⟨δ, hδ, fun y hy hn hdist => ?_⟩
  rw [← slope_def_field]
  exact h y hy hn hdist

theorem exercise_7_2_23_zero :
    ¬ DifferentiableWithinAt ℝ DirichletOnUnitInterval (Icc 0 1) 0 := by
  intro hd
  obtain ⟨δ, hδ, h⟩ := dirichletSlopeEstimate ⟨le_rfl, zero_le_one⟩ hd.hasDerivWithinAt
  have hmin : 0 < min δ 1 := lt_min hδ zero_lt_one
  obtain ⟨y, hy, hy₀, hy₁⟩ := exists_irrational_btwn hmin
  obtain ⟨hyδ, hyu⟩ := lt_min_iff.mp hy₁
  have hzero := h y ⟨hy₀.le, hyu.le⟩ hy₀.ne' (by rwa [sub_zero, abs_of_pos hy₀])
  rw [p319_l15.2.1 y hy, p319_l15.1, sub_zero, zero_div] at hzero
  -- The reduced denominator of 1/(n+1) really is n+1, so its slope is one.
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hmin
  let q : ℚ := (↑(n + 1) : ℚ)⁻¹
  have hq : (q : ℝ) = 1 / ((n : ℝ) + 1) := by
    simp only [q, Rat.cast_inv, Rat.cast_natCast, Nat.cast_add, Nat.cast_one, Rat.cast_add, Rat.cast_one, one_div]
  have hp : 0 < (q : ℝ) := by rw [hq]; positivity
  have hden : q.den = n + 1 := Rat.inv_natCast_den_of_pos (Nat.succ_pos n)
  have hvalue : DirichletOnUnitInterval q = (q : ℝ) := by
    rw [p319_l15.2.2 q hp.ne', hden, Nat.cast_add, Nat.cast_one, hq]
  obtain ⟨hqδ, hqu⟩ := lt_min_iff.mp (hq.trans_lt hn)
  have hone := h q ⟨hp.le, hqu.le⟩ hp.ne' (by rwa [sub_zero, abs_of_pos hp])
  simp only [hvalue, p319_l15.1, sub_zero, div_self hp.ne'] at hone
  linarith [(abs_lt.mp hzero).1, (abs_lt.mp hone).2]

abbrev DirichletHasNoRightDerivativeAtTheAssignedZero := exercise_7_2_23_zero

theorem exercise_7_2_23_rational {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hq : x ∈ RationalPoints) :
    ¬ DifferentiableWithinAt ℝ DirichletOnUnitInterval (Icc 0 1) x := by
  by_cases hz : x = 0
  · subst x
    exact exercise_7_2_23_zero
  exact fun hd => (p427_l15_corrected hx hq).mpr hz hd.hasDerivWithinAt.continuousWithinAt

abbrev DirichletHasNoDerivativeAtAnyRationalInItsDomain := @exercise_7_2_23_rational

theorem exercise_7_2_23 {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hi : Irrational x) :
    ¬ DifferentiableWithinAt ℝ DirichletOnUnitInterval (Icc 0 1) x := by
  intro hf
  let d := derivWithin DirichletOnUnitInterval (Icc 0 1) x
  obtain ⟨δ, hδ, h⟩ := dirichletSlopeEstimate (d := d) hx hf.hasDerivWithinAt
  have h₀ : 0 < x := hx.1.lt_of_ne hi.ne_zero.symm
  have h₁ : x < 1 := hx.2.lt_of_ne hi.ne_one
  let r := min δ (min x (1 - x))
  have hr : 0 < r := lt_min hδ (lt_min h₀ (sub_pos.mpr h₁))
  obtain ⟨n, hn⟩ := exists_nat_gt (max (|d| + 1) (1 / r))
  obtain ⟨hn₁, hn₂⟩ := max_lt_iff.mp hn
  have hnp : 0 < (n : ℝ) := (one_div_pos.mpr hr).trans hn₂
  have hp : 0 < (n : ℝ) + 1 := by positivity
  -- Dirichlet approximation supplies a reduced q with error at most
  -- 1/((n+1) * q.den). Mere density of the rationals would not suffice.
  obtain ⟨q, hq, _⟩ := Real.exists_rat_abs_sub_le_and_den_le x (Nat.cast_pos.mp hnp)
  have hden : (1 : ℝ) ≤ q.den := by exact_mod_cast (q.den_pos : 1 ≤ q.den)
  have hd : 0 < (q.den : ℝ) := zero_lt_one.trans_le hden
  have hprod : |(q : ℝ) - x| * ((n : ℝ) + 1) ≤ 1 / (q.den : ℝ) := by
    rw [le_div_iff₀ hd, mul_assoc, abs_sub_comm]
    exact (le_div_iff₀ (mul_pos hp hd)).mp hq
  have hnear : |(q : ℝ) - x| < r := by
    refine lt_of_le_of_lt (b := 1 / ((n : ℝ) + 1)) ?_ ((one_div_lt hp hr).mpr (by linarith))
    exact (le_div_iff₀ hp).mpr (hprod.trans (by simpa using one_div_le_one_div_of_le zero_lt_one hden))
  obtain ⟨hnearδ, hnear'⟩ := lt_min_iff.mp hnear
  obtain ⟨hnear₀, hnear₁⟩ := lt_min_iff.mp hnear'
  have hq₀ : 0 < (q : ℝ) := by linarith [(abs_lt.mp hnear₀).1]
  have hq₁ : (q : ℝ) < 1 := by linarith [(abs_lt.mp hnear₁).2]
  have hne := (hi.ne_rat q).symm
  have hs := h q ⟨hq₀.le, hq₁.le⟩ hne hnearδ
  rw [p319_l15.2.2 q hq₀.ne', p319_l15.2.1 x hi, sub_zero] at hs
  have hb : (n : ℝ) + 1 ≤ |(1 / (q.den : ℝ)) / ((q : ℝ) - x)| := by
    rw [abs_div, abs_of_pos (one_div_pos.mpr hd),
      le_div_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hne)), mul_comm]
    exact hprod
  have hu := (abs_abs_sub_abs_le_abs_sub _ _).trans_lt hs
  linarith [(abs_lt.mp hu).2]

abbrev DirichletHasNoDerivativeAtAnyIrrationalInItsDomain := @exercise_7_2_23

end
end Bruckner.ElementaryRealAnalysis.Chapter07
