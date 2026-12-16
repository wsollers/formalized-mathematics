import Rudin.PrinciplesOfMathematicalAnalysis.Chapter09.CubicLevel

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter09
open Filter Topology Set
noncomputable section

def exercise_9_22_map (p : ℝ × ℝ) := 2*p.1^3+6*p.1*p.2^2-3*p.1^2+3*p.2^2
noncomputable abbrev MixedCubic := @exercise_9_22_map
local notation "F" => exercise_9_22_map

theorem exercise_9_22_dx (x y : ℝ) : HasDerivAt (fun t => F (t,y)) (6*(x^2+y^2-x)) x := by
  have d := hasDerivAt_id' x
  have h := ((((d.pow 3).const_mul 2).add ((d.const_mul 6).mul_const (y^2))).sub
    ((d.pow 2).const_mul 3)).add_const (3*y^2)
  convert h using 1 <;> try rfl
  all_goals norm_num <;> ring
noncomputable abbrev MixedFirstPartial := @exercise_9_22_dx

theorem exercise_9_22_dy (x y : ℝ) : HasDerivAt (fun t => F (x,t)) (6*y*(2*x+1)) y := by
  have d := hasDerivAt_id' y
  have h := ((((d.pow 2).const_mul (6*x)).const_add (2*x^3)).sub_const (3*x^2)).add
    ((d.pow 2).const_mul 3)
  convert h using 1 <;> try rfl
  all_goals norm_num <;> ring
noncomputable abbrev MixedSecondPartial := @exercise_9_22_dy

theorem exercise_9_22 (x y : ℝ) :
    (deriv (fun t => F (t,y)) x = 0 ∧ deriv (fun t => F (x,t)) y = 0) ↔
      (x = 0 ∨ x = 1) ∧ y = 0 := by
  rw [(exercise_9_22_dx x y).deriv,(exercise_9_22_dy x y).deriv]
  constructor
  · rintro ⟨p,q⟩
    have h : 2*x+1 ≠ 0 := by intro e; nlinarith [sq_nonneg x,sq_nonneg y]
    have e : y = 0 := by simpa [h] using q
    exact ⟨by simpa [sub_eq_zero] using (show x*(x-1) = 0 by rw [e] at p; linarith), e⟩
  rintro ⟨(rfl|rfl),rfl⟩ <;> norm_num
noncomputable abbrev MixedCubicLevelSet := @exercise_9_22

theorem exercise_9_22_extrema (x y : ℝ) :
    (IsLocalMin F (x,y) ↔ x = 1 ∧ y = 0) ∧ ¬ IsLocalMax F (x,y) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro h
    obtain ⟨a,rfl⟩ := (exercise_9_22 x y).mp (helper_extreme_partials (.inl h))
    rcases a with rfl|e
    · have T : Tendsto (fun t : ℝ => (t,(0:ℝ))) (𝓝[<] 0) (𝓝 (0,0)) :=
        (continuous_id.prodMk continuous_const).continuousAt.mono_left nhdsWithin_le_nhds
      obtain ⟨t,ht,H⟩ := ((show ∀ᶠ t in 𝓝[<] (0:ℝ), t < 0 from self_mem_nhdsWithin).and
        (T.eventually h)).exists
      change F (0,0) ≤ F (t,0) at H
      simp only [exercise_9_22_map] at H
      nlinarith [mul_neg_of_pos_of_neg (sq_pos_of_ne_zero ht.ne) ht]
    exact ⟨e,rfl⟩
  · rintro ⟨rfl,rfl⟩
    have L : ∀ᶠ p : ℝ × ℝ in 𝓝 (1,0), 0 < p.1 :=
      (continuous_fst.tendsto (1,0)).eventually (lt_mem_nhds one_pos)
    filter_upwards [L] with p hp
    change F (1,0) ≤ F p
    simp only [exercise_9_22_map]
    nlinarith [mul_nonneg (sq_nonneg (p.1-1)) hp.le, mul_nonneg (sq_nonneg p.2) hp.le,
      sq_nonneg (p.1-1)]
  intro h
  obtain ⟨a,rfl⟩ := (exercise_9_22 x y).mp (helper_extreme_partials (.inr h))
  have T : Tendsto (fun t : ℝ => (x,t)) (𝓝[>] 0) (𝓝 (x,0)) :=
    (continuous_const.prodMk continuous_id).continuousAt.mono_left nhdsWithin_le_nhds
  obtain ⟨t,ht,H⟩ := ((show ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t from self_mem_nhdsWithin).and
    (T.eventually h)).exists
  change F (x,t) ≤ F (x,0) at H
  simp only [exercise_9_22_map] at H
  rcases a with rfl|rfl <;> nlinarith
noncomputable abbrev MixedExtrema := @exercise_9_22_extrema

theorem exercise_9_22_zero (x y : ℝ) :
    F (x,y) = 0 ↔ -1/2 < x ∧ x ≤ 3/2 ∧ y^2 = x^2*(3-2*x)/(6*x+3) := by
  simp only [exercise_9_22_map]
  constructor
  · intro h
    have lo : -1/2 < x := by
      by_contra! e
      nlinarith [mul_nonpos_of_nonpos_of_nonneg (show 6*x+3 ≤ 0 by linarith) (sq_nonneg y),
        mul_pos (sq_pos_of_ne_zero (by linarith : x ≠ 0)) (by linarith : 0 < 3-2*x)]
    refine ⟨lo,?_,(eq_div_iff (by linarith : 6*x+3 ≠ 0)).mpr (by linarith)⟩
    by_contra! e
    nlinarith [mul_nonneg (show 0 ≤ 6*x+3 by linarith) (sq_nonneg y),
      mul_neg_of_pos_of_neg (sq_pos_of_ne_zero (by linarith : x ≠ 0)) (by linarith : 3-2*x < 0)]
  rintro ⟨lo,_,h⟩
  linarith [(eq_div_iff (by linarith : 6*x+3 ≠ 0)).mp h]
noncomputable abbrev MixedZeroCurve := @exercise_9_22_zero

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter09
