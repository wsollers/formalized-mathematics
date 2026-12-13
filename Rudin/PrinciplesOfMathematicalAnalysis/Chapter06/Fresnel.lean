import Rudin.PrinciplesOfMathematicalAnalysis.Chapter06.Oscillation

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter06
open Filter Topology Set
noncomputable section
variable {a b c x y z m M ε : ℝ} {f g α β : ℝ → ℝ}
  {P Q : List ℝ} {W V : ℝ → ℝ → ℝ}

open Real
def exercise_6_13_window (x : ℝ) := RiemannIntegral (fun t => sin (t^2)) x (x+1)
noncomputable abbrev FresnelWindow := @exercise_6_13_window

theorem helper_frequency (hx : 0 < x) :
    HasDerivAt (fun t : ℝ => 1/(2*t)) (-(1/(2*x^2))) x := by
  convert! (hasDerivAt_const x (1:ℝ)).div ((hasDerivAt_id' x).const_mul 2) (by positivity) using 1
  field_simp; ring
noncomputable abbrev QuadraticReciprocalFrequencyDerivative := @helper_frequency

theorem helper_fresnel (hx : 0 < x) (h : x < b) :
    |RiemannIntegral (fun t => sin (t^2)) x b| < 2*(1/(2*x)) ∧
    RiemannIntegral (fun t => sin (t^2)) x b +
      RiemannIntegral (fun t => cos (t^2)*(1/(2*t^2))) x b =
      cos (x^2)*(1/(2*x))-cos (b^2)*(1/(2*b)) := by
  apply helper_phase_estimate (F := fun t => t^2) (A := fun t => 1/(2*t))
    (B := fun t => 1/(2*t^2)) h (by fun_prop)
  · exact fun t ht => (helper_frequency (hx.trans_le ht.1)).continuousAt.continuousWithinAt
  · intro t ht
    have := hx.trans_le ht.1
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch := positivity)
  · intro t ht; have := hx.trans_le ht.1; positivity
  · intro t ht; have := hx.trans_le ht.1; positivity
  · intro t ht
    convert! (hasDerivAt_id' t).pow 2 using 1
    simp
  exact fun t ht => helper_frequency (hx.trans ht.1)
noncomputable abbrev QuadraticPhaseIntegrationByParts := @helper_fresnel

theorem exercise_6_13 (hx : 0 < x) : |FresnelWindow x| < 1/x := by
  exact (helper_fresnel hx (lt_add_one x)).1.trans_eq (by ring)
noncomputable abbrev FresnelWindowDecay := @exercise_6_13

theorem exercise_6_13_error (hx : 0 < x) :
    |2*x*FresnelWindow x - (cos (x^2)-cos ((x+1)^2))| < 5/x := by
  let r := RiemannIntegral (fun t => cos (t^2)*(1/(2*t^2))) x (x+1)
  have T : FresnelWindow x + r = _ := (helper_fresnel hx (lt_add_one x)).2
  have I := abs_le.mp (abs_cos_le_one ((x+1)^2))
  rcases le_total x 1 with h|h
  · have J := abs_le.mp (abs_cos_le_one (x^2))
    have K := abs_lt.mp (exercise_6_13 hx)
    have L := (lt_div_iff₀ hx).mp K.2
    have M : -1 < FresnelWindow x*x := by
      rw [← neg_div] at K
      exact (div_lt_iff₀ hx).mp K.1
    apply lt_of_lt_of_le _ (show 4 ≤ 5/x from (le_div_iff₀ hx).mpr (by linarith))
    rw [abs_lt]; constructor <;> linarith
  have D (t : ℝ) (ht : 0 < t) :
      HasDerivAt (fun u : ℝ => 1/(4*u^3)) (-(3/(4*t^4))) t := by
    convert! (hasDerivAt_const t (1:ℝ)).div (((hasDerivAt_id' t).pow 3).const_mul 4)
      (by simp only [Pi.pow_apply]; positivity) using 1
    simp only [Pi.pow_apply]; field_simp; ring
  have K : |r| ≤ 2*(1/(4*x^3)) := by
    apply helper_phase_error (F := fun t => t^2) (A := fun t => 1/(4*t^3))
      (B := fun t => 3/(4*t^4)) (f := fun t => 1/(2*t^2)) (lt_add_one x).le (by fun_prop)
    · exact fun t ht => (D t (hx.trans_le ht.1)).continuousAt.continuousWithinAt
    · intro t ht; have := hx.trans_le ht.1
      apply ContinuousAt.continuousWithinAt; fun_prop (disch := positivity)
    · intro t ht; have := hx.trans_le ht.1
      apply ContinuousAt.continuousWithinAt; fun_prop (disch := positivity)
    · intro t ht; have := hx.trans_le ht.1; positivity
    · intro t ht; have := hx.trans_le ht.1; positivity
    · intro t ht; have p := hx.trans ht.1
      convert! (((hasDerivAt_id' t).pow 2).sin.mul (D t p)) using 1
      simp only [Pi.pow_apply]; field_simp; ring
    exact fun t ht => D t (hx.trans ht.1)
  have E : 2*x*FresnelWindow x - (cos (x^2)-cos ((x+1)^2)) =
      cos ((x+1)^2)/(x+1) - 2*x*r := by
    rw [eq_sub_of_add_eq T]; field_simp; ring
  rw [E]
  apply (abs_sub _ _).trans_lt
  rw [abs_div,abs_of_pos (by positivity : 0 < x+1),abs_mul,abs_of_pos (by positivity : 0 < 2*x)]
  apply (add_le_add (div_le_div_of_nonneg_right (abs_cos_le_one _) (by positivity))
    (mul_le_mul_of_nonneg_left K (by positivity))).trans_lt
  field_simp
  nlinarith [sq_nonneg (x-1)]
noncomputable abbrev FresnelFirstOrderRemainder := @exercise_6_13_error

theorem exercise_6_13_convergence :
    ∃ L, HasImproperIntegralAtInfinity (fun t => sin (t^2)) 0 L := by
  let f := fun t : ℝ => sin (t^2)
  let u := fun b => RiemannIntegral f 0 b
  have H (b : ℝ) (hb : 0 ≤ b) : RiemannIntegrable f 0 b :=
    theorem_6_8 hb (monotone_id.monotoneOn _) (by unfold f; fun_prop)
  suffices ∃ L, Tendsto u atTop (𝓝 L) by
    obtain ⟨L,T⟩ := this
    exact ⟨L,H,T⟩
  apply (cauchy_iff_exists_le_nhds (l := map u atTop)).mp
  refine Metric.cauchy_iff.mpr ⟨inferInstance,fun ε he => ?_⟩
  let a := 2/ε
  have p : 0 < a := by unfold a; positivity
  have K (b : ℝ) (h : a < b) : dist (u b) (u a) < ε/2 := by
    have T : u a + RiemannIntegral f a b = u b :=
      (theorem_6_12_c (H b (p.trans h).le) p.le h.le).2.2
    rw [Real.dist_eq,← T,add_sub_cancel_left]
    exact (helper_fresnel p h).1.trans_eq (by unfold a; field_simp)
  refine ⟨u '' Ioi a,image_mem_map (Ioi_mem_atTop a),?_⟩
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  linarith [K x hx,K y hy,dist_triangle_right (u x) (u y) (u a)]
noncomputable abbrev ConvergenceOfFresnelSineIntegral := @exercise_6_13_convergence

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter06
