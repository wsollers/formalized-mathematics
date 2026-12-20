import Lebl.TastyBitsOfSeveralComplexVariables.Chapter03.Graphs

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter03
open Complex Filter Metric Set Chapter01 Chapter02 InnerProductSpace
open scoped Real Topology ContDiff

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {f F : H → ℂ} {v : H}

private lemma on_radius (d : DiffContOnCl ℂ F (ball 0 1)) (hv : ‖v‖ = 1) :
    DiffContOnCl ℂ (fun z : ℂ => F (z • v)) (ball 0 1) := by
  let L := (ContinuousLinearMap.id ℂ ℂ).smulRight v
  have m : MapsTo L (ball 0 1) (ball 0 1) := by
    intro z hz; simpa [L,mem_ball,norm_smul,hv] using hz
  exact ⟨d.differentiableOn.comp L.differentiable.differentiableOn m,
    d.continuousOn.comp L.continuous.continuousOn (m.closure L.continuous)⟩

theorem exercise_3_4_3_recovery (d : DiffContOnCl ℂ F (ball 0 1)) (h : EqOn F f (sphere 0 1))
    (hv : ‖v‖ = 1) {t : ℂ} (ht : ‖t‖ < 1) :
    F (t • v) = (2 * π * I : ℂ)⁻¹ * ∮ z in C(0,1), f (z • v) / (z-t) := by
  rw [Chapter00.p011_l04 (on_radius d hv) (z := t) (by simpa [mem_ball] using ht)]
  congr 1
  apply circleIntegral.integral_congr zero_le_one
  intro z hz
  dsimp only
  rw [h (show z • v ∈ sphere 0 1 by simpa [mem_sphere,norm_smul,hv] using hz)]
abbrev RadialCauchyRecovery := @exercise_3_4_3_recovery

private lemma angular (g : ℂ → ℂ) (d : DiffContOnCl ℂ g (ball 0 1)) (k : ℕ) :
    (∫ t : ℝ in 0..2*π, g (exp (I*t)) * exp (I*t)^(k+1)) = 0 := by
  have q : DiffContOnCl ℂ (fun z => z^k * g z) (ball 0 1) :=
    ⟨(differentiableOn_id.pow _).mul d.differentiableOn,
      (continuousOn_id.pow _).mul d.continuousOn⟩
  apply mul_left_cancel₀ I_ne_zero
  rw [mul_zero,← q.circleIntegral_eq_zero zero_le_one,circleIntegral,
    ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  rw [deriv_circleMap,(Chapter00.p009_l26.2 t).1,smul_eq_mul,pow_succ]
  ring

def p129_l05 (f : H → ℂ) (v : H) (k : ℕ) :=
  ∫ t : ℝ in 0..2*π, f (exp (I*t) • v) * exp (I*t)^(k+1)
abbrev NegativeHopfMoment := @p129_l05

theorem exercise_3_4_8_necessary (d : DiffContOnCl ℂ F (ball 0 1))
    (h : EqOn F f (sphere 0 1)) (hv : ‖v‖ = 1) (k : ℕ) : p129_l05 f v k = 0 := by
  rw [p129_l05,← angular _ (on_radius d hv) k]
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  rw [h (show exp (I*t) • v ∈ sphere 0 1 by simp [mem_sphere,norm_smul,hv,norm_exp])]
abbrev BoundaryValuesHaveVanishingMoments := @exercise_3_4_8_necessary

-- Positive-frequency tests on the circle orbits cannot detect arbitrary
-- smooth functions of the projective direction.
theorem exercise_3_4_8_counterexample :
    ∃ g : EuclideanSpace ℂ (Fin 2) → ℂ, ContDiff ℝ ∞ g ∧
      (∀ x ∈ sphere 0 1, ∀ k, p129_l05 g x k = 0) ∧ ¬ SmoothCR (sphere 0 1) g := by
  let p : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
  let w : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1
  let T := innerSL ℂ (p+w)
  let g (x : EuclideanSpace ℂ (Fin 2)) : ℂ := (‖T x‖^2 : ℝ)
  have sm : ContDiff ℝ ∞ g :=
    by simpa [Function.comp_def,g] using! (ofRealCLM.contDiff.comp ((contDiff_norm_sq ℂ (n := ∞)).comp (T.contDiff.restrict_scalars ℝ)))
  refine ⟨g,sm,fun x _ k => ?_,fun cr => ?_⟩
  · have d : DiffContOnCl ℂ (fun _ : ℂ => g x) (ball 0 1) :=
      ⟨differentiableOn_const _,continuousOn_const⟩
    simpa [p129_l05,g,norm_smul,norm_exp] using angular _ d k
  · have hp : p ∈ sphere (0:EuclideanSpace ℂ (Fin 2)) 1 := by simp [p,mem_sphere,EuclideanSpace.norm_single]
    have r : DefiningFunction ∞ (sphere (0:EuclideanSpace ℂ (Fin 2)) 1) p radial := by
      rw [← frontier_ball _ one_ne_zero] at hp ⊢
      exact (p055_l11 _ hp).1
    have e : inner ℂ p w = 0 := by simp [p,w,EuclideanSpace.inner_single_left,EuclideanSpace.norm_single]
    have t : w ∈ ComplexTangent radial p := by
      simp [ComplexTangent,p064_l110,radial_deriv,real_inner_eq_re_inner (𝕜 := ℂ),
        inner_smul_right,e]
      change (inner ℂ p w).re = 0 ∧ (inner ℂ p (I • w)).re = 0
      simp [inner_smul_right,e]
    obtain ⟨G,⟨⟨V,hV,_,c⟩,a⟩,b⟩ := cr.2 p hp
    have q := (p111_l13 r (w := (w,I • w)) ⟨t.1,t.2⟩
      ((c.contDiffAt hV).differentiableAt (by simp)) (sm.differentiable (by simp) p) a).symm.trans
      (b radial r w t)
    let R := T.restrictScalars ℝ
    have d : fderiv ℝ g p =
        ofRealCLM.comp ((2 • innerSL ℝ (R p)).comp R) := by
      change fderiv ℝ (ofRealCLM ∘ ((fun z : ℂ => ‖z‖^2) ∘ R)) p = _
      have dn : Differentiable ℝ (fun z : ℂ => ‖z‖^2) := (contDiff_norm_sq ℂ (n := 1)).differentiable one_ne_zero
      rw [fderiv_comp _ ofRealCLM.differentiableAt ((dn.comp R.differentiable) _),
        fderiv_comp _ (dn _) R.differentiableAt,ContinuousLinearMap.fderiv,
        ContinuousLinearMap.fderiv,fderiv_norm_sq_apply]
    have p1 : T p = 1 := by simp [T,p,w,inner_add_left,EuclideanSpace.inner_single_left,EuclideanSpace.norm_single]
    have w1 : T w = 1 := by simp [T,p,w,inner_add_left,EuclideanSpace.inner_single_left,EuclideanSpace.norm_single]
    unfold p111_l11 at q
    rw [d] at q
    norm_num [R,p1,w1,real_inner_eq_re_inner (𝕜 := ℂ)] at q
abbrev ProjectiveMomentCounterexample := exercise_3_4_8_counterexample

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter03
