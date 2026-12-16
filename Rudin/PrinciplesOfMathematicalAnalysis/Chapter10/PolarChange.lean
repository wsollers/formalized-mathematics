import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.TubeVolume
import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.Ellipse
import Mathlib.Analysis.SpecialFunctions.PolarCoord

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
open Filter Topology Set
noncomputable section

open MeasureTheory Real
local notation "T" => polarCoord.symm
local notation "A" => Icc (0:ℝ) (2*π)
local notation "r" => fun p : ℝ × ℝ => √((Prod.fst p)^2 + (Prod.snd p)^2)

theorem exercise_10_9_det (p : ℝ × ℝ) :
    T p = (p.1*cos p.2,p.1*sin p.2) ∧ (fderiv ℝ T p).det = p.1 :=
  ⟨rfl,by rw [(hasFDerivAt_polarCoord_symm p).fderiv,det_fderivPolarCoordSymm]⟩
noncomputable abbrev PolarJacobian := @exercise_10_9_det

theorem helper_polar_radius (p : ℝ × ℝ) (h : 0 ≤ p.1) : (r) (T p) = p.1 := by
  rw [(exercise_10_9_det p).1]
  dsimp only
  rw [mul_pow,mul_pow,← mul_add,cos_sq_add_sin_sq,mul_one,Real.sqrt_sq h]
noncomputable abbrev PolarRadius := @helper_polar_radius

theorem exercise_10_9_range {S : Set ℝ} (u : S ⊆ Ici 0) :
    T '' (S ×ˢ A) = {p | (r) p ∈ S} := by
  ext p
  constructor
  · rintro ⟨q,h,rfl⟩
    change (r) (T q) ∈ S
    rw [helper_polar_radius q (u h.1)]; exact h.1
  intro h
  change (r) p ∈ S at h
  have z : ((r) p)^2 = p.1^2 + p.2^2 := Real.sq_sqrt (by positivity)
  by_cases e : (r) p = 0
  · refine ⟨((r) p,0),⟨h,le_rfl,by positivity⟩,?_⟩
    rw [(exercise_10_9_det _).1,e]
    rw [e] at z
    ext <;> simp <;> nlinarith [sq_nonneg p.1,sq_nonneg p.2]
  obtain ⟨t,a,b,c⟩ := helper_angle (x := p.1 / (r) p) (y := p.2 / (r) p)
    (by rw [div_pow,div_pow,← add_div,← z,div_self (pow_ne_zero _ e)])
  refine ⟨((r) p,t),⟨h,a⟩,?_⟩
  rw [(exercise_10_9_det _).1]
  simp [b,c,mul_div_cancel₀ _ e]
noncomputable abbrev PolarDiscImage := @exercise_10_9_range

theorem exercise_10_9_injective {S : Set ℝ} (u : S ⊆ Ici 0) :
    InjOn T (interior (S ×ˢ A)) := by
  rw [interior_prod_eq,interior_Icc]
  intro p hp q hq e
  have l : 0 < p.1 := by
    have a := interior_mono u hp.1
    rwa [interior_Ici] at a
  have a := (helper_polar_radius p l.le).symm.trans
    ((congrArg (r) e).trans (helper_polar_radius q (u (interior_subset hq.1))))
  rw [(exercise_10_9_det p).1,(exercise_10_9_det q).1,← a] at e
  exact Prod.ext a (helper_angle_unique hp.2 hq.2
    (mul_left_cancel₀ l.ne' (congrArg Prod.fst e)) (mul_left_cancel₀ l.ne' (congrArg Prod.snd e)))
noncomputable abbrev PolarInteriorInjective := @exercise_10_9_injective

theorem helper_convex_change {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure E)] {D : Set E} {g : E → E} (f : E → ℝ)
    (s : Convex ℝ D) (c : Differentiable ℝ g) (j : InjOn g (interior D))
    (h : IntegrableOn f (g '' D)) :
    IntegrableOn (fun x => |(fderiv ℝ g x).det| • f (g x)) D ∧
    (∫ y in g '' D, f y) = ∫ x in D, |(fderiv ℝ g x).det| • f (g x) := by
  have z := s.addHaar_frontier volume
  have e : D =ᵐ[volume] interior D := by
    filter_upwards [show ∀ᵐ x ∂volume, x ∉ frontier D by simpa [ae_iff] using z] with x hx
    exact propext ⟨fun a => Classical.byContradiction (fun b => hx ⟨subset_closure a,b⟩),fun b => interior_subset b⟩
  have q := addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume c.differentiableOn z
  have u : g '' D =ᵐ[volume] g '' interior D := by
    filter_upwards [show ∀ᵐ x ∂volume, x ∉ g '' frontier D by simpa [ae_iff] using! q] with x hx
    apply propext
    refine ⟨?_,fun h => image_mono interior_subset h⟩
    rintro ⟨y,h,rfl⟩
    refine ⟨y,?_,rfl⟩
    by_contra b
    exact hx ⟨y,⟨subset_closure h,b⟩,rfl⟩
  rw [integrableOn_congr_set_ae u] at h
  rw [setIntegral_congr_set u,setIntegral_congr_set e,integrableOn_congr_set_ae e]
  have a := fun x (_ : x ∈ interior D) => (c x).hasFDerivAt.hasFDerivWithinAt (s := interior D)
  exact ⟨(integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
    isOpen_interior.measurableSet a j f).mp h,
    integral_image_eq_integral_abs_det_fderiv_smul volume isOpen_interior.measurableSet a j f⟩
noncomputable abbrev ConvexChangeIgnoringFrontier := @helper_convex_change

theorem helper_polar_change {S : Set ℝ} (u : S ⊆ Ici 0) (v : Convex ℝ S) (m : MeasurableSet S)
    {f : ℝ × ℝ → ℝ} (h : IntegrableOn f {p | (r) p ∈ S}) :
    (∫ p in {p | (r) p ∈ S}, f p) = ∫ t in S, ∫ θ in A, t * f (T (t,θ)) := by
  rw [← exercise_10_9_range u] at h ⊢
  obtain ⟨i,e⟩ := helper_convex_change f (v.prod (convex_Icc _ _))
    (fun p => (hasFDerivAt_polarCoord_symm p).differentiableAt) (exercise_10_9_injective u) h
  rw [e]
  have b : volume.restrict (S ×ˢ A) = (volume.restrict S).prod (volume.restrict A) :=
    by rw [Measure.prod_restrict]; rfl
  rw [IntegrableOn,b] at i
  rw [b,integral_prod _ i]
  apply setIntegral_congr_fun m
  intro t ht
  apply setIntegral_congr_fun measurableSet_Icc
  intro θ _
  dsimp only
  rw [(exercise_10_9_det _).2]
  dsimp only
  rw [abs_of_nonneg (show 0 ≤ t from u ht),smul_eq_mul]
noncomputable abbrev PolarChangeOfVariables := @helper_polar_change

theorem exercise_10_9 {a : ℝ} {f : ℝ × ℝ → ℝ}
    (c : ContinuousOn f {p | (r) p ∈ Icc 0 a}) :
    (∫ p in {p | (r) p ∈ Icc 0 a}, f p) =
      ∫ t in Icc 0 a, ∫ θ in A, t * f (T (t,θ)) := by
  refine helper_polar_change Icc_subset_Ici_self (convex_Icc _ _) measurableSet_Icc
    (c.integrableOn_compact ?_)
  rw [← exercise_10_9_range Icc_subset_Ici_self]
  exact (isCompact_Icc.prod isCompact_Icc).image continuous_polarCoord_symm
noncomputable abbrev PolarDiscIntegral := @exercise_10_9

theorem exercise_10_10 {f : ℝ × ℝ → ℝ} (h : Integrable f) :
    (∫ p, f p) = ∫ t in Ici (0:ℝ), ∫ θ in A, t * f (T (t,θ)) := by
  have e : {p | (r) p ∈ Ici 0} = univ := eq_univ_of_forall fun _ => Real.sqrt_nonneg _
  have w := helper_polar_change (S := Ici (0:ℝ)) (Subset.refl _) (convex_Ici _)
    measurableSet_Ici (f := f) (by rw [e]; exact h.integrableOn)
  rwa [e,setIntegral_univ] at w
noncomputable abbrev PolarPlaneIntegral := @exercise_10_10

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
