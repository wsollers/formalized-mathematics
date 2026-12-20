import Lebl.TastyBitsOfSeveralComplexVariables.Chapter03.Gaussian
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Function.Jacobian

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter03
open Set Filter Metric Complex MeasureTheory Chapter01 InnerProductSpace
open scoped Topology Real
variable {n : ℕ}

abbrev Column (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev Entries (n : ℕ) := Fin n → Fin n → ℂ

def squareImage (A : Entries n) (x : Column n) :=
  p118_l25 (fun i => ∑ j, A i j * (x j : ℂ))

def matrixKernel (A : Entries n) (x : Column n) :=
  exp (-squareImage A x) * Matrix.det (Matrix.of A)

private lemma kernel_diff (x : Column n) : Differentiable ℂ (fun A => matrixKernel A x) := by
  simp only [matrixKernel,squareImage,p118_l25,Matrix.det_apply',Matrix.of_apply]
  fun_prop

private lemma kernel_cont :
    Continuous (fun p : Column n × Entries n => matrixKernel p.2 p.1) := by
  simp only [matrixKernel,squareImage,p118_l25,Matrix.det_apply',Matrix.of_apply]
  fun_prop

private lemma square_rescale (A : Entries n) (x : Column n) (s : ℝ) :
    squareImage A (s • x) = (s:ℂ)^2 * squareImage A x := by
  unfold squareImage p118_l25
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_pow,Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [mul_left_comm]

theorem p119_l03 {A : Entries n} (h : ∀ x ≠ 0, 0 < (squareImage A x).re) :
    ∃ g : Column n → ℝ, Integrable g ∧
      ∀ᶠ B in 𝓝 A, ∀ x, ‖matrixKernel B x‖ ≤ g x := by
  have near : ∀ᶠ p : Entries n × ℝ in 𝓝 (A,0), ∀ x ∈ sphere (0 : Column n) 1,
      p.2 < (squareImage p.1 x).re := by
    apply (isCompact_sphere _ _).eventually_forall_of_forall_eventually
    intro x hx
    exact (isOpen_lt (continuous_fst.snd : Continuous (fun q : (Entries n × ℝ) × Column n => q.1.2))
      (show Continuous (fun q => (squareImage q.1.1 q.2).re) by
        unfold squareImage p118_l25; fun_prop)).mem_nhds (h x (by rintro rfl; simp [mem_sphere] at hx))
  rw [nhds_prod_eq] at near
  obtain ⟨U,u,V,v,t⟩ := mem_prod_iff.mp near
  obtain ⟨c,hc,cv⟩ := (eventually_mem_nhdsWithin.and
    ((show ∀ᶠ a in 𝓝 (0:ℝ), a ∈ V from v).filter_mono
      (nhdsWithin_le_nhds (s := Ioi 0)))).exists
  have cp : 0 < c := hc
  let D := ‖Matrix.det (Matrix.of A)‖ + 1
  have d : Continuous (fun B : Entries n => ‖Matrix.det (Matrix.of B)‖) := by
    simp only [Matrix.det_apply',Matrix.of_apply]; fun_prop
  have i := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
    (show 0 < (c:ℂ).re from cp) 0 (0 : Column n)).norm
  have ig : Integrable (fun x : Column n => Real.exp (-c * ‖x‖^2)) := by
    simpa [norm_exp,← ofReal_pow] using i
  refine ⟨_,ig.mul_const D,?_⟩
  filter_upwards [u,(d.tendsto A).eventually (gt_mem_nhds
    (show ‖Matrix.det (Matrix.of A)‖ < D by unfold D; linarith))] with B hb db x
  have b : c * ‖x‖^2 ≤ (squareImage B x).re := by
    by_cases e : x = 0
    · simp [e,squareImage,p118_l25]
    have p := norm_pos_iff.mpr e
    have q : c < (squareImage B (‖x‖⁻¹ • x)).re :=
      t (show (B,c) ∈ U ×ˢ V from ⟨hb,cv⟩) _ (by
        simp [mem_sphere,norm_smul,abs_of_pos p,p.ne'])
    rw [square_rescale,← ofReal_pow,re_ofReal_mul,inv_pow,inv_mul_eq_div] at q
    exact ((lt_div_iff₀ (by positivity)).mp q).le
  rw [matrixKernel,norm_mul,norm_exp,neg_re]
  exact mul_le_mul (Real.exp_le_exp.mpr (by linarith)) db.le (norm_nonneg _) (Real.exp_pos _).le
abbrev LocalGaussianMajorant := @p119_l03

-- Use the same integrable envelope on a whole parameter ball. Schwarz
-- turns it into an envelope for the difference quotients, even when all
-- matrix entries are varied simultaneously.
theorem exercise_3_3_4 {A : Entries n} (h : ∀ x ≠ 0, 0 < (squareImage A x).re) :
    HasFDerivAt (fun B : Entries n => ∫ x, matrixKernel B x)
      (∫ x, fderiv ℂ (fun B => matrixKernel B x) A) A := by
  obtain ⟨g,ig,b⟩ := p119_l03 h
  obtain ⟨r,hr,t⟩ := Metric.mem_nhds_iff.mp b
  have m (B : Entries n) : AEStronglyMeasurable (matrixKernel B) volume :=
    (kernel_cont.comp (continuous_id.prodMk (continuous_const (y := B)))).aestronglyMeasurable
  have ia := ig.mono' (m A) (Eventually.of_forall (t (mem_ball_self hr)))
  have dm : AEStronglyMeasurable (fun x => fderiv ℂ (fun B => matrixKernel B x) A) volume :=
    ((measurable_fderiv_with_param ℂ (f := fun x B => matrixKernel B x) kernel_cont).comp
      (measurable_id.prodMk (measurable_const (a := A)))).aestronglyMeasurable
  refine (hasFDerivAt_integral_of_dominated_loc_of_lip' (F := matrixKernel)
    (ball_mem_nhds A hr) (fun B _ => m B) ia dm (Eventually.of_forall ?_)
    ((ig.add ig).div_const r) (Eventually.of_forall fun x => (kernel_diff x A).hasFDerivAt)).2
  intro x B hb
  rw [← dist_eq_norm_sub,← dist_eq_norm_sub]
  apply Complex.dist_le_div_mul_dist_of_mapsTo_ball (kernel_diff x).differentiableOn _ hb
  intro C hc
  rw [mem_closedBall,dist_eq_norm_sub]
  exact (norm_sub_le _ _).trans (add_le_add (t hc x) (t (mem_ball_self hr) x))
abbrev DifferentiateMatrixMass := @exercise_3_3_4

def coords (R : Column n →L[ℝ] Column n) : Entries n :=
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  fun i j => LinearMap.toMatrix b b R.toLinearMap i j

lemma coords_mul (R : Column n →L[ℝ] Column n) (x : Column n) (i : Fin n) :
    (∑ j, coords R i j * (x j : ℂ)) = (R x i : ℂ) := by
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  have e := congrFun (LinearMap.toMatrix_mulVec_repr b b R.toLinearMap x) i
  simpa [coords,b,Matrix.mulVec,dotProduct] using congrArg Complex.ofReal e

private lemma coords_sq (R : Column n →L[ℝ] Column n) (x : Column n) :
    squareImage (coords R) x = (‖R x‖:ℂ)^2 := by
  simp [squareImage,p118_l25,coords_mul,← ofReal_pow,EuclideanSpace.real_norm_sq_eq]

private lemma det_pos {A : Parts (Column n)} (h : A ∈ p118_l32 _) : 0 < A.1.det := by
  by_contra! e
  have d : Continuous (fun B : Parts (Column n) => B.1.det) :=
    ContinuousLinearMap.continuous_det.comp continuous_fst
  obtain ⟨B,b,z⟩ := (exercise_3_3_3 (E := Column n)).2.isPreconnected.intermediate_value₂
    h (exercise_3_3_6 (0 : Column n →L[ℝ] Column n) (by simp))
    d.continuousOn (continuousOn_const (c := (0:ℝ))) e
    (by change 0 ≤ LinearMap.det (LinearMap.id : Column n →ₗ[ℝ] Column n); simp)
  apply LinearMap.det_eq_zero_iff_ker_ne_bot.mp (show B.1.toLinearMap.det = 0 from z)
  rw [LinearMap.ker_eq_bot']
  intro x hx
  by_contra u
  change B.1 x = 0 at hx
  simpa [hx] using (b x u).1

theorem p118_l37 (R : Column n →L[ℝ] Column n) (h : 0 < R.det) :
    (∫ x, matrixKernel (coords R) x) = (π:ℂ)^((n:ℂ)/2) := by
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  have det : Matrix.det (Matrix.of (coords R)) = (R.det:ℂ) := by
    change (Matrix.map (LinearMap.toMatrix b b R.toLinearMap) Complex.ofRealHom).det = _
    erw [← RingHom.map_det Complex.ofRealHom,LinearMap.det_toMatrix]; rfl
  have inj : Function.Injective R.toLinearMap := LinearMap.ker_eq_bot.mp
    (by by_contra k; exact h.ne' (LinearMap.det_eq_zero_iff_ker_ne_bot.mpr k))
  have sur : Function.Surjective R := LinearMap.surjective_of_injective inj
  have jac := integral_image_eq_integral_abs_det_fderiv_smul volume MeasurableSet.univ
    (f := R) (f' := fun _ => R) (fun _ _ => R.hasFDerivAt.hasFDerivWithinAt) inj.injOn
    (fun x => exp (-(1:ℂ)*‖x‖^2))
  rw [image_univ,sur.range_eq,setIntegral_univ,setIntegral_univ,
    GaussianFourier.integral_cexp_neg_mul_sq_norm (by simp : 0 < (1:ℂ).re)] at jac
  simpa [Column,matrixKernel,coords_sq,det,abs_of_pos h,Complex.real_smul,mul_comm] using jac.symm
abbrev RealMatrixGaussian := @p118_l37

theorem lemma_3_3_4 (R B : Column n →L[ℝ] Column n) (h : (R,B) ∈ p118_l32 _) :
    (∫ x, matrixKernel (coords R + I • coords B) x) = (π:ℂ)^((n:ℂ)/2) := by
  let L (z : ℂ) := coords R + z • coords B
  let P (z : ℂ) := ∀ x ≠ 0, 0 < (squareImage (L z) x).re
  let G (z : ℂ) := ∫ x, matrixKernel (L z) x
  let S := (fun t : ℝ => (t:ℂ)*I) '' Icc 0 1
  have pre : IsPreconnected S := isPreconnected_Icc.image _ (by fun_prop)
  have zero : (0:ℂ) ∈ S := ⟨0,by simp,by simp⟩
  have one : I ∈ S := ⟨1,by simp,by simp⟩
  have d : Differentiable ℂ L := by unfold L; fun_prop
  have a : AnalyticOnNhd ℂ G S := by
    rintro _ ⟨t,ht,rfl⟩
    have p : P (t*I) := by
      intro x hx
      have b : ‖B x‖ < ‖R x‖ := (h x hx).2
      have u : (squareImage (L (t*I)) x).re = ‖R x‖^2 - t^2 * ‖B x‖^2 := by
        simp only [L,squareImage,p118_l25,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
          add_mul,Finset.sum_add_distrib,mul_assoc,← Finset.mul_sum,coords_mul]
        rw [re_sum,EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq,
          Finset.mul_sum,← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp [sq]; ring
      rw [u]
      have q : t * ‖B x‖ < ‖R x‖ := (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt b
      rw [← mul_pow]
      nlinarith [mul_nonneg ht.1 (norm_nonneg (B x))]
    have near : ∀ᶠ z in 𝓝 ((t:ℂ)*I), P z := by
      have k : ∀ᶠ z in 𝓝 ((t:ℂ)*I), ∀ x ∈ sphere (0:Column n) 1,
          0 < (squareImage (L z) x).re := by
        apply (isCompact_sphere _ _).eventually_forall_of_forall_eventually
        intro x hx
        exact (isOpen_lt continuous_const (show Continuous
          (fun q : ℂ × Column n => (squareImage (L q.1) q.2).re) by
            unfold L squareImage p118_l25; fun_prop)).mem_nhds
          (p x (by rintro rfl; simp [mem_sphere] at hx))
      filter_upwards [k] with z hz x hx
      have xp := norm_pos_iff.mpr hx
      have b := hz (‖x‖⁻¹ • x) (by simp [mem_sphere,norm_smul,abs_of_pos xp,xp.ne'])
      rw [square_rescale,← ofReal_pow,re_ofReal_mul] at b
      exact pos_of_mul_pos_right b (sq_nonneg _)
    exact (show DifferentiableOn ℂ G {z | P z} from fun z hz =>
      ((exercise_3_3_4 hz).differentiableAt.comp z (d z)).differentiableWithinAt).analyticAt near
  have real_eq : ∀ᶠ t : ℝ in 𝓝 0, G t = (π:ℂ)^((n:ℂ)/2) := by
    have e : 0 < R.det := det_pos h
    have ct : Continuous (fun t : ℝ => (R + t • B).det) :=
      ContinuousLinearMap.continuous_det.comp (by fun_prop)
    have zr : R + (0 : ℝ) • B = R := by ext x i; simp
    filter_upwards [(ct.tendsto 0).eventually
      (lt_mem_nhds (show 0 < (R + (0:ℝ) • B).det by rw [zr]; exact e))] with t ht
    have m : L t = coords (R + t • B) := by
      ext i j
      simp [L,coords,LinearMap.toMatrix_apply]
    unfold G; rw [m]; exact p118_l37 _ ht
  refine a.eqOn_of_preconnected_of_mem_closure
    (analyticOnNhd_const (v := (π:ℂ)^((n:ℂ)/2))) pre zero ?_ one
  refine mem_closure_iff.mpr fun V o v => ?_
  obtain ⟨t,ht,tv,eq⟩ := ((eventually_mem_nhdsWithin (s := {(0:ℝ)}ᶜ) (a := 0)).and
    (((show ∀ᶠ t : ℝ in 𝓝 0, (t:ℂ) ∈ V from
      continuous_ofReal.continuousAt.preimage_mem_nhds (by simpa using o.mem_nhds v)).and
        real_eq).filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨t,tv,eq,by simpa using ht⟩
abbrev ComplexMatrixGaussian := @lemma_3_3_4

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter03
