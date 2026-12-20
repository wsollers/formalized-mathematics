import Lebl.TastyBitsOfSeveralComplexVariables.Chapter05.Orthogonality
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter05
open Chapter01 MeasureTheory Set Metric Filter
open scoped Real InnerProductSpace ComplexConjugate
variable {n : ℕ} [NeZero n]

abbrev deg (a : MultiIndex n) := p018_l79 a
abbrev multiFact (a : MultiIndex n) := p018_l82 a

lemma multiFact_pos (a : MultiIndex n) : 0 < multiFact a :=
  Finset.prod_pos fun _ _ => Nat.factorial_pos _

private def moment (a : MultiIndex n) (x : E n) := ‖p018_l35 ((euclid n).symm x) a‖^2

private lemma gaussian_plane (k : ℕ) :
    (∫ z : ℂ, (‖z‖^k)^2 * Real.exp (-(‖z‖^2))) = π * k.factorial := by
  have h := Complex.integral_rpow_mul_exp_neg_rpow (p := 2) (q := ((k*2 : ℕ) : ℝ))
    (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) (k*2)])
  rw [show (((k*2:ℕ):ℝ)+2)/2 = (k:ℝ)+1 by push_cast; ring,Real.Gamma_nat_eq_factorial] at h
  simp only [Real.rpow_natCast,Real.rpow_two,pow_mul] at h
  rw [h]; ring

private lemma gaussian_product (a : MultiIndex n) :
    (∫ z : Space n, moment a (euclid n z) * Real.exp (-(‖euclid n z‖^2))) =
      π^n * multiFact a := by
  let f (i : Fin n) (z : ℂ) := (‖z‖^(a i))^2 * Real.exp (-(‖z‖^2))
  have e (z : Space n) : moment a (euclid n z) * Real.exp (-(‖euclid n z‖^2)) =
      ∏ i, f i (z i) := by
    rw [moment,ContinuousLinearEquiv.symm_apply_apply,p018_l40,EuclideanSpace.norm_sq_eq,
      ← Finset.sum_neg_distrib,Real.exp_sum,← Finset.prod_pow]
    simp only [f,Finset.prod_mul_distrib]
    <;> rfl
  simp_rw [e]
  rw [integral_fintype_prod_volume_eq_prod f]
  simp [f,gaussian_plane,Finset.prod_mul_distrib,multiFact,p018_l82]

private lemma gaussian_ray (k : ℕ) :
    (∫ r in Ioi (0:ℝ), r^(2*k+1) * Real.exp (-(r^2))) = k.factorial / 2 := by
  have h := integral_rpow_mul_exp_neg_rpow (p := 2) (q := ((2*k+1 : ℕ) : ℝ))
    (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) (2*k+1)])
  rw [show (((2*k+1:ℕ):ℝ)+1)/2 = (k:ℝ)+1 by push_cast; ring,Real.Gamma_nat_eq_factorial] at h
  simp only [Real.rpow_natCast,Real.rpow_two] at h
  rw [h]; ring

-- Compare two Haar measures by integrating the same positive Gaussian.
-- This avoids identifying the product norm with the Euclidean norm.
lemma euclid_volume (n : ℕ) [NeZero n] :
    MeasurePreserving (euclid n) volume volume := by
  let μ := (volume : Measure (Space n)).map (euclid n)
  let c := Measure.addHaarScalarFactor μ volume
  have eq : μ = c • volume := Measure.isAddLeftInvariant_eq_smul _ _
  have prod : (∫ x : E n, Real.exp (-(‖x‖^2)) ∂μ) = π^n := by
    erw [show μ = volume.map (euclid n) from rfl,
      (euclid n).toHomeomorph.measurableEmbedding.integral_map]
    simpa [moment,p018_l35,multiFact,p018_l82] using gaussian_product (0 : MultiIndex n)
  have pn := NeZero.pos n
  have fact : n.factorial = n * (n-1).factorial := by
    simpa [Nat.sub_add_cancel pn] using Nat.factorial_succ (n-1)
  have rad : (∫ x : E n, Real.exp (-(‖x‖^2))) = π^n := by
    rw [integral_fun_norm_addHaar volume (fun t => Real.exp (-(t^2))),
      dimension,p159_l06 0 one_pos,one_pow,one_mul,fact]
    simp only [smul_eq_mul,nsmul_eq_mul,show 2*n-1 = 2*(n-1)+1 by omega,gaussian_ray]
    push_cast
    field_simp
    <;> ring
  rw [eq,integral_smul_nnreal_measure,rad,NNReal.smul_def,smul_eq_mul] at prod
  have one : c = 1 := by
    apply Subtype.ext
    exact mul_right_cancel₀ (by positivity : π^n ≠ 0) (prod.trans (one_mul _).symm)
  exact ⟨(euclid n).continuous.measurable,by change μ = _; rw [eq,one,one_smul]⟩

private lemma split_radial (a : MultiIndex n) (g : ℝ → ℝ) :
    (∫ x : E n, moment a x * g ‖x‖) =
      (∫ x : Sphere n, moment a x ∂(volume : Measure (E n)).toSphere) *
        ∫ r in Ioi (0:ℝ), r^(2*(deg a + (n-1))+1) * g r := by
  let F (x : E n) := moment a x * g ‖x‖
  let R (r : ℝ) := r^(2*deg a) * g r
  let u := homeomorphUnitSphereProd (E n)
  have sep (x : Sphere n) (r : Ioi (0:ℝ)) : F (r.val • x.val) = moment a x * R r := by
    have h : ‖x.val‖ = 1 := by simpa [mem_sphere] using x.property
    have p : 0 < r.val := r.property
    simp only [F,moment,R,norm_smul,Real.norm_of_nonneg p.le,h,mul_one,
      ← Complex.coe_smul,map_smul,p018_l40,Pi.smul_apply,smul_eq_mul,norm_mul,
      Complex.norm_real,Real.norm_of_nonneg p.le,mul_pow,Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum,deg,p018_l79]
    rw [← pow_mul,Nat.mul_comm (∑ i, a i) 2]
    ring
  have rad : (∫ r : Ioi (0:ℝ), R r ∂Measure.volumeIoiPow (2*n-1)) =
      ∫ r in Ioi (0:ℝ), r^(2*(deg a + (n-1))+1) * g r := by
    simp only [Measure.volumeIoiPow,ENNReal.ofReal]
    rw [integral_withDensity_eq_integral_smul,
      integral_subtype_comap measurableSet_Ioi (fun r => Real.toNNReal (r^(2*n-1)) • R r)]
    · apply setIntegral_congr_fun measurableSet_Ioi
      intro r hr
      dsimp only
      unfold R
      rw [NNReal.smul_def,Real.coe_toNNReal _ (pow_nonneg (mem_Ioi.mp hr).le _),
        smul_eq_mul,← mul_assoc,← pow_add]
      have := NeZero.pos n
      rw [show 2*n-1+2*deg a = 2*(deg a+(n-1))+1 by omega]
    exact (measurable_subtype_coe.pow_const _).real_toNNReal
  have m := (volume : Measure (E n)).measurePreserving_homeomorphUnitSphereProd.integral_comp
    u.measurableEmbedding (fun y => moment a y.1.val * R y.2.val)
  rw [dimension,integral_prod_mul (fun x : Sphere n => moment a x.val) (fun r : Ioi (0:ℝ) => R r.val),rad] at m
  conv_lhs => rw [← restrict_compl_singleton (μ := (volume : Measure (E n))) 0,
    ← integral_subtype_comap (measurableSet_singleton _).compl F]
  rw [← m]
  apply integral_congr_ae
  filter_upwards with x
  have eq := congrArg (fun y : ({0}ᶜ : Set (E n)) => F y.val) (u.symm_apply_apply x)
  have res := eq.symm.trans (sep (u x).1 (u x).2)
  exact res

theorem p165_l27 (a : MultiIndex n) :
    ‖edgeMono (surfaceArea n) a‖^2 =
      2 * π^n * multiFact a / (deg a + (n-1)).factorial := by
  let F := edgeMono (surfaceArea n) a
  have h : ‖F‖^2 = (∫ x : Surface (UnitBall n), ‖p018_l35 x.val a‖^2 ∂surfaceArea n) := by
    apply Complex.ofReal_injective
    rw [← integral_complex_ofReal,Complex.ofReal_pow,← RCLike.ofReal_eq_complex_ofReal,← inner_self_eq_norm_sq_to_K,p165_l20]
    apply integral_congr_ae
    filter_upwards [edgeMono_eval (surfaceArea n) a] with x hx
    erw [show F.val x = p018_l35 x.val a from hx,(Chapter00.p006_l28 _).1]
    simp
  unfold F at h
  unfold surfaceArea at h
  rw [(unitHomeo n).symm.measurableEmbedding.integral_map] at h
  have e := gaussian_product a
  rw [(euclid_volume n).integral_comp (euclid n).toHomeomorph.measurableEmbedding
    (fun x => moment a x * Real.exp (-(‖x‖^2))),split_radial a (fun r => Real.exp (-(r^2))),
    gaussian_ray] at e
  erw [h,eq_div_iff (by positivity)]
  change (∫ x : Sphere n, moment a x ∂(volume : Measure (E n)).toSphere) * _ = _
  linear_combination 2 * e
abbrev SphereMonomialMoment := @p165_l27

theorem p164_l77 (a : MultiIndex n) :
    ‖bulkMono a‖^2 = π^n * multiFact a / (deg a + n).factorial := by
  let g := (Iio (1:ℝ)).indicator (fun _ => (1:ℝ))
  let k := deg a + (n-1)
  have pn := NeZero.pos n
  have ray : (∫ r in Ioi (0:ℝ), r^(2*k+1) * g r) = 1 / (2*(k+1:ℝ)) := by
    have t (r : ℝ) : r^(2*k+1) * g r = (Iio (1:ℝ)).indicator (fun x => x^(2*k+1)) r := by
      by_cases h : r < 1 <;> simp [g,h]
    simp_rw [t]
    rw [integral_indicator measurableSet_Iio,Measure.restrict_restrict measurableSet_Iio,
      inter_comm,Ioi_inter_Iio,← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one,integral_pow]
    simp
    field_simp
    <;> ring
  have h : ‖bulkMono a‖^2 = ∫ x : E n, moment a x * g ‖x‖ := by
    rw [(p160_l39 _).2,← (euclid_volume n).integral_comp
      (euclid n).toHomeomorph.measurableEmbedding,← integral_indicator (complete_ball n).1.1.measurableSet]
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : x ∈ UnitBall n
    · simp [hx,bulkMono_eval a hx,moment,g,mem_ball_zero_iff.mp (mem_ball_euclid.mp hx)]
    have t : ¬ ‖euclid n x‖ < 1 := fun p => hx (mem_ball_euclid.mpr (mem_ball_zero_iff.mpr p))
    simp [hx,g,t]
  have e := gaussian_product a
  rw [(euclid_volume n).integral_comp (euclid n).toHomeomorph.measurableEmbedding
    (fun x => moment a x * Real.exp (-(‖x‖^2))),split_radial a (fun r => Real.exp (-(r^2))),
    gaussian_ray] at e
  rw [h,split_radial,ray,show deg a + n = k+1 by unfold k; omega,Nat.factorial_succ]
  push_cast
  rw [← e]
  change _ = _ * ((k.factorial : ℝ) / 2) / _
  field_simp
  <;> ring
abbrev BallMonomialMoment := @p164_l77

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter05
