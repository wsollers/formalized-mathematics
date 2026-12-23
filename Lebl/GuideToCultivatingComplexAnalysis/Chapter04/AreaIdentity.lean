import Lebl.GuideToCultivatingComplexAnalysis.Chapter03.Smoothing
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Lebl.GuideToCultivatingComplexAnalysis.Chapter04.Pompeiu
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.Prod

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter04
open Complex Set Metric MeasureTheory Filter Chapter01 Chapter02 Chapter03
open scoped Real Topology ComplexConjugate

namespace PlaneIntegral
variable {F : ℂ → ℂ} {R : ℝ}

def direction (t : ℝ) := exp (t * I)
def point (z : ℂ) (r t : ℝ) := z + r * direction t
def radial (F : ℂ → ℂ) (z : ℂ) (r t : ℝ) :=
  fderiv ℝ F (point z r t) (direction t)
def angular (F : ℂ → ℂ) (z : ℂ) (r t : ℝ) :=
  fderiv ℝ F (point z r t) (r * (direction t * I))
def density (F : ℂ → ℂ) (z : ℂ) (r t : ℝ) :=
  Dbar F (point z r t) / direction t

lemma normDirection (t : ℝ) : ‖direction t‖ = 1 := norm_exp_ofReal_mul_I t

lemma radius (z : ℂ) {r : ℝ} (hr : 0 ≤ r) (t : ℝ) :
    dist (point z r t) z = r := by
  rw [dist_eq_norm,point,add_sub_cancel_left,norm_mul,normDirection,mul_one,norm_real,
    Real.norm_eq_abs,abs_of_nonneg hr]

lemma radialDerivative (smooth : ContDiff ℝ 1 F) (z : ℂ) (r t : ℝ) :
    HasDerivAt (fun s => F (point z s t)) (radial F z r t) r := by
  have ray : HasDerivAt (fun s => point z s t) (direction t) r := by
    simpa [point] using ((((hasDerivAt_id' r).ofReal_comp).mul_const (direction t)).const_add z)
  exact (smooth.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt r ray

lemma angularDerivative (smooth : ContDiff ℝ 1 F) (z : ℂ) (r t : ℝ) :
    HasDerivAt (fun s => F (point z r s)) (angular F z r t) t := by
  have turn : HasDerivAt (fun s => point z r s) (r * (direction t * I)) t := by
    simpa [point,direction] using
      (((((hasDerivAt_id' t).ofReal_comp).mul_const I).cexp.const_mul (r : ℂ)).const_add z)
  exact (smooth.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t turn

lemma radialContinuous (smooth : ContDiff ℝ 1 F) (z : ℂ) :
    Continuous (Function.uncurry (radial F z)) := by
  have df := smooth.continuous_fderiv one_ne_zero
  unfold Function.uncurry radial point direction
  fun_prop

lemma angularContinuous (smooth : ContDiff ℝ 1 F) (z : ℂ) (r : ℝ) :
    Continuous (angular F z r) := by
  have df := smooth.continuous_fderiv one_ne_zero
  unfold angular point direction
  fun_prop

lemma densityContinuous (smooth : ContDiff ℝ 1 F) (z : ℂ) :
    Continuous (Function.uncurry (density F z)) := by
  have db : Continuous (Dbar F) := continuousOn_univ.mp
    (partialContinuous isOpen_univ smooth.contDiffOn).2
  unfold Function.uncurry density point direction
  exact (db.comp (by fun_prop)).div (by fun_prop) (fun _ => exp_ne_zero _)

-- In polar coordinates the Jacobian cancels the simple pole.
-- The angular derivative integrates to zero over a complete turn.
lemma splitDensity (smooth : ContDiff ℝ 1 F) (z : ℂ) {r : ℝ} (hr : 0 < r) (t : ℝ) :
    density F z r t = (radial F z r t + (I / r) * angular F z r t) / 2 := by
  have e : direction t * conj (direction t) = 1 := by
    rw [mul_conj,normSq_eq_norm_sq,normDirection]; norm_num
  have ne : direction t ≠ 0 := exp_ne_zero _
  have inverse := eq_inv_of_mul_eq_one_right e
  have nr : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr.ne'
  unfold density radial angular
  rw [splitD (smooth.differentiable one_ne_zero _),splitD (smooth.differentiable one_ne_zero _),
    map_mul,map_mul,conj_I,conj_ofReal,inverse]
  field_simp
  ring_nf
  simp [I_sq]
  ring

lemma angularZero (smooth : ContDiff ℝ 1 F) (z : ℂ) (r : ℝ) :
    ∫ t in Ioo (-π) π, angular F z r t = 0 := by
  rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -π ≤ π)]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => angularDerivative smooth z r t)
    ((angularContinuous smooth z r).intervalIntegrable _ _)]
  simp only [point,direction,ofReal_neg,neg_mul,exp_neg_pi_mul_I,exp_pi_mul_I,sub_self]

lemma circleAverage (smooth : ContDiff ℝ 1 F) (z : ℂ) {r : ℝ} (hr : 0 < r) :
    ∫ t in Ioo (-π) π, density F z r t = (∫ t in Ioo (-π) π, radial F z r t) / 2 := by
  have c : Continuous (radial F z r) :=
    (radialContinuous smooth z).comp (continuous_const.prodMk continuous_id)
  simp_rw [splitDensity smooth z hr]
  rw [integral_div,integral_add (c.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
    (((angularContinuous smooth z r).const_mul (I/r)).integrableOn_Icc.mono_set Ioo_subset_Icc_self),
    integral_const_mul,angularZero smooth,mul_zero,add_zero]

lemma outside (smooth : ContDiff ℝ 1 F) {w : ℂ} (away : w ∉ tsupport F) :
    Dbar F w = 0 := by
  have diff := (smooth.differentiable one_ne_zero w).hasFDerivAt
  simp only [Dbar,p032_l18,X,Y,(diff.hasLineDerivAt 1).lineDeriv,
    (diff.hasLineDerivAt I).lineDeriv,fderiv_of_notMem_tsupport ℝ away]
  simp

lemma rectangleIntegral (smooth : ContDiff ℝ 1 F) (z : ℂ) (hr : 0 < R)
    (bound : tsupport F ⊆ ball z R) :
    ∫ p in Ioc (0:ℝ) R ×ˢ Ioo (-π) π, density F z p.1 p.2 = -(π : ℂ) * F z := by
  have rect : IsCompact (Icc (0:ℝ) R ×ˢ Icc (-π) π) := isCompact_Icc.prod isCompact_Icc
  have restrict : Ioc (0:ℝ) R ×ˢ Ioo (-π) π ⊆ Icc (0:ℝ) R ×ˢ Icc (-π) π :=
    Set.prod_mono Ioc_subset_Icc_self Ioo_subset_Icc_self
  have di := ((densityContinuous smooth z).continuousOn.integrableOn_compact
    (μ := (volume : Measure ℝ).prod volume) rect).mono_set restrict
  have ri := ((radialContinuous smooth z).continuousOn.integrableOn_compact
    (μ := (volume : Measure ℝ).prod volume) rect).mono_set restrict
  have ri' : Integrable (Function.uncurry (radial F z))
      ((volume.restrict (Ioc 0 R)).prod (volume.restrict (Ioo (-π) π))) := by
    rw [Measure.prod_restrict]; exact ri
  have alongRay (t : ℝ) : ∫ r in Ioc 0 R, radial F z r t = -F z := by
    have cr : Continuous (fun r => radial F z r t) :=
      (radialContinuous smooth z).comp (continuous_id.prodMk continuous_const)
    have notIn : point z R t ∉ tsupport F := fun h =>
      (radius z hr.le t).not_lt (mem_ball.mp (bound h))
    have zero : F (point z R t) = 0 := by
      by_contra ne; exact notIn (subset_closure (show point z R t ∈ Function.support F from ne))
    rw [← intervalIntegral.integral_of_le hr.le,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => radialDerivative smooth z r t)
        (cr.intervalIntegrable _ _),zero]
    simp [point]
  calc
    _ = ∫ r in Ioc 0 R, ∫ t in Ioo (-π) π, density F z r t := setIntegral_prod _ di
    _ = ∫ r in Ioc 0 R, (∫ t in Ioo (-π) π, radial F z r t) / 2 :=
      setIntegral_congr_fun measurableSet_Ioc fun _ h => circleAverage smooth z h.1
    _ = _ := by
      rw [integral_div,integral_integral_swap ri']
      simp_rw [alongRay]
      rw [← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -π ≤ π),
        intervalIntegral.integral_const,Complex.real_smul]
      push_cast
      ring

/-- The Cauchy kernel reproduces a compactly supported C¹ function from
its antiholomorphic derivative. This uses only the one-dimensional
fundamental theorem on radii and circles and the polar area formula. -/
lemma kernelFormula (smooth : ContDiff ℝ 1 F) (compact : HasCompactSupport F) (z : ℂ) :
    ∫ w, poleAt w z * Dbar F w = (π : ℂ) * F z := by
  obtain ⟨R,hr,bound⟩ := compact.isCompact.isBounded.subset_ball_lt 0 z
  let strip := Iic R ×ˢ (univ : Set ℝ)
  have cut : strip ∩ Complex.polarCoord.target = Ioc 0 R ×ˢ Ioo (-π) π := by
    rw [Complex.polarCoord_target]
    ext p; simp [strip]; tauto
  have zero (p : ℝ × ℝ) (hp : p ∉ strip) : -density F z p.1 p.2 = 0 := by
    have large : R < p.1 := by simpa [strip] using hp
    have away : point z p.1 p.2 ∉ tsupport F := fun h =>
      large.not_ge (by rw [← radius z (hr.trans large).le p.2]; exact (mem_ball.mp (bound h)).le)
    simp [density,outside smooth away]
  rw [← integral_add_left_eq_self (fun w => poleAt w z * Dbar F w) z,
    ← Complex.integral_comp_polarCoord_symm]
  calc
    _ = ∫ p in Complex.polarCoord.target, -density F z p.1 p.2 := by
      rw [Complex.polarCoord_target]
      refine setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) ?_
      intro p hp
      have nonzero : (p.1 : ℂ) ≠ 0 := ofReal_ne_zero.mpr (ne_of_gt hp.1)
      have ne : direction p.2 ≠ 0 := exp_ne_zero _
      simp only [Complex.polarCoord_symm_apply,← exp_ofReal_mul_I,Complex.real_smul]
      change (p.1 : ℂ) * ((z - (z + p.1 * direction p.2))⁻¹ * Dbar F (point z p.1 p.2)) = _
      rw [sub_add_cancel_left,density,inv_neg]
      field_simp
    _ = _ := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume.restrict Complex.polarCoord.target) zero,
        Measure.restrict_restrict (measurableSet_Iic.prod MeasurableSet.univ),cut,integral_neg,
        rectangleIntegral smooth z hr bound]
      ring

end PlaneIntegral

namespace KernelExchange
open scoped Pointwise
open PlaneIntegral
variable {U : Set ℂ} {F : ℂ → ℂ}

def paired (T : Track U) (F : ℂ → ℂ) (t : ℝ) (w : ℂ) :=
  poleAt w (T.curve t) * Dbar F w * deriv T.curve t

-- All the translates of the singularity needed on one track fit in a
-- single compact difference set. The integral of its majorant is uniform.
lemma integrable (smooth : ContDiff ℝ 1 F) (compact : HasCompactSupport F) (T : Track U) :
    Integrable (Function.uncurry (paired T F))
      ((volume.restrict (Ioc T.start T.stop)).prod volume) := by
  let μ := (volume : Measure ℝ).restrict (Ioc T.start T.stop)
  have velocity : Integrable (deriv T.curve) μ :=
    ((T.path.integrable (fun _ v => v) (fun _ _ _ _ hv => hv))).1
  have curve : AEMeasurable T.curve μ :=
    ((p052_l28 T.path).mono Ioc_subset_Icc_self).aemeasurable measurableSet_Ioc
  have db : Continuous (Dbar F) := continuousOn_univ.mp
    (partialContinuous isOpen_univ smooth.contDiffOn).2
  have measurable : AEStronglyMeasurable (Function.uncurry (paired T F))
      (μ.prod volume) := by
    have pole : AEMeasurable (fun p : ℝ × ℂ => poleAt p.2 (T.curve p.1)) (μ.prod volume) :=
      (curve.comp_fst.sub measurable_snd.aemeasurable).inv
    exact ((pole.mul (db.measurable.comp measurable_snd).aemeasurable).mul
      velocity.aemeasurable.comp_fst).aestronglyMeasurable
  have traceBound : IsCompact T.trace :=
    isCompact_Icc.image_of_continuousOn (p052_l28 T.path)
  let K := tsupport F - T.trace
  have bound : IsCompact K := by
    unfold K
    rw [← image2_sub,← image_uncurry_prod]
    exact (compact.isCompact.prod traceBound).image (continuous_fst.sub continuous_snd)
  let kernel := K.indicator (fun w : ℂ => w⁻¹)
  have localPole : LocallyIntegrable (fun w : ℂ => w⁻¹) volume := by
    apply locallyIntegrable_of_norm_le_rpow (α := 1) (C := 1) (by simp) (by norm_num)
    · exact Eventually.of_forall fun w => by simp [Real.rpow_neg (norm_nonneg _)]
    · exact measurable_inv.aestronglyMeasurable
  have ki : Integrable kernel volume :=
    (localPole.integrableOn_isCompact bound).integrable_indicator bound.measurableSet
  obtain ⟨M,hM⟩ := compact.isCompact.exists_bound_of_continuousOn db.continuousOn
  let major := fun (t : ℝ) (w : ℂ) => ‖kernel (w + -T.curve t)‖ * |M| * ‖deriv T.curve t‖
  have mi (t : ℝ) : Integrable (major t) volume := by
    have shift := measurePreserving_add_right (volume : Measure ℂ) (-T.curve t)
    exact ((((shift.integrable_comp ki.aestronglyMeasurable).mpr ki).norm).mul_const _).mul_const _
  have majorizes (t : ℝ) (ht : t ∈ Ioc T.start T.stop) (w : ℂ) :
      ‖paired T F t w‖ ≤ major t w := by
    by_cases hw : w ∈ tsupport F
    · have mem : w - T.curve t ∈ K := by
        exact Set.sub_mem_sub hw (mem_image_of_mem _ (Ioc_subset_Icc_self ht))
      simp only [paired,poleAt,norm_mul,major,kernel,indicator_of_mem mem,← sub_eq_add_neg,
        norm_inv,norm_sub_rev (T.curve t) w]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        ((hM w hw).trans (le_abs_self _)) (inv_nonneg.mpr (norm_nonneg _))) (norm_nonneg _)
    simp only [paired,outside smooth hw,mul_zero,zero_mul,norm_zero,major]
    positivity
  have inner (t : ℝ) (ht : t ∈ Ioc T.start T.stop) :
      Integrable (paired T F t) volume := by
    refine (mi t).mono' ?_ (Eventually.of_forall (majorizes t ht))
    unfold paired poleAt
    apply Measurable.aestronglyMeasurable
    fun_prop
  rw [integrable_prod_iff measurable]
  refine ⟨(ae_restrict_mem measurableSet_Ioc).mono fun t ht => inner t ht,?_⟩
  have outer := velocity.norm.const_mul ((∫ w, ‖kernel w‖) * |M|)
  refine outer.mono' measurable.norm.integral_prod_right' ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have comparison := integral_mono (inner t ht).norm (mi t) (majorizes t ht)
  unfold major at comparison
  rw [integral_mul_const,integral_mul_const,
    integral_add_right_eq_self (fun w => ‖kernel w‖) (-T.curve t)] at comparison
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  exact comparison

lemma exchange (smooth : ContDiff ℝ 1 F) (compact : HasCompactSupport F) (T : Track U) :
    Integrable (fun w => T.run (poleAt w) * Dbar F w) volume ∧
    (∫ w, T.run (poleAt w) * Dbar F w) = (π : ℂ) * T.run F := by
  have pair := integrable smooth compact T
  have slice (w : ℂ) :
      (∫ t in Ioc T.start T.stop, paired T F t w) = T.run (poleAt w) * Dbar F w := by
    rw [Track.run, Line, definition_3_1_3,intervalIntegral.integral_of_le T.path.lt.le,
      ← integral_mul_const]
    apply integral_congr_ae
    exact Eventually.of_forall fun t => by unfold paired; ring
  have result := pair.integral_prod_right
  change Integrable (fun w => ∫ t in Ioc T.start T.stop, paired T F t w) volume at result
  simp_rw [slice] at result
  refine ⟨result,?_⟩
  simp_rw [← slice]
  rw [← integral_integral_swap pair]
  have other (t : ℝ) : ∫ w, paired T F t w = (π : ℂ) * (F (T.curve t) * deriv T.curve t) := by
    unfold paired
    rw [integral_mul_const,kernelFormula smooth compact,mul_assoc]
  simp_rw [other]
  rw [integral_const_mul,Track.run,Line,definition_3_1_3,intervalIntegral.integral_of_le T.path.lt.le]

lemma along (smooth : ContDiff ℝ 1 F) (compact : HasCompactSupport F) (A : List (ℤ × Track U)) :
    Integrable (fun w => Along A (poleAt w) * Dbar F w) volume ∧
    (∫ w, Along A (poleAt w) * Dbar F w) = (π : ℂ) * Along A F := by
  induction A with
  | nil => simp [p058_l113]
  | cons head tail ih =>
    obtain ⟨n,T⟩ := head
    obtain ⟨i,e⟩ := exchange smooth compact T
    have add (f : ℂ → ℂ) : Along ((n,T)::tail) f = n * T.run f + Along tail f := rfl
    simp_rw [add,add_mul,mul_assoc]
    refine ⟨(i.const_mul _).add ih.1,?_⟩
    rw [integral_add (i.const_mul _) ih.1,integral_const_mul,e,ih.2]
    ring

-- Project the plane onto the parameter axis before applying the area
-- formula. The differential kills the imaginary direction everywhere.
lemma nullArc {a b : ℝ} {γ : ℝ → ℂ} (path : RegularPath γ a b) :
    volume (γ '' Icc a b) = 0 := by
  unfold RegularPath definition_3_1_1 at path
  induction path with
  | @arc a b lt v c cv D nz =>
    let E := Complex.re ⁻¹' Icc a b
    let L := fun z : ℂ => (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (v z.re)).comp reCLM
    have null : volume ((γ ∘ Complex.re) '' E) = 0 := by
      apply addHaar_image_eq_zero_of_det_fderivWithin_eq_zero (f' := L) volume
      · intro z hz
        exact (p052_l25 lt c cv D _ hz).hasFDerivWithinAt.comp z
          reCLM.hasFDerivAt.hasFDerivWithinAt (fun _ h => h)
      intro z _
      apply LinearMap.det_eq_zero_iff_ker_ne_bot.mpr
      intro zero
      have killed : I ∈ LinearMap.ker (L z).toLinearMap := by simp [L]
      rw [zero,Submodule.mem_bot] at killed
      exact I_ne_zero killed
    apply measure_mono_null _ null
    rintro _ ⟨t,ht,rfl⟩
    exact ⟨t,by simpa [E],by simp⟩
  | join p q left right =>
    rw [← Icc_union_Icc_eq_Icc p.lt.le q.lt.le,image_union]
    exact measure_union_null left right

lemma nullTrace (A : List (ℤ × Track U)) : volume (trace A) = 0 := by
  induction A with
  | nil => simp [trace]
  | cons head tail ih =>
    rw [show trace (head::tail) = head.2.trace ∪ trace tail by ext; simp [trace]]
    exact measure_union_null (nullArc head.2.path) ih

lemma compactGreen {A : List (ℤ × Track U)} (cycle : UnitCycle A)
    (smooth : ContDiff ℝ 1 F) (compact : HasCompactSupport F) :
    Along A F = 2 * I * ∫ w in Filled A, Dbar F w := by
  have replace : (fun w => Along A (poleAt w) * Dbar F w) =ᵐ[volume]
      fun w => τ * (Filled A).indicator (Dbar F) w := by
    filter_upwards [show ∀ᵐ w ∂volume, w ∉ trace A from ae_iff.mpr (by simpa using nullTrace A)]
      with w outside
    have factor : Along A (poleAt w) = τ * Winding A w := by
      rw [Winding,definition_4_1_1,mul_inv_cancel_left₀ tau_ne]
    rw [factor]
    rcases cycle.2 w outside with zero|one
    · have empty : w ∉ Filled A := fun h => zero_ne_one (zero.symm.trans h.2)
      rw [indicator_of_notMem empty,zero,mul_zero,zero_mul]
    have inside : w ∈ Filled A := ⟨outside,one⟩
    rw [indicator_of_mem inside,one,mul_one]
  have equality := (along smooth compact A).2.symm.trans (integral_congr_ae replace)
  rw [integral_const_mul,integral_indicator (filledOpen cycle.1).measurableSet] at equality
  apply mul_left_cancel₀ (ofReal_ne_zero.mpr Real.pi_pos.ne')
  rw [equality]
  unfold τ
  ring

-- Take two nested neighborhoods and use smooth functions positive on
-- the outer one and off the closure of the inner one, respectively.
lemma localize {K V : Set ℂ} (compact : IsCompact K) (opened : IsOpen V)
    (inside : K ⊆ V) (smooth : ContDiffOn ℝ 1 F V) :
    ∃ G : ℂ → ℂ, ContDiff ℝ 1 G ∧ HasCompactSupport G ∧
      ∀ z ∈ K, G =ᶠ[𝓝 z] F := by
  obtain ⟨outer,openOuter,ko,bound,co⟩ :=
    exists_open_between_and_isCompact_closure compact opened inside
  obtain ⟨inner,openInner,ki,nested,_⟩ :=
    exists_open_between_and_isCompact_closure compact openOuter ko
  obtain ⟨u,su,du,ru⟩ := openOuter.exists_contDiff_support_eq (n := 1)
  obtain ⟨v,sv,dv,rv⟩ := isClosed_closure.isOpen_compl.exists_contDiff_support_eq
    (s := (closure inner)ᶜ) (n := 1)
  have nonzero (z : ℂ) : u z + v z ≠ 0 := by
    have hu := (ru (mem_range_self z)).1
    have hv := (rv (mem_range_self z)).1
    by_cases member : z ∈ outer
    · have nz : u z ≠ 0 := show z ∈ Function.support u by rwa [su]
      exact (add_pos_of_pos_of_nonneg (hu.lt_of_ne nz.symm) hv).ne'
    have nz : v z ≠ 0 := show z ∈ Function.support v by
      rw [sv]; exact fun hz => member (nested hz)
    exact (add_pos_of_nonneg_of_pos hu (hv.lt_of_ne nz.symm)).ne'
  let cutoff := fun z => u z / (u z + v z)
  have regular : ContDiff ℝ 1 cutoff := du.div (du.add dv) nonzero
  let G := fun z => cutoff z • F z
  have vanishes (z) (hz : z ∉ outer) : G z = 0 := by
    have zero : u z = 0 := by
      by_contra h; exact hz (su ▸ (show z ∈ Function.support u from h))
    simp [G,cutoff,zero]
  refine ⟨G,contDiff_iff_contDiffAt.mpr ?_,HasCompactSupport.of_support_subset_isCompact co
    (fun z hz => subset_closure (by by_contra h; exact hz (vanishes z h))),?_⟩
  · intro z
    by_cases hz : z ∈ closure outer
    · exact regular.contDiffAt.smul (smooth.contDiffAt (opened.mem_nhds (bound hz)))
    apply (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq
    exact (isClosed_closure.isOpen_compl.eventually_mem hz).mono
      fun w hw => vanishes w (fun h => hw (subset_closure h))
  intro z hz
  filter_upwards [openInner.mem_nhds (ki hz)] with w hw
  have zero : v w = 0 := by
    by_contra h
    have mem : w ∈ Function.support v := h
    rw [sv] at mem
    exact mem (subset_closure hw)
  have positive : u w ≠ 0 := show w ∈ Function.support u by
    rw [su]; exact nested (subset_closure hw)
  simp [G,cutoff,zero,positive]

end KernelExchange

variable {U V : Set ℂ} {A : List (ℤ × Track U)} {F G : ℂ → ℂ}

/-- The scalar form suggested by Exercise 4.6.2, for arbitrary cycles
whose off-trace index takes only the values zero and one. -/
theorem scalarGreen (cycle : UnitCycle A) : ShortGreen A := by
  intro V F opened inside smooth
  obtain ⟨H,regular,compact,agrees⟩ :=
    KernelExchange.localize ((filledCompact cycle.1).union (traceCompact A)) opened
      (union_subset ((filledClosure cycle.1).trans inside) (subset_union_right.trans inside)) smooth
  have line : Along A H = Along A F :=
    alongCongr fun z hz => (agrees z (.inr hz)).eq_of_nhds
  have area : EqOn (Dbar H) (Dbar F) (Filled A) := by
    intro w hw
    have same := agrees w (.inl (subset_closure hw))
    unfold Dbar p032_l18 X Y
    rw [same.lineDeriv_eq,same.lineDeriv_eq]
  rw [← line,KernelExchange.compactGreen cycle regular compact,
    setIntegral_congr_fun (filledOpen cycle.1).measurableSet area]

/-- Both coordinate forms of Green's theorem, including multiply connected
fillings and nonsimple chains. -/
theorem theorem_4_6_1 (cycle : UnitCycle A) (opened : IsOpen V)
    (inside : Filled A ∪ trace A ⊆ V) (first : ContDiffOn ℝ 1 F V) (second : ContDiffOn ℝ 1 G V) :
    RealGreen A F G ∧ MixedGreen A F G := by
  have left : ContDiffOn ℝ 1 (complexF F G) V :=
    (first.sub (contDiffOn_const.mul second)).div_const _
  have right : ContDiffOn ℝ 1 (complexG F G) V :=
    (first.add (contDiffOn_const.mul second)).div_const _
  have regular {f : ℂ → ℂ} (h : ContDiffOn ℝ 1 f V) (z) (hz : z ∈ Filled A) :
      DifferentiableAt ℝ f z :=
    (h.differentiableOn one_ne_zero z (inside (.inl hz))).differentiableAt
      (opened.mem_nhds (inside (.inl hz)))
  have mixed := exercise_4_6_2 cycle.1 (scalarGreen cycle) opened inside left right
  have real := (exercise_4_6_1 cycle.1 (regular left) (regular right)).mpr mixed
  have coordinates := (p114_l41 (fun _ => 0) 0 1 F G).2
  rw [coordinates.1,coordinates.2.1] at real
  exact ⟨real,exercise_4_6_2 cycle.1 (scalarGreen cycle) opened inside first second⟩

abbrev GreenForUnitCycles := @theorem_4_6_1

end Lebl.GuideToCultivatingComplexAnalysis.Chapter04
