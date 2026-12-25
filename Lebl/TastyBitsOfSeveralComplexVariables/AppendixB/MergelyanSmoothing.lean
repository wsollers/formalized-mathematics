import Lebl.TastyBitsOfSeveralComplexVariables.AppendixB.MeshIntegrals
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter04.Plane
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-!
# Smoothing the data for Mergelyan's theorem

Lebl gives the statement on p. 213 without a proof. For this supplied
step we first extend the data continuously, then cut off far from K.
We keep one normalized bump function on the unit disc and rescale the
data instead. This keeps the derivative constant independent of the
radius. We use the conjugate derivative from p. 7.
-/

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.AppendixB
open Chapter00 Set Filter Metric Function MeasureTheory Complex ContinuousLinearMap
open scoped Topology ContDiff Convolution
namespace Mergelyan
variable {K : Set ℂ} {f : ℂ → ℂ} {z : ℂ} {r ε : ℝ}

def bump : ContDiffBump (0:ℂ) := ⟨1/2,1,by norm_num,by norm_num⟩
def weight := bump.normed volume
def average (f : ℂ → ℂ) : ℂ → ℂ := weight ⋆[lsmul ℝ ℝ, volume] f

def derivativeAction := precompL ℂ (lsmul ℝ ℝ (E := ℂ))

def derivativeConstant := ‖derivativeAction‖ * ∫ t, ‖fderiv ℝ weight t‖

lemma derivativeConstant_nonneg : 0 ≤ derivativeConstant :=
  mul_nonneg (norm_nonneg derivativeAction)
    (integral_nonneg fun t => norm_nonneg (fderiv ℝ weight t))

lemma smoothWeight : ContDiff ℝ 1 weight := bump.contDiff_normed

lemma supportedWeight : HasCompactSupport weight := bump.hasCompactSupport_normed

lemma weightSupport : support weight = ball (0:ℂ) 1 := bump.support_normed_eq

lemma smoothAverage (cont : Continuous f) : ContDiff ℝ ∞ (average f) :=
  supportedWeight.contDiff_convolution_left _ bump.contDiff_normed cont.locallyIntegrable

lemma derivativeAverage (cont : Continuous f) (z : ℂ) :
    fderiv ℝ (average f) z = (fderiv ℝ weight ⋆[derivativeAction, volume] f) z :=
  (supportedWeight.hasFDerivAt_convolution_left (lsmul ℝ ℝ) smoothWeight
    (cont.locallyIntegrable (μ := volume)) z).fderiv

/-- The integral with constant data vanishes because averaging fixes constants. -/
lemma derivativeZero (c : ℂ) :
    (∫ t, derivativeAction (fderiv ℝ weight t) c) = 0 := by
  have fixed : average (fun _ => c) = fun _ => c :=
    funext fun x => bump.normed_convolution_eq_right (fun _ _ => rfl)
  have identity := derivativeAverage (f := fun _ => c) continuous_const 0
  simp only [fixed,fderiv_fun_const] at identity
  exact identity.symm

lemma derivativeBound (cont : Continuous f) (pos : 0 < ε)
    (oscillation : ∀ x ∈ ball z 2, dist (f x) (f z) ≤ ε) :
    ‖fderiv ℝ (average f) z‖ ≤ derivativeConstant * ε := by
  have supportBound : support (fderiv ℝ weight) ⊆ ball (0:ℂ) 2 := by
    apply (support_fderiv_subset ℝ).trans
    rw [tsupport,weightSupport]
    exact closure_ball_subset_closedBall.trans (closedBall_subset_ball (by norm_num))
  have integrable : Integrable (fderiv ℝ weight) volume :=
    (smoothWeight.continuous_fderiv one_ne_zero).integrable_of_hasCompactSupport
      (supportedWeight.fderiv ℝ)
  -- Compare the data with the constant f(z) before estimating the integral.
  have bound := dist_convolution_le' derivativeAction pos.le integrable supportBound
    cont.aestronglyMeasurable oscillation
  rwa [derivativeZero,dist_zero_right,← derivativeAverage cont] at bound

/-- Differentiate with respect to the complex center where the data
are holomorphic on the doubled disc. -/
lemma holomorphicAverage (cont : Continuous f)
    (holomorphic : DifferentiableOn ℂ f (ball z 2)) : DifferentiableAt ℂ (average f) z := by
  let B := ball (0:ℂ) 1
  let F (x t : ℂ) := weight t • f (x-t)
  let D (x t : ℂ) := weight t • deriv f (x-t)
  -- A center moving less than 1/2 and a unit translation sample
  -- only a fixed compact subdisc where the derivative is bounded.
  have center (x) (hx : x ∈ ball z (1/2)) (t) (ht : t ∈ B) :
      x-t ∈ closedBall z (3/2) := by
    have ht' := mem_ball_zero_iff.mp ht
    rw [mem_closedBall]
    have distX : dist (x-t) x = ‖t‖ := by simp
    linarith [dist_triangle (x-t) x z,mem_ball.mp hx]
  have within : closedBall z (3/2) ⊆ ball z 2 := closedBall_subset_ball (by norm_num)
  have derivCont := (holomorphic.deriv isOpen_ball).continuousOn.mono within
  obtain ⟨M,bound⟩ := (isCompact_closedBall z (3/2)).exists_bound_of_continuousOn derivCont
  have derivMeas : ContinuousOn (D z) B := smoothWeight.continuous.continuousOn.smul
    (derivCont.comp (continuous_const.sub continuous_id).continuousOn
      (center z (mem_ball_self (by norm_num))))
  have integrable (x) : Integrable (F x) volume :=
    Continuous.integrable_of_hasCompactSupport
      (smoothWeight.continuous.smul (cont.comp (continuous_const.sub continuous_id)))
      (supportedWeight.smul_right (f' := fun t => f (x-t)))
  have majorant : Integrable (fun t => ‖weight t‖ * M) (volume.restrict B) :=
    ((smoothWeight.continuous.integrable_of_hasCompactSupport supportedWeight).norm.mul_const M).integrableOn
  have estimate : ∀ᵐ t ∂volume.restrict B, ∀ x ∈ ball z (1/2), ‖D x t‖ ≤ ‖weight t‖ * M := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with t ht
    intro x hx
    unfold D
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (bound _ (center x hx t ht)) (norm_nonneg _)
  have derivative : ∀ᵐ t ∂volume.restrict B, ∀ x ∈ ball z (1/2),
      HasDerivAt (fun x => F x t) (D x t) x := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with t ht
    intro x hx
    have diff := holomorphic.differentiableAt (isOpen_ball.mem_nhds (within (center x hx t ht)))
    have translated : HasDerivAt (fun y => f (y-t)) (deriv f (x-t)) x := by
      simpa only [mul_one, Function.comp_def] using
        (diff.hasDerivAt.comp x ((hasDerivAt_id' x).sub_const t))
    simpa only [F,D,Complex.real_smul] using translated.const_mul (weight t : ℂ)
  have equality : average f = fun x => ∫ t in B, F x t := by
    funext x
    change (∫ t, F x t) = _
    apply (setIntegral_eq_integral_of_forall_compl_eq_zero _).symm
    intro t ht
    have zero : weight t = 0 := notMem_support.mp (by rw [weightSupport]; exact ht)
    simp [F,zero]
  rw [equality]
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := D)
    (ball_mem_nhds z (by norm_num))
    (Eventually.of_forall fun x => (integrable x).integrableOn.aestronglyMeasurable)
    (integrable z).integrableOn (derivMeas.aestronglyMeasurable measurableSet_ball)
    estimate majorant derivative).2.differentiableAt

lemma compactExtension (compact : IsCompact K) (cont : ContinuousOn f K) :
    ∃ H : ℂ → ℂ, Continuous H ∧ HasCompactSupport H ∧ EqOn H f K := by
  obtain ⟨A,continuousA,equal⟩ := InnerMesh.continuousExtension compact.isClosed cont
  obtain ⟨R,positive,inside⟩ := compact.isBounded.exists_pos_norm_lt
  let cutoff : ContDiffBump (0:ℂ) := ⟨R,R+1,positive,by linarith⟩
  refine ⟨(cutoff : ℂ → ℝ) • A,cutoff.continuous.smul continuousA,cutoff.hasCompactSupport.smul_right,?_⟩
  intro z hz
  have cutoffRegion : z ∈ closedBall (0:ℂ) cutoff.rIn := mem_closedBall_zero_iff.mpr (inside z hz).le
  change cutoff z • A z = f z
  rw [cutoff.one_of_mem_closedBall cutoffRegion,one_smul,equal hz]

lemma barBound (f : ℂ → ℂ) (z : ℂ) : ‖Dbar f z‖ ≤ ‖fderiv ℝ f z‖ := by
  unfold Dbar p007_l61
  rw [norm_div,Complex.norm_ofNat,div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_I,one_mul]
  have realDir := (fderiv ℝ f z).le_opNorm 1
  have imagDir := (fderiv ℝ f z).le_opNorm I
  rw [norm_one,mul_one] at realDir
  rw [norm_I,mul_one] at imagDir
  linarith

/-- Return to the original coordinates after averaging at unit scale. -/
def smoothAtScale (f : ℂ → ℂ) (r : ℝ) :=
  average (fun t => f (r • t)) ∘ fun z : ℂ => r⁻¹ • z

lemma smoothAtScale_regular (cont : Continuous f) (supported : HasCompactSupport f)
    (positive : 0 < r) :
    ContDiff ℝ ∞ (smoothAtScale f r) ∧ HasCompactSupport (smoothAtScale f r) := by
  let data (t : ℂ) := f (r • t)
  have restricted : HasCompactSupport data :=
    supported.comp_homeomorph (Homeomorph.smulOfNeZero r positive.ne')
  have continuousData : Continuous data :=
    cont.comp (show Continuous (fun t : ℂ => r • t) by fun_prop)
  have supports : HasCompactSupport (average data) :=
    supportedWeight.convolution _ restricted
  exact ⟨(smoothAverage continuousData).comp (contDiff_id.const_smul _),
    supports.comp_homeomorph (Homeomorph.smulOfNeZero r⁻¹ (inv_ne_zero positive.ne'))⟩

lemma closeScaled (positive : 0 < r) {x : ℂ} (near : x ∈ ball (r⁻¹ • z) 2) :
    r • x ∈ ball z (2*r) := by
  rw [mem_ball,dist_eq_norm] at near ⊢
  rw [show r • x - z = r • (x-r⁻¹ • z) by rw [smul_sub,smul_inv_smul₀ positive.ne'],
    norm_smul,Real.norm_eq_abs,abs_of_pos positive,mul_comm]
  exact mul_lt_mul_of_pos_right near positive

lemma smoothAtScale_bound (cont : Continuous f) (positive : 0 < r) (tolerance : 0 < ε)
    (oscillation : ∀ x ∈ ball z (2*r), dist (f x) (f z) ≤ ε) :
    dist (smoothAtScale f r z) (f z) ≤ ε ∧
    ‖Dbar (smoothAtScale f r) z‖ * r ≤ derivativeConstant * ε := by
  let data (t : ℂ) := f (r • t)
  have continuousData : Continuous data :=
    cont.comp (show Continuous (fun t : ℂ => r • t) by fun_prop)
  have equal : data (r⁻¹ • z) = f z := by
    unfold data
    rw [smul_inv_smul₀ positive.ne']
  have variation (x) (near : x ∈ ball (r⁻¹ • z) 2) : dist (data x) (data (r⁻¹ • z)) ≤ ε := by
    rw [equal]
    exact oscillation _ (closeScaled positive near)
  constructor
  · rw [← equal]
    exact bump.dist_normed_convolution_le continuousData.aestronglyMeasurable
      (fun x near => variation x (ball_subset_ball (by norm_num : (1:ℝ) ≤ 2) near))
  apply (mul_le_mul_of_nonneg_right (barBound _ _) positive.le).trans
  have derivative := (smoothAverage continuousData).differentiable (by simp) (r⁻¹ • z)
  change ‖fderiv ℝ (average data ∘ fun x : ℂ => r⁻¹ • x) z‖ * r ≤ _
  rw [fderiv_comp z derivative
    (show DifferentiableAt ℝ (fun x : ℂ => r⁻¹ • x) z by fun_prop)]
  refine (mul_le_mul_of_nonneg_right (opNorm_comp_le _ _) positive.le).trans ?_
  change _ * ‖fderiv ℝ (fun x : ℂ => r⁻¹ • id x) z‖ * r ≤ _
  rw [fderiv_fun_const_smul differentiableAt_id, fderiv_id, norm_smul,
    norm_id, mul_one, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr positive),
    mul_assoc, inv_mul_cancel₀ positive.ne',mul_one]
  exact derivativeBound continuousData tolerance variation

lemma smoothAtScale_zero (cont : Continuous f)
    (holomorphic : DifferentiableOn ℂ f (interior K)) (positive : 0 < r)
    (inside : ball z (2*r) ⊆ K) :
    Dbar (smoothAtScale f r) z = 0 := by
  let data (t : ℂ) := f (r • t)
  have continuousData : Continuous data :=
    cont.comp (show Continuous (fun t : ℂ => r • t) by fun_prop)
  have diff : DifferentiableOn ℂ data (ball (r⁻¹ • z) 2) :=
    holomorphic.comp (differentiableOn_id.const_smul r)
      (fun x hx => interior_maximal inside isOpen_ball (closeScaled positive hx))
  exact Chapter04.bar_zero ((holomorphicAverage continuousData diff).comp z
    (show DifferentiableAt ℂ (fun x : ℂ => r⁻¹ • x) z by fun_prop))

end Mergelyan

open Mergelyan

/-- Supplied smoothing lemma for Theorem B.31, p. 213. For every
sufficiently small r the antiholomorphic derivative of the approximation
is bounded by ε/r. It vanishes where the open r-disc lies in K. -/
theorem theorem_B_31_smoothing {K : Set ℂ} {f : ℂ → ℂ} {ε : ℝ}
    (compact : IsCompact K) (cont : ContinuousOn f K)
    (holomorphic : DifferentiableOn ℂ f (interior K)) (positive : 0 < ε) :
    ∃ δ > 0, ∀ r : ℝ, 0 < r → r ≤ δ → ∃ g : ℂ → ℂ,
      ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ (∀ z ∈ K, dist (g z) (f z) ≤ ε) ∧
      (∀ z, ‖Dbar g z‖ * r ≤ ε) ∧
      (∀ z, Dbar g z ≠ 0 → ∃ a ∉ K, ‖z-a‖ < r) := by
  obtain ⟨H,continuousH,supported,equal⟩ := Mergelyan.compactExtension compact cont
  have interiorHol : DifferentiableOn ℂ H (interior K) :=
    holomorphic.congr (equal.mono interior_subset)
  -- Reserve part of the tolerance for the derivative estimate. We use
  -- an averaging radius of r/2 so differentiation has room in the r-disc.
  let η := ε / (1 + 2*derivativeConstant)
  have nonneg := derivativeConstant_nonneg
  have small : 0 < η := by unfold η; positivity
  have budget : η * (1 + 2*derivativeConstant) = ε := div_mul_cancel₀ _ (by positivity)
  obtain ⟨δ,deltaPos,variation⟩ := Metric.uniformContinuous_iff.mp
    (supported.uniformContinuous_of_continuous continuousH) η small
  refine ⟨δ,deltaPos,?_⟩
  intro r radius le
  have half := half_pos radius
  obtain ⟨regular,compactSupport⟩ := smoothAtScale_regular continuousH supported half
  have estimate (z : ℂ) := smoothAtScale_bound (z := z) continuousH half small
    (fun x hx => (variation (show dist x z < δ from lt_of_lt_of_le
      (by linarith [mem_ball.mp hx] : dist x z < r) le)).le)
  refine ⟨_,regular,compactSupport,?_,?_,?_⟩
  · intro z hz
    rw [← equal hz]
    exact (estimate z).1.trans (by nlinarith)
  · intro z
    linarith [(estimate z).2]
  intro z nonzero
  by_contra! far
  apply nonzero
  apply smoothAtScale_zero continuousH interiorHol half
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  intro a ha
  by_contra out
  exact (far a out).not_gt (by rw [norm_sub_rev,← dist_eq_norm]; exact mem_ball.mp ha)

abbrev MergelyanSmoothing := @theorem_B_31_smoothing

end Lebl.TastyBitsOfSeveralComplexVariables.AppendixB
