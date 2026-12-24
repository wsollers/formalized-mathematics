import Mathlib.LinearAlgebra.Multilinear.Basis
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter03.Cylinder

/-!
# Baouendi–Trèves approximation

Lebl, §3.3, Theorem 3.3.1 (p. 117), proof on pp. 120–125.
The two Gaussian estimates must hold on the same compact set for every
smooth CR trace. The chart and the radii are therefore fixed before the
trace is chosen. We first compute the error in the normalized coordinates.
-/

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter03
open Complex Metric Filter Set MeasureTheory Chapter01 Chapter02
open scoped Topology Real ContDiff
variable {n : ℕ} {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

-- The alternating sum in the exterior derivative is the Laplace
-- expansion along the new first row. Keep the row to be replaced
-- arbitrary so we can apply the tangential determinant identity.
private lemma coefficientVolumeDerivative {H : Space n → ℂ} {z : Space n}
    (h : DifferentiableAt ℝ H z) (v : Fin (n+1) → Space n) (row : Fin (n+1) → ℂ) :
    let A : Matrix (Fin (n+1)) (Fin (n+1)) ℂ := Matrix.of (Fin.cons row (fun i j => v j i))
    extDeriv (fun w => H w • complexVolume n) z v =
      (A.updateRow 0 (fun j => fderiv ℝ H z (v j))).det := by
  intro A
  rw [extDeriv_apply (h.smul (differentiableAt_const _)), Matrix.det_succ_row_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul,
    fderiv_mul_const h, smul_apply,
    complexVolume_apply, zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
    Matrix.updateRow_self, mul_assoc]
  rw [mul_comm _ (fderiv ℝ H z (v j))]
  congr 2

-- A local defining function vanishes on the parametrized surface.
-- Differentiating this identity puts every image vector in its kernel.
private lemma cylinderTangents {M : Set (Space n)} {Z : CylinderPoint n → Space n}
    {u : CylinderPoint n} {r : Space n → ℝ} (d : DefiningFunction ∞ M (Z u) r)
    (dz : DifferentiableAt ℝ Z u) (maps : ∀ᶠ t in 𝓝 u, Z t ∈ M) (v : CylinderPoint n) :
    fderiv ℝ Z u v ∈ TangentKernel r (Z u) := by
  obtain ⟨dr,_,_,definer⟩ := local_data d
  have e : r ∘ Z =ᶠ[𝓝 u] Function.const _ 0 :=
    ((dz.continuousAt.eventually definer).and maps).mono fun _ h => h.1.mp h.2
  have de := e.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp _ (dr.differentiableAt (by simp)) dz, fderiv_const] at de
  exact DFunLike.congr_fun de v

private def realPart (n : ℕ) : Space n →L[ℝ] Column n :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i => reCLM.comp (ContinuousLinearMap.proj i))

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
private lemma realPart_chart (φ : Column n × X → Column n) (u : Column n × X) :
    realPart n (cylinderChart φ u) = u.1 := by
  ext i
  change (cylinderChart φ u i).re = _
  simp [cylinderChart]

private def heatFactor (j : ℕ) (w z : Space n) : ℂ :=
  ((Real.sqrt j : ℂ)^n / (π:ℂ)^((n:ℂ)/2)) * exp (-(j:ℂ) * p118_l25 (w - z))

private lemma heatFactor_holomorphic (j : ℕ) (w z : Space n) :
    DifferentiableAt ℂ (heatFactor j w) z := by
  unfold heatFactor p118_l25
  fun_prop

-- Precomposition of the volume form is polynomial in the derivative
-- of the chart. Forget alternation, use multilinearity in the n slots,
-- and recover the form by a linear left inverse. The inverse is continuous
-- because evaluation on tuples of basis vectors embeds the space of
-- multilinear maps into a finite-dimensional space.
private lemma smoothVolumePullback {Z : CylinderPoint n → Space n} {u : CylinderPoint n}
    (smooth : ContDiffAt ℝ ∞ Z u) :
    ContDiffAt ℝ 1 (fun t => (complexVolume n).compContinuousLinearMap (fderiv ℝ Z t)) u := by
  let A : (CylinderPoint n [⋀^Fin n]→L[ℝ] ℂ) →L[ℝ] (CylinderPoint n [×n]→L[ℝ] ℂ) :=
    ContinuousAlternatingMap.toContinuousMultilinearMapCLM ℝ
  have injective : Function.Injective A.toLinearMap := by
    intro a b e
    ext x
    exact DFunLike.congr_fun e x
  obtain ⟨L,recover⟩ := LinearMap.exists_leftInverse_of_injective _ (LinearMap.ker_eq_bot.mpr injective)
  let C := ContinuousMultilinearMap.compContinuousLinearMapLRight
    (E := fun _ : Fin n => CylinderPoint n) (complexVolume n).toContinuousMultilinearMap
  have smoothComposition : ContDiffAt ℝ 1 (fun t => C (fun _ => fderiv ℝ Z t)) u :=
    C.contDiff.contDiffAt.comp u (contDiffAt_pi.mpr fun _ =>
      smooth.fderiv_right (WithTop.coe_le_coe.mpr le_top))
  let b := Module.finBasis ℝ (CylinderPoint n)
  let basisValues : (CylinderPoint n [×n]→L[ℝ] ℂ) →ₗ[ℝ]
      ((Fin n → Fin (Module.finrank ℝ (CylinderPoint n))) → ℂ) :=
    { toFun := fun f a => f (b ∘ a)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  haveI : FiniteDimensional ℝ (CylinderPoint n [×n]→L[ℝ] ℂ) := by
    apply FiniteDimensional.of_injective basisValues
    intro f g eq
    have agreeAsMultilinearMaps : f.toMultilinearMap = g.toMultilinearMap :=
      Module.Basis.ext_multilinear (fun _ => b) (fun a => congrFun eq a)
    exact ContinuousMultilinearMap.ext (fun a => DFunLike.congr_fun agreeAsMultilinearMaps a)
  convert L.toContinuousLinearMap.contDiff.contDiffAt.comp u smoothComposition using 1
  funext t
  exact (DFunLike.congr_fun recover ((complexVolume n).compContinuousLinearMap (fderiv ℝ Z t))).symm

private def horizontalCutoff (g : Column n → ℝ) : Space n → ℂ :=
  ofRealCLM ∘ g ∘ realPart n

private lemma cutoffRegular {g : Column n → ℝ} (dg : ContDiff ℝ 1 g) :
    ContDiff ℝ 1 (horizontalCutoff g) :=
  ofRealCLM.contDiff.comp (dg.comp (realPart n).contDiff)

-- The ambient cutoff reads only real parts. Its pullback is simply
-- g of the horizontal parameter, independent of time.
private lemma cutoffRow {g : Column n → ℝ} (dg : ContDiff ℝ 1 g)
    {φ : Column n × X → Column n} {u : CylinderPoint n} {y : X}
    (dz : DifferentiableAt ℝ (cylinderChart φ) (along y u)) (v : CylinderPoint n) :
    fderiv ℝ (horizontalCutoff g) (cylinderChart φ (along y u))
      (fderiv ℝ (cylinderChart φ ∘ segmentMap n y) u v) = (fderiv ℝ g u.1 v.1 : ℂ) := by
  let Z := cylinderChart φ ∘ segmentMap n y
  have pullback : horizontalCutoff g ∘ Z = ofRealCLM ∘ g ∘ ContinuousLinearMap.fst ℝ (Column n) ℝ := by
    funext t
    change (g (realPart n (cylinderChart φ (along y t))) : ℂ) = (g t.1 : ℂ)
    rw [realPart_chart]
    rfl
  have sameDerivative := congrArg (fun F => fderiv ℝ F u) pullback
  have dz' : DifferentiableAt ℝ Z u := dz.comp u (segmentMap n y).differentiableAt
  rw [fderiv_comp _ ((cutoffRegular dg).differentiable one_ne_zero _)
    dz',
    (ofRealCLM.hasFDerivAt.comp u (((dg.differentiable one_ne_zero _).hasFDerivAt).comp u
      (ContinuousLinearMap.fst ℝ (Column n) ℝ).hasFDerivAt)).fderiv] at sameDerivative
  exact DFunLike.congr_fun sameDerivative v

-- The first vector is the time direction. The remaining vectors
-- keep the transverse parameter fixed and vary one real coordinate.
private lemma derivativeMatrix {g : Column n → ℝ} (dg : ContDiff ℝ 1 g)
    {φ : Column n × X → Column n} {u : CylinderPoint n} {y : X}
    (dz : DifferentiableAt ℝ (cylinderChart φ) (along y u)) (row : Fin (n+1) → ℂ) :
    let Z := cylinderChart φ ∘ segmentMap n y
    let v := fderiv ℝ Z u ∘ cylinderFrame n
    let A : Matrix (Fin (n+1)) (Fin (n+1)) ℂ := Matrix.of (Fin.cons row (fun i j => v j i))
    A.updateRow 0 (fun j => fderiv ℝ (horizontalCutoff g) (Z u) (v j)) =
      cylinderJacobian y (fderiv ℝ g u.1) (fderiv ℝ (cylinderChart φ) (along y u)) := by
  intro Z v A
  have de : fderiv ℝ Z u =
      (fderiv ℝ (cylinderChart φ) (along y u)).comp (segmentMap n y) :=
    (dz.hasFDerivAt.comp u (segmentMap n y).hasFDerivAt).fderiv
  ext i k : 1
  cases i using Fin.cases with
  | zero =>
    rw [Matrix.updateRow_self, show fderiv ℝ (horizontalCutoff g) (Z u) (v k) =
      (fderiv ℝ g u.1 (cylinderFrame n k).1 : ℂ) from cutoffRow dg dz _]
    cases k using Fin.cases <;> simp [cylinderFrame, horizontalFrame, cylinderJacobian]
  | succ i =>
    cases k using Fin.cases <;>
      simp [A, v, de, cylinderFrame, horizontalFrame, cylinderJacobian, segmentMap]

-- Work near a single cylinder point with a smooth ambient representative
-- F of the trace. The pullback agrees there with the original form. The
-- CR equations cancel the dF terms and holomorphicity cancels the terms
-- from differentiating the Gaussian. Only the cutoff row remains.
private lemma weightedPullback {M : Set (Space n)} {f : Space n → ℂ} (cr : SmoothCR M f)
    {φ : Column n × X → Column n} {u : CylinderPoint n} {y : X}
    (smooth : ContDiffAt ℝ ∞ (cylinderChart φ) (along y u))
    (maps : ∀ᶠ t in 𝓝 u, cylinderChart φ (along y t) ∈ M)
    {g : Column n → ℝ} (dg : ContDiff ℝ 1 g) (j : ℕ) (w : Space n) :
    let form := weightedCylinder φ (f ∘ cylinderChart φ) g y j w
    ContDiffAt ℝ 1 form u ∧
      extDeriv form u (cylinderFrame n) =
        (j:ℝ)^((n:ℝ)/2) • (exp (-(j:ℂ) * p118_l25 (w - cylinderChart φ (along y u))) *
          cylinderDensity φ (f ∘ cylinderChart φ) g y u) := by
  intro form
  let Z := cylinderChart φ ∘ segmentMap n y
  have regularChart : ContDiffAt ℝ ∞ Z u :=
    smooth.comp u (segmentMap n y).contDiff.contDiffAt
  have chartDerivative := regularChart.differentiableAt (by simp)
  have onSurface : Z u ∈ M := maps.self_of_nhds
  obtain ⟨r,defining⟩ := cr.1 _ onSurface
  obtain ⟨F,trace,_⟩ := cr.2 _ onSurface
  obtain ⟨V,hV,_,dF⟩ := trace.1
  let H := horizontalCutoff g * (F * heatFactor j w)
  have smoothFactor : ContDiff ℝ 1 (heatFactor j w) := by
    unfold heatFactor p118_l25
    fun_prop
  have smoothWeight : ContDiffAt ℝ 1 H (Z u) := (cutoffRegular dg).contDiffAt.mul
    (((dF.contDiffAt hV).of_le (by simp)).mul smoothFactor.contDiffAt)
  let Ω := fun z => H z • complexVolume n
  have pullback : form =ᶠ[𝓝 u] fun t => (Ω (Z t)).compContinuousLinearMap (fderiv ℝ Z t) := by
    have nearbyDerivatives : ∀ᶠ t in 𝓝 u, DifferentiableAt ℝ (cylinderChart φ) (along y t) :=
      ((segmentMap n y).continuous.continuousAt.eventually
        ((smooth.of_le (show 1 ≤ ∞ by simp)).eventually (by simp))).mono
          fun _ a => a.differentiableAt_one
    filter_upwards [maps, chartDerivative.continuousAt.eventually trace.2, nearbyDerivatives]
      with t ht agree dt
    have sameTrace := agree ht
    have chainRule : fderiv ℝ Z t =
        (fderiv ℝ (cylinderChart φ) (along y t)).comp (segmentMap n y) :=
      (dt.hasFDerivAt.comp t (segmentMap n y).hasFDerivAt).fderiv
    have cutoff : horizontalCutoff g (Z t) = (g t.1 : ℂ) := by
      change (g (realPart n (cylinderChart φ (along y t))) : ℂ) = _
      rw [realPart_chart]
      rfl
    apply ContinuousAlternatingMap.ext
    intro a
    simp only [form, weightedCylinder, Ω, H, Pi.mul_apply, chainRule, cutoff, sameTrace, heatFactor,
      ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.compContinuousLinearMap_apply,
      smul_eq_mul, Function.comp_apply]
    have parametrized : Z t = cylinderChart φ (along y t) := rfl
    simp only [parametrized]
    ring
  constructor
  · exact ((smoothWeight.comp u (regularChart.of_le (by simp))).smul
      (smoothVolumePullback regularChart)).congr_of_eventuallyEq pullback
  · have dΩ : DifferentiableAt ℝ Ω (Z u) :=
      smoothWeight.differentiableAt_one.smul (differentiableAt_const _)
    let v := fderiv ℝ Z u ∘ cylinderFrame n
    let row := fun k => fderiv ℝ F (Z u) (v k)
    have tangents : ∀ k, v k ∈ TangentKernel r (Z u) :=
      fun k => cylinderTangents defining chartDerivative maps (cylinderFrame n k)
    have formula := claim_3_3_6_differential cr defining trace (heatFactor_holomorphic j w _)
      ((cutoffRegular dg).differentiable one_ne_zero _) v tangents
    rw [pullback.extDeriv_eq, extDeriv_pullback dΩ regularChart
      (by simp; exact WithTop.coe_le_coe.mpr le_top),
      ContinuousAlternatingMap.compContinuousLinearMap_apply,
      coefficientVolumeDerivative smoothWeight.differentiableAt_one v row, formula,
      derivativeMatrix dg (smooth.differentiableAt (by simp)) row]
    have power : (j:ℝ)^((n:ℝ)/2) = (Real.sqrt j)^n := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast (Nat.cast_nonneg j)]
      congr 1
      ring
    rw [trace.2.self_of_nhds onSurface, power, Complex.real_smul, ofReal_pow]
    unfold heatFactor cylinderDensity
    change f (Z u) * (_ * exp (-(j:ℂ) * p118_l25 (w - Z u))) * _ = _
    rw [show Z u = cylinderChart φ (along y u) from rfl, Function.comp_apply]
    ring

-- Equation (3.1), with the exact density estimated in Claim 3.3.6.
private lemma sliceDifference {M : Set (Space n)} {f : Space n → ℂ} (cr : SmoothCR M f)
    {φ : Column n × X → Column n} {r d : ℝ} (hr : 0 < r)
    (smooth : ∀ p ∈ closedBall (0:Column n) r ×ˢ closedBall (0:X) d,
      ContDiffAt ℝ ∞ (cylinderChart φ) p ∧ ∀ᶠ t in 𝓝 p, cylinderChart φ t ∈ M)
    {g : Column n → ℝ} (dg : ContDiff ℝ 1 g) (off : ∀ x, r ≤ ‖x‖ → g x = 0)
    {y : X} (hy : y ∈ closedBall (0:X) d) (j : ℕ) (w : Space n) :
    let T := ball (0:Column n) r ×ˢ Ioo (0:ℝ) 1
    sliceIntegral φ (f ∘ cylinderChart φ) g y j w -
      sliceIntegral φ (f ∘ cylinderChart φ) g 0 j w =
      (j:ℝ)^((n:ℝ)/2) • ∫ u : Column n × ℝ,
        exp (-(j:ℂ) * p118_l25 (w - cylinderChart φ (along y u))) *
          T.indicator (cylinderDensity φ (f ∘ cylinderChart φ) g y) u := by
  intro T
  have regular (u : CylinderPoint n) (hu : u ∈ closedBall 0 r ×ˢ Icc (0 : ℝ) 1) :
      along y u ∈ closedBall (0:Column n) r ×ˢ closedBall (0:X) d := by
    refine ⟨hu.1,?_⟩
    change u.2 • y ∈ closedBall (0:X) d
    rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg hu.2.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hu.2.2).trans (mem_closedBall_zero_iff.mp hy)
  have pull (u : CylinderPoint n) (hu : u ∈ closedBall 0 r ×ˢ Icc (0 : ℝ) 1) :=
    weightedPullback (u := u) (y := y) cr (smooth _ (regular u hu)).1
      ((segmentMap n y).continuous.continuousAt.eventually (smooth _ (regular u hu)).2) dg j w
  have mt : MeasurableSet T := measurableSet_ball.prod measurableSet_Ioo
  rw [← weightedStokes hr off (fun u hu => (pull u hu).1)]
  simp_rw [← Set.indicator_mul_right T
    (fun u => exp (-(j:ℂ) * p118_l25 (w - cylinderChart φ (along y u))))]
  rw [integral_indicator mt, ← integral_smul]
  refine setIntegral_congr_fun mt fun u hu => ?_
  exact (pull u ⟨ball_subset_closedBall hu.1, Ioo_subset_Icc_self hu.2⟩).2

private def horizontalDerivative (φ : Column n × X → Column n) (p : Column n × X) :=
  (fderiv ℝ φ p).comp (ContinuousLinearMap.inl ℝ (Column n) X)

-- In the plateau region the cutoff disappears and the horizontal
-- Jacobian is det(I + i ∂φ/∂x), the normalization in Claim 3.3.7.
private lemma sliceJacobian {φ : Column n × X → Column n} {p : Column n × X}
    (dφ : DifferentiableAt ℝ φ p) (f : Column n × X → ℂ)
    {g : Column n → ℝ} (hg : g p.1 = 1) :
    sliceAmplitude φ f g p =
      Matrix.det (Matrix.of (coords (ContinuousLinearMap.id ℝ _) + I • coords (horizontalDerivative φ p))) *
        f p := by
  have entries (A : Column n →L[ℝ] Column n) (i k : Fin n) :
      coords A i k = (A (EuclideanSpace.single k 1) i : ℂ) := by
    rw [← coords_mul, Finset.sum_eq_single k]
    · simp
    · intro a _ h
      simp [h]
    · simp
  have dZ : DifferentiableAt ℝ (cylinderChart φ) p := by
    unfold cylinderChart
    fun_prop
  unfold sliceAmplitude
  rw [hg,ofReal_one,one_mul,mul_comm]
  apply congrArg (· * f p)
  apply congrArg Matrix.det
  ext i k : 1
  simp only [Matrix.of_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, entries]
  let E : Column n →L[ℝ] ℂ := ofRealCLM.comp (PiLp.proj 2 (fun _ => ℝ) i)
  let P : Space n →L[ℝ] ℂ := ContinuousLinearMap.proj i
  have e : P ∘ cylinderChart φ = (E ∘ Prod.fst) + (fun t => I * E (φ t)) := rfl
  have lhs := P.hasFDerivAt.comp p dZ.hasFDerivAt
  rw [e] at lhs
  have rhs := (E.hasFDerivAt.comp p (ContinuousLinearMap.fst ℝ (Column n) X).hasFDerivAt).add
    ((E.hasFDerivAt.comp p dφ.hasFDerivAt).const_mul I)
  exact DFunLike.congr_fun (lhs.unique rhs) (EuclideanSpace.single k 1,0)

omit [NormedSpace ℝ X] in
private lemma continuousTrace {M : Set (Space n)} {f : Space n → ℂ} (cr : SmoothCR M f)
    {φ : Column n × X → Column n} {p : Column n × X}
    (dz : ContinuousAt (cylinderChart φ) p)
    (maps : ∀ᶠ t in 𝓝 p, cylinderChart φ t ∈ M) :
    ContinuousAt (f ∘ cylinderChart φ) p := by
  obtain ⟨F,⟨⟨V,hV,_,dF⟩,agree⟩,_⟩ := cr.2 _ maps.self_of_nhds
  exact ((dF.contDiffAt hV).continuousAt.comp dz).congr
    (((dz.eventually agree).and maps).mono fun _ h => h.1 h.2)

private lemma smoothChart {φ : Column n × X → Column n} {p : Column n × X}
    (dφ : ContDiffAt ℝ ∞ φ p) : ContDiffAt ℝ ∞ (cylinderChart φ) p := by
  apply contDiffAt_pi.mpr
  intro i
  unfold cylinderChart
  exact (ofRealCLM.contDiff.contDiffAt.comp p
    (show ContDiffAt ℝ ∞ (fun a : Column n × X => a.1 i) p by fun_prop)).add
    (contDiffAt_const.mul (ofRealCLM.contDiff.contDiffAt.comp p (contDiffAt_euclidean.mp dφ i)))

private lemma amplitudeContinuous {φ : Column n × X → Column n}
    {f : Column n × X → ℂ} {p : Column n × X}
    (dz : ContDiffAt ℝ ∞ (cylinderChart φ) p) (df : ContinuousAt f p)
    {g : Column n → ℝ} (dg : ContDiff ℝ 1 g) :
    ContinuousAt (sliceAmplitude φ f g) p := by
  have cd : ContinuousAt (fderiv ℝ (cylinderChart φ)) p :=
    (dz.fderiv_right (m := 1) (WithTop.coe_le_coe.mpr le_top)).continuousAt
  unfold sliceAmplitude
  apply ContinuousAt.mul
  · exact (ofRealCLM.continuous.comp (dg.continuous.comp continuous_fst)).continuousAt.mul df
  have D : Continuous (fun L : Column n × X →L[ℝ] Space n =>
      Matrix.det (Matrix.of fun i (k : Fin n) => L (EuclideanSpace.single k 1,0) i)) := by
    apply Continuous.matrix_det
    apply continuous_matrix
    intro i k
    simp only [Matrix.of_apply]
    fun_prop
  exact D.continuousAt.comp cd

-- The convolution uses functions on the whole parameter space. Extend
-- the graph continuously by cutting off inside its smooth neighborhood.
-- Only the unchanged germ will enter the geometric estimates.
private lemma extendChart [HasContDiffBump (Column n × X)]
    {φ : Column n × X → Column n} (smooth : ∀ᶠ p in 𝓝 0, ContDiffAt ℝ ∞ φ p) :
    ∃ ψ, Continuous ψ ∧ ψ =ᶠ[𝓝 0] φ := by
  obtain ⟨r,hr,sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp smooth
  let b : ContDiffBump (0 : Column n × X) := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  refine ⟨fun p => b p • φ p, continuous_iff_continuousAt.mpr fun p => ?_,?_⟩
  · by_cases hp : p ∈ closedBall 0 r
    · exact b.continuous.continuousAt.smul (show ContDiffAt ℝ ∞ φ p from sub hp).continuousAt
    refine (continuousAt_const (y := (0 : Column n))).congr ?_
    filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hp] with t ht
    rw [b.zero_of_le_dist (le_of_not_ge (mt mem_closedBall.mpr ht)),zero_smul]
  · filter_upwards [closedBall_mem_nhds _ b.rIn_pos] with t ht
    rw [b.one_of_mem_closedBall ht, one_smul]

private lemma smallHorizontal {φ : Column n × X → Column n}
    {D : Column n × X →L[ℝ] Column n} (smooth : ContDiffAt ℝ ∞ φ 0)
    (h : HasStrictFDerivAt φ D 0) (flat : ∀ x, D (x,0) = 0) :
    ∀ᶠ p in 𝓝 0, ‖horizontalDerivative φ p‖ < 1 := by
  have c : ContinuousAt (horizontalDerivative φ) 0 :=
    (smooth.fderiv_right (m := 1) (WithTop.coe_le_coe.mpr le_top)).continuousAt.clm_comp
      continuousAt_const
  have zero : horizontalDerivative φ 0 = 0 := by
    unfold horizontalDerivative
    rw [h.hasFDerivAt.fderiv]
    exact ContinuousLinearMap.ext flat
  exact c.norm.eventually (gt_mem_nhds (by simp [zero]))

-- First choose a box where the chart is regular and the horizontal
-- derivative has norm below one. Inside that box arrange the slope
-- estimate, then shrink once more for the uniform cylinder bound.
private lemma normalizedPatch [ProperSpace X] [HasContDiffBump X]
    {M : Set (Space n)} {φ : Column n × X → Column n}
    (c : Continuous φ) (smooth : ∀ᶠ p in 𝓝 0, ContDiffAt ℝ ∞ φ p)
    (maps : ∀ᶠ p in 𝓝 0, cylinderChart φ p ∈ M) {D : Column n × X →L[ℝ] Column n}
    (h : HasStrictFDerivAt φ D 0) (flat : ∀ x, D (x,0) = 0) :
    ∃ K ∈ 𝓝 (0 : Column n × X), IsCompact (cylinderChart φ '' K) ∧
      cylinderChart φ '' K ⊆ M ∧ ∀ f, SmoothCR M f →
        ∃ (b : ℕ → MultiIndex n → ℂ) (S : ℕ → Finset (MultiIndex n)),
          TendstoUniformlyOn (fun j w => ∑ α ∈ S j, p019_l30 (b j) 0 w α) f atTop
            (cylinderChart φ '' K) := by
  let Z := cylinderChart φ
  let U := {p | ContDiffAt ℝ ∞ φ p ∧ (∀ᶠ t in 𝓝 p, Z t ∈ M) ∧
    ‖horizontalDerivative φ p‖ < 1}
  have goodNeighborhood : U ∈ 𝓝 0 := smooth.and ((eventually_eventually_nhds.mpr maps).and
    (smallHorizontal smooth.self_of_nhds h flat))
  obtain ⟨R,D',A,hR,hD',_,_,inU,slope⟩ := p123_l13 h flat goodNeighborhood
  let W := closedBall (0:Column n) R ×ˢ closedBall (0:X) D'
  have slopeBox : W ∈ 𝓝 (0 : Column n × X) := by
    rw [show (0 : Column n × X) = (0,0) from rfl, nhds_prod_eq]
    exact prod_mem_prod (closedBall_mem_nhds 0 hR) (closedBall_mem_nhds 0 hD')
  have continuousDerivative : ContinuousOn (fderiv ℝ Z) W := fun p inBox =>
    ((smoothChart (inU inBox).1).fderiv_right (m := 1)
      (WithTop.coe_le_coe.mpr le_top)).continuousAt.continuousWithinAt
  obtain ⟨r,d,hr,hd,inW,decay⟩ := claim_3_3_6 h flat slopeBox continuousDerivative
  let V := closedBall (0:Column n) r ×ˢ closedBall (0:X) d
  let K : Set (Column n × X) := p120_l73 r (d/2)
  have smallBox : K ⊆ V := prod_mono (closedBall_subset_closedBall (by linarith))
    (closedBall_subset_closedBall (half_le_self hd.le))
  have regularBox : V ⊆ U := inW.trans inU
  have continuousChart : Continuous Z := by unfold Z cylinderChart; fun_prop
  obtain ⟨compact,near⟩ := p120_l79 hr (half_pos hd) continuousChart
  refine ⟨K,near,compact,image_subset_iff.mpr (fun p inBox =>
    (regularBox (smallBox inBox)).2.1.self_of_nhds),fun f cr => ?_⟩
  let g : ContDiffBump (0 : Column n) := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  -- An auxiliary transverse cutoff gives a globally bounded amplitude.
  -- It equals one on every slice used in the approximation, including
  -- the bottom, so it changes neither integral in (3.1).
  let b : ContDiffBump (0 : X) := ⟨d/2,d,half_pos hd,half_lt_self hd⟩
  have off (x) (hx : r ≤ ‖x‖) : g x = 0 := g.zero_of_le_dist (by rwa [dist_zero_right])
  have plateau (x) (hx : ‖x‖ ≤ r/2) : g x = 1 := g.one_of_mem_closedBall
    (mem_closedBall_zero_iff.mpr hx)
  have continuousOnBox (p) (inBox : p ∈ V) : ContinuousAt (f ∘ Z) p :=
    continuousTrace cr continuousChart.continuousAt (regularBox inBox).2.1
  let a := sliceAmplitude φ (f ∘ Z) g
  let amp := fun p : Column n × X => (b p.2 : ℂ) * a p
  have inSupportBox (p) (inBox : amp p ≠ 0) : p ∈ V := by
    constructor
    · exact mem_closedBall_zero_iff.mpr (le_of_not_ge fun hx => inBox
        (by simp [amp,a,sliceAmplitude,off _ hx]))
    · exact mem_closedBall.mpr (le_of_not_ge fun hx => inBox (by simp [amp,b.zero_of_le_dist hx]))
  have continuousAmplitude : Continuous amp := by
    apply continuous_iff_continuousAt.mpr
    intro p
    by_cases inBox : p ∈ V
    · exact (ofRealCLM.continuous.comp (b.continuous.comp continuous_snd)).continuousAt.mul
        (amplitudeContinuous (smoothChart (regularBox inBox).1) (continuousOnBox p inBox) g.contDiff)
    refine (continuousAt_const (y := (0 : ℂ))).congr ?_
    filter_upwards [(isClosed_closedBall.prod isClosed_closedBall).isOpen_compl.mem_nhds inBox] with t ht
    exact (not_not.mp (mt (inSupportBox t) ht)).symm
  have compactSupport : HasCompactSupport amp :=
    HasCompactSupport.of_support_subset_isCompact
      ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)) (fun _ => inSupportBox _)
  obtain ⟨C,bound⟩ := compactSupport.exists_bound_of_continuous continuousAmplitude
  have top : TendstoUniformlyOn (p124_l10 φ amp) (f ∘ Z) atTop K := by
    refine claim_3_3_7 ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)) c
      (fun p inBox => (regularBox (smallBox inBox)).1.hasStrictFDerivAt (by simp))
      continuousAmplitude bound ?_ ?_
    · intro p inBox x hx
      simpa using slope _ (inW (inSupportBox _ hx)) _ (inW (smallBox inBox))
    · intro p inBox
      have good := regularBox (smallBox inBox)
      refine ⟨horizontalDerivative φ p,good.2.2,fun _ => rfl,?_⟩
      have one := plateau p.1 ((mem_closedBall_zero_iff.mp inBox.1).trans (by linarith))
      unfold amp
      rw [b.one_of_mem_closedBall inBox.2,ofReal_one,one_mul]
      exact sliceJacobian (good.1.differentiableAt (by simp)) _ one
  have unchanged (y) (hy : y ∈ closedBall (0:X) (d/2)) (x) : amp (x,y) = a (x,y) := by
    simp [amp,b.one_of_mem_closedBall hy]
  have bottom (j) : Differentiable ℂ (sliceIntegral φ (f ∘ Z) g 0 j) := by
    have zero : (0:X) ∈ closedBall 0 (d/2) := mem_closedBall_self (by positivity)
    have continuous : Continuous (fun x => a (x,0)) := by
      simp_rw [← unchanged _ zero]
      exact continuousAmplitude.comp (continuous_id.prodMk continuous_const)
    have support : HasCompactSupport (fun x => a (x,0)) := by
      apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 r)
      intro x hx
      exact mem_closedBall_zero_iff.mpr (le_of_not_ge fun he => hx (by simp [a,sliceAmplitude,off x he]))
    exact p122_l41 (continuousChart.comp (continuous_id.prodMk continuous_const)) continuous support j
  apply p125_l107 compact bottom top
  -- Evaluate the uniform estimate at the transverse coordinate of
  -- the point itself. The upper slice then has precisely the translated
  -- form used in the convergence proof.
  have error := decay (f ∘ Z) g (fun p inBox => (continuousOnBox p inBox).continuousWithinAt)
    g.contDiff plateau
  have inclusion : K ⊆ (fun p => (p,p.2)) ⁻¹' (p120_l73 r d ×ˢ closedBall 0 d) :=
    fun p inBox => ⟨⟨inBox.1,(smallBox inBox).2⟩,(smallBox inBox).2⟩
  refine ((error.comp (fun p => (p,p.2))).mono inclusion).congr (Eventually.of_forall ?_)
  intro j p inBox
  have shift : p124_l10 φ amp j p = p124_l10 φ a j p := by
    unfold p124_l10
    simp only [show ∀ x, amp (p + (x,0)) = a (p + (x,0)) from fun x => by
      rw [show p + (x,0) = (p.1+x,p.2) by ext <;> simp]
      exact unchanged _ inBox.2 _]
  dsimp only [Function.comp_apply]
  rw [shift]
  rw [show p124_l10 φ a j p = sliceIntegral φ (f ∘ Z) g p.2 j (Z p) from
    (sliceIntegral_top φ (f ∘ Z) g j p).symm]
  exact (sliceDifference cr hr (fun q hq => ⟨smoothChart (regularBox hq).1,(regularBox hq).2.1⟩)
    g.contDiff off (smallBox inBox).2 j (Z p)).symm

-- The chart is obtained in a Euclidean norm, while Space n carries
-- the product norm. Transport defining functions and CR equations
-- explicitly when changing coordinates.
private lemma affineHypersurface {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {M : Set F}
    (smooth : Hypersurface ∞ M) {A : E → F} (dA : ContDiff ℝ ∞ A)
    (onto : ∀ z, Function.Surjective (fderiv ℝ A z)) : Hypersurface ∞ (A ⁻¹' M) := by
  intro z hz
  obtain ⟨r,_,V,near,op,dr,e⟩ := smooth _ hz
  refine ⟨r ∘ A,hz,A ⁻¹' V,dA.continuous.continuousAt near,op.preimage dA.continuous,
    dr.comp dA.contDiffOn (mapsTo_preimage _ _),fun w hw => ⟨?_,(e _ hw).2⟩⟩
  rw [fderiv_comp _ ((dr.contDiffAt (op.mem_nhds hw)).differentiableAt (by simp))
    (dA.differentiable (by simp) _)]
  intro zero
  apply (e _ hw).1
  apply ContinuousLinearMap.ext
  intro v
  obtain ⟨u,rfl⟩ := onto w v
  exact DFunLike.congr_fun zero u

private lemma affineTrace {M : Set (Space n)} {f : Space n → ℂ} (cr : SmoothCR M f)
    (L : Space n ≃L[ℂ] Space n) (p : Space n) :
    let A := fun z => p + L z
    SmoothCR (A ⁻¹' M) (f ∘ A) := by
  intro A
  have dA : ContDiff ℝ ∞ A := contDiff_const.add (L.contDiff.restrict_scalars ℝ)
  have der (z) : fderiv ℝ A z = L.toContinuousLinearMap.restrictScalars ℝ :=
    ((L.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.const_add p).fderiv
  refine ⟨affineHypersurface cr.1 dA (fun z => by rw [der]; exact L.surjective),?_⟩
  intro z hz
  obtain ⟨F,⟨⟨V,near,op,smooth⟩,agrees⟩,eq⟩ := cr.2 (A z) hz
  refine ⟨F ∘ A,⟨⟨A ⁻¹' V,dA.continuous.continuousAt near,op.preimage dA.continuous,
    smooth.comp dA.contDiffOn (mapsTo_preimage _ _)⟩,dA.continuous.continuousAt.eventually agrees⟩,?_⟩
  intro r dr v hv
  obtain ⟨s,ds⟩ := cr.1 (A z) hz
  have incl := proposition_2_2_6_inclusion dr ds (dA.differentiable (by simp) z)
    (mapsTo_preimage A M)
  rw [der] at incl
  have hi : L v ∈ ComplexTangent s (A z) :=
    ⟨incl hv.1,by rw [← map_smul]; exact incl hv.2⟩
  unfold p111_l11
  rw [fderiv_comp _ ((smooth.contDiffAt near).differentiableAt (by simp))
    (dA.differentiable (by simp) _),der]
  change fderiv ℝ F (A z) (L v) + I * fderiv ℝ F (A z) (L (I • v)) = 0
  rw [map_smul]
  exact eq s ds (L v) hi

private lemma readCoordinates : Tendsto (readGraph (n := n)) (𝓝 0) (𝓝 0) := by
  have c : Continuous (readGraph (n := n)) := by
    unfold readGraph
    apply Continuous.prodMk
    · exact (realPart _).continuous
    · exact (contDiff_euclidean (𝕜 := ℝ) (n := 1) |>.mpr
        (fun i => imCLM.contDiff.comp
          (show ContDiff ℝ 1 (fun z : Space (n+1) => z i.castSucc) by fun_prop))).continuous
  have zero : readGraph (0 : Space (n+1)) = 0 := by
    ext i <;> simp [readGraph]
  simpa only [zero] using c.continuousAt (x := 0) |>.tendsto

-- Return to the original variables. The inverse chart reads the
-- real coordinates and the first n−1 imaginary coordinates. This gives
-- the relative neighborhood assertion even after shrinking the box.
private lemma approximatePositiveDimension {M : Set (Space (n+1))} {p : Space (n+1)}
    (smooth : Hypersurface ∞ M) (point : p ∈ M) :
    ∃ K, IsCompact K ∧ K ⊆ M ∧ K ∈ 𝓝[M] p ∧
      ∀ f, SmoothCR M f → ∃ P : ℕ → MvPolynomial (Fin (n+1)) ℂ,
        TendstoUniformlyOn (fun j z => MvPolynomial.eval z (P j)) f atTop K := by
  let E := EuclideanSpace ℂ (Fin (n+1))
  let B : Space (n+1) ≃L[ℂ] E := (PiLp.continuousLinearEquiv 2 ℂ _).symm
  have dim : Module.finrank ℂ E = n + 1 := by simp [E]
  have rotated := affineHypersurface smooth (A := B.symm)
    (B.symm.contDiff.restrict_scalars ℝ) (fun z => by
      rw [show fderiv ℝ B.symm z = B.symm.toContinuousLinearMap.restrictScalars ℝ from
        (B.symm.toContinuousLinearMap.restrictScalars ℝ).fderiv]
      exact B.symm.surjective)
  have basePoint : B p ∈ B.symm ⁻¹' M := by simpa using point
  obtain ⟨F,h,_,smoothH,zero,_,strict,flat,entries,left,chart,_,substitution⟩ :=
    p120_l50 dim rotated basePoint
  let L := F.trans B.symm
  let A := fun z => p + L z
  let back := fun z => F.symm (B z - B p)
  have coordinateChange (z) : B.symm (B p + F z) = A z := by simp [A,L]
  have inverse (z) : A (back z) = z := by simp [← coordinateChange,back]
  let φ := graphImaginary h
  have smoothGraph : ∀ᶠ u in 𝓝 0, ContDiffAt ℝ ∞ φ u :=
    smoothH.mono fun u hu => (freeImaginary n).contDiff.contDiffAt.add (hu.smul contDiffAt_const)
  obtain ⟨ψ,continuousExtension,same⟩ := extendChart smoothGraph
  have graph : ∀ᶠ z in 𝓝 0, A z ∈ M ↔ cylinderChart ψ (readGraph z) = z := by
    filter_upwards [chart,readCoordinates.eventually same] with z inChart sameGraph
    rw [← coordinateChange, ← mem_preimage, inChart]
    have project : cylinderChart ψ (readGraph z) = cylinderChart φ (readGraph z) := by
      funext j
      simp only [cylinderChart,sameGraph]
    rw [project]
    constructor
    · intro value
      funext j
      cases j using Fin.lastCases with
      | last =>
        apply Complex.ext <;> simp [cylinderChart,φ,(entries (readGraph z)).2,← value]
        rfl
      | cast j =>
        apply Complex.ext <;> simp [cylinderChart,φ,(entries (readGraph z)).1] <;> rfl
    · intro written
      have last := congrArg (fun w : Space (n+1) => (w (Fin.last n)).im) written
      simpa [cylinderChart,φ,(entries (readGraph z)).2] using last.symm
  have regular : ∀ᶠ u in 𝓝 0, ContDiffAt ℝ ∞ ψ u :=
    (smoothGraph.and same.eventually_nhds).mono fun _ a => a.1.congr_of_eventuallyEq a.2
  have origin : cylinderChart ψ 0 = 0 := by
    funext j
    simp [cylinderChart,same.self_of_nhds,φ,graphImaginary,zero]
  have centered : Tendsto (cylinderChart ψ) (𝓝 0) (𝓝 0) := by
    simpa only [origin] using (smoothChart regular.self_of_nhds).continuousAt.tendsto
  have maps : ∀ᶠ u in 𝓝 0, cylinderChart ψ u ∈ A ⁻¹' M := by
    filter_upwards [centered.eventually graph,same] with u hu sameGraph
    apply hu.mpr
    have project : cylinderChart ψ u = cylinderChart φ u := by
      funext j
      simp only [cylinderChart,sameGraph]
    rw [project,show readGraph (cylinderChart φ u) = u from left u,project]
  obtain ⟨K,near,compact,inside,approx⟩ :=
    normalizedPatch continuousExtension regular maps (strict.congr_of_eventuallyEq same.symm) flat
  refine ⟨A '' (cylinderChart ψ '' K),compact.image (show Continuous A by unfold A; fun_prop),
    image_subset_iff.mpr inside,?_,?_⟩
  · have inverseLimit : Tendsto back (𝓝 p) (𝓝 0) := by
      simpa [back] using (show Continuous back by unfold back; fun_prop).continuousAt (x := p) |>.tendsto
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (inverseLimit.eventually graph),
      mem_nhdsWithin_of_mem_nhds ((readCoordinates.comp inverseLimit) near)] with x hx onGraph small
    exact ⟨back x,⟨readGraph (back x),small,onGraph.mp (by rwa [inverse])⟩,inverse x⟩
  · intro f cr
    obtain ⟨b,S,limit⟩ := approx _ (affineTrace cr L p)
    choose P formula using fun j => substitution B (b j) (S j)
    refine ⟨P,Metric.tendstoUniformlyOn_iff.mpr ?_⟩
    intro ε pos
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp limit ε pos] with j hj
    rintro _ ⟨z,inChart,rfl⟩
    have backA : F.symm (B (A z) - B p) = z := by rw [← coordinateChange]; simp
    rw [formula,backA]
    exact hj z inChart

/-- Theorem 3.3.1 (Baouendi–Trèves). At every point of a smooth real
hypersurface there is a compact relative neighborhood on which every
smooth CR function is the uniform limit of holomorphic polynomials. -/
theorem theorem_3_3_1 {M : Set (Space n)} {p : Space n}
    (smooth : Hypersurface ∞ M) (point : p ∈ M) :
    ∃ K, IsCompact K ∧ K ⊆ M ∧ K ∈ 𝓝[M] p ∧
      ∀ f, SmoothCR M f → ∃ P : ℕ → MvPolynomial (Fin n) ℂ,
        TendstoUniformlyOn (fun j z => MvPolynomial.eval z (P j)) f atTop K := by
  cases n with
  | zero =>
    -- No regular defining function exists in dimension zero.
    obtain ⟨r,dr⟩ := smooth p point
    apply False.elim
    apply (local_data dr).2.1
    ext v
    rw [Subsingleton.elim v 0,map_zero,map_zero]
  | succ n => exact approximatePositiveDimension smooth point
abbrev BaouendiTrevesApproximation := @theorem_3_3_1

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter03
