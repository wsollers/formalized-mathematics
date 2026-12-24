import Lebl.TastyBitsOfSeveralComplexVariables.Chapter03.Traces
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter02.SmoothDivision
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.Topology.TietzeExtension
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
# Continuous CR traces, Remark 3.2.4 on p. 111

Lebl mentions the distributional interpretation without developing it.
This supplied construction tests a continuous trace against smooth compactly
supported vector densities of type (0,1). Pairing with minus their divergence
moves the derivative to the test, as in integration by parts.

The pairing is complex linear in the density and has order at most one.
For smooth traces the chain rule and the absolute Jacobian give invariance
under changes of coordinates. Uniform approximation on the two compact
supports extends this to continuous traces.

For the converse in class C¹, choose a chart from the implicit graph
and extend a given complex tangent vector smoothly. Multiplying the field
by arbitrary scalar tests recovers the pointwise equations of Definition 3.2.3.
-/

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter03
open Complex Filter Set Chapter01 Chapter02 MeasureTheory Function
open scoped Topology ContDiff

variable {n : ℕ} {S : Set (Space n)} {u : Space n → ℂ}

namespace CRTest

abbrev Index (n : ℕ) := Fin (2*n - 1)
abbrev Parameter (n : ℕ) := Index n → ℝ

/-- Local coordinates on the real hypersurface with their smooth inverse. -/
structure Chart (S : Set (Space n)) where
  domain : Set (Parameter n)
  openDomain : IsOpen domain
  point : Parameter n → Space n
  smooth : ContDiffOn ℝ ∞ point domain
  surface : MapsTo point domain S
  inverse : Space n → Parameter n
  left : LeftInvOn inverse point domain
  patch : ∀ y ∈ domain, ∀ᶠ p in 𝓝 (point y), p ∈ S →
    inverse p ∈ domain ∧ point (inverse p) = p
  inverseSmooth : ∀ y ∈ domain, ContDiffAt ℝ ∞ inverse (point y)

/-- A compactly supported smooth complex vector density a + i b of type
(0,1). In local coordinates the volume factor is included in a and b. -/
structure Density (C : Chart S) where
  a : Parameter n → Parameter n
  b : Parameter n → Parameter n
  smoothA : ContDiff ℝ ∞ a
  smoothB : ContDiff ℝ ∞ b
  K : Set (Parameter n)
  compact : IsCompact K
  inside : K ⊆ C.domain
  outside : ∀ y ∉ K, a y = 0 ∧ b y = 0
  antiholomorphic : ∀ y ∈ C.domain,
    fderiv ℝ C.point y (b y) = I • fderiv ℝ C.point y (a y)

variable {C : Chart S}

namespace Density

variable (T : Density C)

def coefficient (i : Index n) (y : Parameter n) : ℂ := T.a y i + I * T.b y i

def coordinateDerivative (i : Index n) (y : Parameter n) : ℂ :=
  fderiv ℝ (T.coefficient i) y (Pi.single i 1)

/-- The transpose of a first-order field on test densities is minus
the divergence. This is the bilinear, distributional convention. -/
def adjoint (y : Parameter n) : ℂ := - ∑ i, T.coordinateDerivative i y

/-- The tangential derivative of a continuous trace paired with a test density. -/
def weakDerivative (u : Space n → ℂ) : ℂ :=
  ∫ y, u (C.point y) * T.adjoint y

lemma coefficientSmooth (i : Index n) : ContDiff ℝ ∞ (T.coefficient i) := by
  have ca := contDiff_pi.mp T.smoothA i
  have cb := contDiff_pi.mp T.smoothB i
  exact (ofRealCLM.contDiff.comp ca).add (contDiff_const.mul (ofRealCLM.contDiff.comp cb))

lemma coefficientSupport (i : Index n) : tsupport (T.coefficient i) ⊆ T.K := by
  apply closure_minimal _ T.compact.isClosed
  intro y hy
  by_contra he
  exact hy (by simp [coefficient,(T.outside y he).1,(T.outside y he).2])

lemma partialOutside (i : Index n) {y : Parameter n} (hy : y ∉ T.K) :
    T.coordinateDerivative i y = 0 := by
  by_contra ne
  exact hy (T.coefficientSupport i (tsupport_fderiv_apply_subset ℝ (Pi.single i 1)
    (subset_tsupport _ ne)))

lemma adjointOutside {y : Parameter n} (hy : y ∉ T.K) : T.adjoint y = 0 := by
  simp [adjoint,fun i => T.partialOutside i hy]

lemma partialContinuous (i : Index n) : Continuous (T.coordinateDerivative i) :=
  ((T.coefficientSmooth i).continuous_fderiv (by simp)).clm_apply continuous_const

lemma adjointContinuous : Continuous T.adjoint := by
  unfold adjoint
  exact (continuous_finsetSum _ (fun i _ => T.partialContinuous i)).neg

lemma integrable {G : Parameter n → ℂ} (continuousG : ContinuousOn G C.domain)
    (zero : ∀ y ∉ T.K, G y = 0) : Integrable G volume := by
  apply (integrableOn_iff_integrable_of_support_subset (s := T.K) ?_).mp
  · exact ContinuousOn.integrableOn_compact T.compact (continuousG.mono T.inside)
  · intro y hy
    exact Classical.byContradiction fun h => hy (zero y h)

lemma contraction (L : Parameter n →L[ℝ] ℂ) (y : Parameter n) :
    ∑ i, L (Pi.single i 1) * T.coefficient i y = L (T.a y) + I * L (T.b y) := by
  have expand (v : Parameter n) : L v = ∑ i, (v i : ℂ) * L (Pi.single i 1) := by
    have split : ∑ i, v i • (Pi.single i 1 : Parameter n) = v := by
      ext j
      simp [Finset.sum_apply,Pi.single_apply]
    calc
      L v = L (∑ i, v i • (Pi.single i 1 : Parameter n)) := congrArg L split.symm
      _ = _ := by simp [map_sum,map_smul,Complex.real_smul]
  rw [expand (T.a y),expand (T.b y),Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold coefficient
  ring

def action (f : Parameter n → ℂ) (y : Parameter n) :=
  fderiv ℝ f y (T.a y) + I * fderiv ℝ f y (T.b y)

lemma byParts {u : Space n → ℂ} (regular : ContDiffOn ℝ 1 (u ∘ C.point) C.domain) :
    T.weakDerivative u = ∫ y, T.action (u ∘ C.point) y := by
  let f := u ∘ C.point
  have lhs (i : Index n) : Integrable (fun y => f y * T.coordinateDerivative i y) volume :=
    T.integrable (regular.continuousOn.mul (T.partialContinuous i).continuousOn)
      (fun _ hy => by rw [T.partialOutside i hy,mul_zero])
  have rhs (i : Index n) :
      Integrable (fun y => fderiv ℝ f y (Pi.single i 1) * T.coefficient i y) volume := by
    have cf := regular.continuousOn_fderiv_of_isOpen C.openDomain le_rfl
    apply T.integrable ((cf.clm_apply continuousOn_const).mul
      (T.coefficientSmooth i).continuous.continuousOn)
    intro y hy
    simp [coefficient,(T.outside y hy).1,(T.outside y hy).2]
  have parts (i : Index n) :
      (∫ y, f y * T.coordinateDerivative i y) =
        - ∫ y, fderiv ℝ f y (Pi.single i 1) * T.coefficient i y := by
    have prod : Integrable (fun y => f y * T.coefficient i y) volume := by
      apply T.integrable (regular.continuousOn.mul (T.coefficientSmooth i).continuous.continuousOn)
      intro y hy
      simp [coefficient,(T.outside y hy).1,(T.outside y hy).2]
    exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (rhs i) (lhs i) prod
      (fun _ hy => (regular.contDiffAt (C.openDomain.mem_nhds
        (T.inside (T.coefficientSupport i hy)))).differentiableAt (by simp))
      (fun _ _ => (T.coefficientSmooth i).differentiable (by simp) _)
  have rewriteRight (y : Parameter n) : T.action f y =
      ∑ i, fderiv ℝ f y (Pi.single i 1) * T.coefficient i y := (T.contraction _ y).symm
  change (∫ y, f y * (-∑ i, T.coordinateDerivative i y)) = ∫ y, T.action f y
  simp_rw [mul_neg,Finset.mul_sum,rewriteRight]
  rw [integral_neg,integral_finsetSum _ (fun i _ => lhs i),integral_finsetSum _ (fun i _ => rhs i)]
  simp_rw [parts,Finset.sum_neg_distrib,neg_neg]

lemma byPartsOn {u : Space n → ℂ} (regular : ContDiffOn ℝ 1 (u ∘ C.point) C.domain) :
    T.weakDerivative u = ∫ y in C.domain, T.action (u ∘ C.point) y := by
  rw [T.byParts regular]
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro y hy
  obtain ⟨zeroA,zeroB⟩ := T.outside y (fun h => hy (T.inside h))
  simp [action,zeroA,zeroB]

end Density

namespace Chart

variable (C : Chart S)

lemma differentiable {y : Parameter n} (hy : y ∈ C.domain) :
    DifferentiableAt ℝ C.point y :=
  (C.smooth.contDiffAt (C.openDomain.mem_nhds hy)).differentiableAt (by simp)

lemma tangent {y : Parameter n} (hy : y ∈ C.domain)
    {r : Space n → ℝ} (level : DefiningFunction ∞ S (C.point y) r)
    (v : Parameter n) : fderiv ℝ r (C.point y) (fderiv ℝ C.point y v) = 0 := by
  obtain ⟨smoothR,_,_,vanish⟩ := local_data level
  have zero : r ∘ C.point =ᶠ[𝓝 y] fun _ => 0 := by
    filter_upwards [C.openDomain.mem_nhds hy,(C.differentiable hy).continuousAt.eventually vanish]
      with z hz h using h.mp (C.surface hz)
  have deriv := zero.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp _ (smoothR.differentiableAt (by simp)) (C.differentiable hy)] at deriv
  simp only [fderiv_fun_const] at deriv
  exact congrArg (fun L : Parameter n →L[ℝ] ℝ => L v) deriv

lemma pullback {y : Parameter n} (hy : y ∈ C.domain) {F : Space n → ℂ}
    (trace : germTrace 1 S u (C.point y) F) :
    ContDiffAt ℝ 1 (u ∘ C.point) y ∧
    fderiv ℝ (u ∘ C.point) y = (fderiv ℝ F (C.point y)).comp (fderiv ℝ C.point y) := by
  obtain ⟨⟨V,hV,_,smoothF⟩,same⟩ := trace
  have e : u ∘ C.point =ᶠ[𝓝 y] F ∘ C.point := by
    filter_upwards [C.openDomain.mem_nhds hy,(C.differentiable hy).continuousAt.eventually same]
      with z hz h using (h (C.surface hz)).symm
  have regular := smoothF.contDiffAt hV
  refine ⟨(regular.comp y ((C.smooth.contDiffAt
    (C.openDomain.mem_nhds hy)).of_le (by simp))).congr_of_eventuallyEq e,?_⟩
  rw [e.fderiv_eq,fderiv_comp _ (regular.differentiableAt (by simp)) (C.differentiable hy)]

lemma action_zero (T : Density C) (h : OnceDifferentiableCR S u) {y : Parameter n}
    (hy : y ∈ C.domain) : T.action (u ∘ C.point) y = 0 := by
  obtain ⟨F,trace,equations⟩ := h.2 _ (C.surface hy)
  obtain ⟨r,level⟩ := h.1 _ (C.surface hy)
  have tangentA : fderiv ℝ C.point y (T.a y) ∈ ComplexTangent r (C.point y) := by
    refine ⟨C.tangent hy level _,?_⟩
    rw [← T.antiholomorphic y hy]
    exact C.tangent hy level _
  unfold Density.action
  rw [(C.pullback hy trace).2,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
    T.antiholomorphic y hy]
  exact equations r level _ tangentA

lemma classical (T : Density C) (h : OnceDifferentiableCR S u) : T.weakDerivative u = 0 := by
  have regular : ContDiffOn ℝ 1 (u ∘ C.point) C.domain := by
    intro y hy
    obtain ⟨F,trace,_⟩ := h.2 _ (C.surface hy)
    exact (C.pullback hy trace).1.contDiffWithinAt
  rw [T.byPartsOn regular]
  exact setIntegral_eq_zero_of_forall_eq_zero (fun _ hy => C.action_zero T h hy)

end Chart

namespace Density

variable (T : Density C)

lemma pairingIntegrable (h : ContinuousOn u S) :
    Integrable (fun y => u (C.point y) * T.adjoint y) volume := by
  apply T.integrable ((h.comp C.smooth.continuousOn C.surface).mul T.adjointContinuous.continuousOn)
  exact fun _ hy => by rw [Pi.mul_apply,T.adjointOutside hy,mul_zero]

def mass := ∫ y, ‖T.adjoint y‖

lemma mass_nonneg : 0 ≤ T.mass := integral_nonneg (fun _ => norm_nonneg _)

lemma estimate {v : Space n → ℂ} (hu : ContinuousOn u S) (hv : ContinuousOn v S)
    {ε : ℝ} (close : ∀ y ∈ T.K, dist (u (C.point y)) (v (C.point y)) ≤ ε) :
    dist (T.weakDerivative u) (T.weakDerivative v) ≤ ε * T.mass := by
  rw [dist_eq_norm,weakDerivative,weakDerivative,← integral_sub (T.pairingIntegrable hu)
    (T.pairingIntegrable hv)]
  have adjInt := T.adjointContinuous.integrable_of_hasCompactSupport (μ := volume)
    (HasCompactSupport.intro T.compact (fun _ hy => T.adjointOutside hy))
  unfold mass
  rw [← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans (integral_mono
    ((T.pairingIntegrable hu).sub (T.pairingIntegrable hv)).norm (adjInt.norm.const_mul ε) ?_)
  intro y
  change ‖u (C.point y) * T.adjoint y - v (C.point y) * T.adjoint y‖ ≤ ε * ‖T.adjoint y‖
  rw [← sub_mul,norm_mul,← dist_eq_norm]
  by_cases hy : y ∈ T.K
  · exact mul_le_mul_of_nonneg_right (close y hy) (norm_nonneg _)
  · simp [T.adjointOutside hy]

lemma congr {v : Space n → ℂ} (same : EqOn u v S) : T.weakDerivative u = T.weakDerivative v := by
  apply integral_congr_ae
  filter_upwards with y
  by_cases hy : y ∈ T.K
  · rw [same (C.surface (T.inside hy))]
  · simp [T.adjointOutside hy]

lemma add {v : Space n → ℂ} (hu : ContinuousOn u S) (hv : ContinuousOn v S) :
    T.weakDerivative (u+v) = T.weakDerivative u + T.weakDerivative v := by
  simp only [weakDerivative,Pi.add_apply,add_mul]
  exact integral_add (T.pairingIntegrable hu) (T.pairingIntegrable hv)

lemma smul (c : ℂ) : T.weakDerivative (c • u) = c * T.weakDerivative u := by
  simp only [weakDerivative,Pi.smul_apply,smul_eq_mul,mul_assoc,integral_const_mul]

/-- Addition and multiplication by a complex scalar preserve the test
densities of type (0,1). -/
def plus (R : Density C) : Density C where
  a := T.a + R.a
  b := T.b + R.b
  smoothA := T.smoothA.add R.smoothA
  smoothB := T.smoothB.add R.smoothB
  K := T.K ∪ R.K
  compact := T.compact.union R.compact
  inside := union_subset T.inside R.inside
  outside := by
    intro y hy
    obtain ⟨ta,tb⟩ := T.outside y (fun h => hy (Or.inl h))
    obtain ⟨ra,rb⟩ := R.outside y (fun h => hy (Or.inr h))
    simp [ta,tb,ra,rb]
  antiholomorphic := by
    intro y hy
    simp only [Pi.add_apply,map_add,T.antiholomorphic y hy,R.antiholomorphic y hy,smul_add]

def scale (c : ℂ) : Density C where
  a := fun y => c.re • T.a y - c.im • T.b y
  b := fun y => c.im • T.a y + c.re • T.b y
  smoothA := ((contDiff_const (c := c.re)).smul T.smoothA).sub
    ((contDiff_const (c := c.im)).smul T.smoothB)
  smoothB := ((contDiff_const (c := c.im)).smul T.smoothA).add
    ((contDiff_const (c := c.re)).smul T.smoothB)
  K := T.K
  compact := T.compact
  inside := T.inside
  outside := fun y hy => by simp [(T.outside y hy).1,(T.outside y hy).2]
  antiholomorphic := by
    intro y hy
    simp only [map_sub,map_add,map_smul,T.antiholomorphic y hy,smul_sub,
      smul_comm I c.re,smul_comm I c.im,J_sq,smul_neg,sub_neg_eq_add]
    exact add_comm _ _

lemma coefficientPlus (R : Density C) (i : Index n) :
    (T.plus R).coefficient i = T.coefficient i + R.coefficient i := by
  funext y
  simp [coefficient,plus]; ring

lemma coefficientScale (c : ℂ) (i : Index n) :
    (T.scale c).coefficient i = c • T.coefficient i := by
  funext y
  simp only [coefficient,scale,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    ofReal_sub,ofReal_add,ofReal_mul]
  apply Complex.ext <;> simp
  ring

lemma linearInTest (hu : ContinuousOn u S) (R : Density C) (c : ℂ) :
    ((T.scale c).plus R).weakDerivative u = c * T.weakDerivative u + R.weakDerivative u := by
  have coord (i : Index n) (y : Parameter n) :
      ((T.scale c).plus R).coordinateDerivative i y =
        c * T.coordinateDerivative i y + R.coordinateDerivative i y := by
    have dt := (T.coefficientSmooth i).differentiable (by simp) y
    have dr := (R.coefficientSmooth i).differentiable (by simp) y
    unfold coordinateDerivative
    rw [coefficientPlus,coefficientScale,fderiv_add (dt.const_smul c) dr,fderiv_const_smul dt]
    rfl
  have divergence (y : Parameter n) :
      ((T.scale c).plus R).adjoint y = c * T.adjoint y + R.adjoint y := by
    simp only [adjoint,coord,Finset.sum_add_distrib,← Finset.mul_sum]
    ring
  unfold weakDerivative
  rw [← integral_const_mul,← integral_add ((T.pairingIntegrable hu).const_mul c)
    (R.pairingIntegrable hu)]
  apply integral_congr_ae
  filter_upwards with y
  rw [divergence]
  ring

/-- On any fixed compact patch, first derivatives of the test coefficients
control the pairing. The bound is uniform in the choice of the density. -/
lemma order_one (hu : ContinuousOn u S) {L : Set (Parameter n)} (compact : IsCompact L)
    (inside : L ⊆ C.domain) (supported : T.K ⊆ L) {B : ℝ}
    (bound : ∀ y ∈ L, ∀ i, ‖T.coordinateDerivative i y‖ ≤ B) :
    ‖T.weakDerivative u‖ ≤ (∫ y in L, ‖u (C.point y)‖) * (Fintype.card (Index n) * B) := by
  have zero (y) (hy : y ∉ L) : u (C.point y) * T.adjoint y = 0 := by
    rw [T.adjointOutside (fun h => hy (supported h)),mul_zero]
  have trace := (hu.comp C.smooth.continuousOn C.surface).norm.mono inside
  rw [weakDerivative,← setIntegral_eq_integral_of_forall_compl_eq_zero zero,← integral_mul_const]
  refine (norm_integral_le_integral_norm _).trans (setIntegral_mono_on
    (T.pairingIntegrable hu).norm.integrableOn
    (ContinuousOn.integrableOn_compact compact (trace.mul continuousOn_const))
    compact.measurableSet ?_)
  intro y hy
  rw [norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [adjoint,norm_neg]
  simpa using norm_sum_le_of_le Finset.univ (f := fun i => T.coordinateDerivative i y)
    (n := fun _ => B) (fun i _ => bound y hy i)

variable {D : Chart S} (R : Density D)

/-- A change of coordinates sends the vector part forward by the derivative.
The absolute Jacobian accounts for the volume density, including an orientation
reversal. No condition on the divergences is imposed. -/
structure Reparametrizes (σ : Parameter n → Parameter n) : Prop where
  bijective : BijOn σ C.domain D.domain
  samePoints : EqOn C.point (D.point ∘ σ) C.domain
  differentiable : ∀ y ∈ C.domain, DifferentiableAt ℝ σ y
  realPart : ∀ y ∈ C.domain,
    fderiv ℝ σ y (T.a y) = |(fderiv ℝ σ y).det| • R.a (σ y)
  imaginaryPart : ∀ y ∈ C.domain,
    fderiv ℝ σ y (T.b y) = |(fderiv ℝ σ y).det| • R.b (σ y)

lemma smooth_change {σ : Parameter n → Parameter n} (change : T.Reparametrizes R σ)
    (smooth : ContDiff ℝ 1 u) : T.weakDerivative u = R.weakDerivative u := by
  have reg (P : Chart S) : ContDiffOn ℝ 1 (u ∘ P.point) P.domain :=
    smooth.contDiffOn.comp (P.smooth.of_le (by simp)) (mapsTo_univ _ _)
  rw [T.byPartsOn (reg C),R.byPartsOn (reg D),← change.bijective.image_eq]
  have d (y) (hy : y ∈ C.domain) := (change.differentiable y hy).hasFDerivAt.hasFDerivWithinAt
    (s := C.domain)
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume C.openDomain.measurableSet
    d change.bijective.injOn]
  apply setIntegral_congr_fun C.openDomain.measurableSet
  intro y hy
  have same : u ∘ C.point =ᶠ[𝓝 y] (u ∘ D.point) ∘ σ := by
    filter_upwards [C.openDomain.mem_nhds hy] with z hz
    exact congrArg u (change.samePoints hz)
  have deriv := ((reg D).contDiffAt (D.openDomain.mem_nhds
    (change.bijective.mapsTo hy))).differentiableAt (by simp)
  simp only [action,same.fderiv_eq (𝕜 := ℝ),fderiv_comp y deriv (change.differentiable y hy),
    ContinuousLinearMap.comp_apply,change.realPart y hy,change.imaginaryPart y hy,
    map_smul,Complex.real_smul]
  ring

end Density

-- Extend the real and imaginary parts on a compact patch, then approximate
-- in the ambient space. No extension outside the patch enters the answer.
private lemma smoothOnCompact {K : Set (Space n)} (compact : IsCompact K)
    (continuous : ContinuousOn u K) {ε : ℝ} (positive : 0 < ε) :
    ∃ v : Space n → ℂ, ContDiff ℝ 1 v ∧ ∀ p ∈ K, dist (u p) (v p) ≤ ε := by
  have extend (f : Space n → ℝ) (hf : ContinuousOn f K) :
      ∃ g : Space n → ℝ, Continuous g ∧ EqOn g f K := by
    let F : C(K,ℝ) := ⟨K.restrict f,continuousOn_iff_continuous_restrict.mp hf⟩
    obtain ⟨g,hg⟩ := F.exists_restrict_eq compact.isClosed
    exact ⟨g,g.continuous,fun p hp => congrArg (fun h : C(K,ℝ) => h ⟨p,hp⟩) hg⟩
  obtain ⟨a,ca,ea⟩ := extend (Complex.re ∘ u) (Complex.continuous_re.comp_continuousOn continuous)
  obtain ⟨b,cb,eb⟩ := extend (Complex.im ∘ u) (Complex.continuous_im.comp_continuousOn continuous)
  let F (p : Space n) : ℂ := a p + b p * I
  have cF : Continuous F := by unfold F; fun_prop
  obtain ⟨v,dv,near,_⟩ := cF.exists_contDiff_approx 1 (ε := fun _ => ε)
    continuous_const (fun _ => positive)
  refine ⟨v,by simpa using dv,fun p hp => ?_⟩
  have equal : F p = u p := by unfold F; rw [ea hp,eb hp]; exact Complex.re_add_im _
  rw [dist_comm,← equal]
  exact (near p).le

namespace Density

variable {D : Chart S} (T : Density C) (R : Density D)

/-- A change of chart preserves the pairing for continuous traces. The
Jacobian acts on the test density, so no differentiability of the trace
is needed to transport its weak derivative. -/
theorem changeOfChart {σ : Parameter n → Parameter n} (change : T.Reparametrizes R σ)
    (continuous : ContinuousOn u S) : T.weakDerivative u = R.weakDerivative u := by
  apply dist_le_zero.mp
  apply le_of_forall_pos_le_add
  intro ε hε
  let K := C.point '' T.K ∪ D.point '' R.K
  have compact : IsCompact K := (T.compact.image_of_continuousOn
    (C.smooth.continuousOn.mono T.inside)).union
      (R.compact.image_of_continuousOn (D.smooth.continuousOn.mono R.inside))
  have sub : K ⊆ S := by
    rintro _ (⟨x,hx,rfl⟩|⟨x,hx,rfl⟩)
    · exact C.surface (T.inside hx)
    · exact D.surface (R.inside hx)
  have positive : 0 < T.mass + R.mass + 1 :=
    add_pos_of_nonneg_of_pos (add_nonneg T.mass_nonneg R.mass_nonneg) zero_lt_one
  let δ := ε / (T.mass + R.mass + 1)
  have small : 0 < δ := div_pos hε positive
  obtain ⟨v,smooth,close⟩ := smoothOnCompact compact (continuous.mono sub) small
  have first := T.estimate continuous smooth.continuous.continuousOn
    (fun y hy => close _ (Or.inl ⟨y,hy,rfl⟩))
  have second := R.estimate continuous smooth.continuous.continuousOn
    (fun y hy => close _ (Or.inr ⟨y,hy,rfl⟩))
  rw [T.smooth_change R change smooth] at first
  calc
    _ ≤ δ * T.mass + δ * R.mass :=
      (dist_triangle_right _ _ _).trans (add_le_add first second)
    _ ≤ δ * (T.mass + R.mass + 1) := by
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) small.le
    _ = 0 + ε := by rw [zero_add]; exact div_mul_cancel₀ _ positive.ne'

end Density

/-- Restrict to the parameter domain of a common patch. -/
def Chart.restrict (C : Chart S) (V : Set (Parameter n)) (op : IsOpen V)
    (sub : V ⊆ C.domain) : Chart S where
  domain := V
  openDomain := op
  point := C.point
  smooth := C.smooth.mono sub
  surface := C.surface.mono_left sub
  inverse := C.inverse
  left := fun _ h => C.left (sub h)
  patch := by
    intro y hy
    have near := (C.inverseSmooth y (sub hy)).continuousAt.preimage_mem_nhds
      (op.mem_nhds (show C.inverse (C.point y) ∈ V by rwa [C.left (sub hy)]))
    filter_upwards [near,C.patch y (sub hy)] with p hp h using fun onS => ⟨hp,(h onS).2⟩
  inverseSmooth := fun _ hy => C.inverseSmooth _ (sub hy)

namespace Density

variable {D : Chart S} (T : Density C) (R : Density D)

def restrict (V : Set (Parameter n)) (op : IsOpen V) (sub : V ⊆ C.domain)
    (supported : T.K ⊆ V) : Density (C.restrict V op sub) :=
  ⟨T.a,T.b,T.smoothA,T.smoothB,T.K,T.compact,supported,T.outside,
    fun y hy => T.antiholomorphic y (sub hy)⟩

/-- On an overlap the coordinate map is obtained from the two charts.
The same vector density may be paired in either parametrization. -/
theorem overlap {V W : Set (Parameter n)} (openV : IsOpen V) (openW : IsOpen W)
    (subV : V ⊆ C.domain) (subW : W ⊆ D.domain)
    (supportT : T.K ⊆ V) (supportR : R.K ⊆ W) (same : C.point '' V = D.point '' W)
    (continuous : ContinuousOn u S)
    (realPart : ∀ y ∈ V, let σ := D.inverse ∘ C.point;
      fderiv ℝ σ y (T.a y) = |(fderiv ℝ σ y).det| • R.a (σ y))
    (imaginaryPart : ∀ y ∈ V, let σ := D.inverse ∘ C.point;
      fderiv ℝ σ y (T.b y) = |(fderiv ℝ σ y).det| • R.b (σ y)) :
    T.weakDerivative u = R.weakDerivative u := by
  let σ := D.inverse ∘ C.point
  have transition (y) (hy : y ∈ V) : σ y ∈ W ∧ C.point y = D.point (σ y) := by
    have belongs : C.point y ∈ D.point '' W := by rw [← same]; exact mem_image_of_mem _ hy
    obtain ⟨z,hz,eq⟩ := belongs
    have inverse : σ y = z := by
      change D.inverse (C.point y) = z
      rw [← eq,D.left (subW hz)]
    rw [inverse]
    exact ⟨hz,eq.symm⟩
  have bij : BijOn σ V W := by
    refine ⟨fun y hy => (transition y hy).1,?_,?_⟩
    · intro x hx y hy eq
      exact C.left.injOn (subV hx) (subV hy) (by rw [(transition x hx).2,(transition y hy).2,eq])
    · intro z hz
      have belongs : D.point z ∈ C.point '' V := by rw [same]; exact mem_image_of_mem _ hz
      obtain ⟨y,hy,eq⟩ := belongs
      exact ⟨y,hy,by rw [show σ y = D.inverse (C.point y) from rfl,eq,D.left (subW hz)]⟩
  have d (y) (hy : y ∈ V) : DifferentiableAt ℝ σ y := by
    have smooth : ContDiffAt ℝ ∞ D.inverse (C.point y) := by
      rw [(transition y hy).2]
      exact D.inverseSmooth _ (subW (transition y hy).1)
    exact (smooth.differentiableAt (by simp)).comp y (C.differentiable (subV hy))
  exact (T.restrict V openV subV supportT).changeOfChart
    (R.restrict W openW subW supportR) (σ := σ)
    ⟨bij,fun y hy => (transition y hy).2,d,realPart,imaginaryPart⟩ continuous

end Density

end CRTest

/-- Distributional CR equations for continuous traces, Remark 3.2.4, p. 111. -/
def distributionalCR (S : Set (Space n)) (u : Space n → ℂ) :=
  Hypersurface ∞ S ∧ ContinuousOn u S ∧
    ∀ (C : CRTest.Chart S) (T : CRTest.Density C), T.weakDerivative u = 0

abbrev ContinuousCR := @distributionalCR

lemma classical_to_distributional (smooth : OnceDifferentiableCR S u) :
    distributionalCR S u := by
  refine ⟨smooth.1,?_,fun C T => C.classical T smooth⟩
  intro p hp
  obtain ⟨F,⟨⟨V,hV,_,regular⟩,same⟩,_⟩ := smooth.2 p hp
  apply (regular.continuousOn.continuousAt hV).continuousWithinAt.congr_of_eventuallyEq
  · filter_upwards [same.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with x hx hx'
    exact (hx hx').symm
  · exact (same.self_of_nhds hp).symm

namespace CRTest

-- Use the tangent plane as coordinates, projecting along a transverse
-- vector. The inverse of this projection is the implicit level graph.
lemma chartAt {p : Space n} {r : Space n → ℝ} (level : DefiningFunction ∞ S p r) :
    ∃ C : Chart S, 0 ∈ C.domain ∧ C.point 0 = p := by
  obtain ⟨N,normal,_,_⟩ := (p064_l103 level).2.2.2
  let L := fderiv ℝ r p
  let H := TangentKernel r p
  have dim : Module.finrank ℝ (Parameter n) = Module.finrank ℝ H := by
    have d := p055_l84 (local_data level).2.1
    have size : Module.finrank ℝ (Space n) = n*2 := by
      rw [Module.finrank_pi_fintype]
      simp [Complex.finrank_real_complex]
    rw [size] at d
    rw [Module.finrank_pi,Fintype.card_fin]
    change 2*n - 1 = Module.finrank ℝ (definition_2_2_3 r p)
    omega
  let coords : Parameter n ≃L[ℝ] H := ContinuousLinearEquiv.ofFinrankEq dim
  let proj := ContinuousLinearMap.id ℝ (Space n) - L.smulRight N
  have projection (x : Space n) : proj x ∈ H := by
    change L (x - L x • N) = 0
    simp [L,normal]
  let π := proj.codRestrict H projection
  let inverse (q : Space n) := coords.symm (π (q-p))
  let A (y : Parameter n) := p + (coords y : Space n)
  have smoothA : ContDiff ℝ ∞ A :=
    contDiff_const.add (H.subtypeL.contDiff.comp coords.contDiff)
  have smoothInverse : ContDiff ℝ ∞ inverse :=
    coords.symm.contDiff.comp (π.contDiff.comp (contDiff_id.sub contDiff_const))
  have projEq (q : Space n) : A (inverse q) = q - L (q-p) • N := by
    unfold A inverse
    rw [ContinuousLinearEquiv.apply_symm_apply]
    change p + (q - p - L (q-p) • N) = _
    abel
  have recover (y : Parameter n) (t : ℝ) : inverse (A y + t • N) = y := by
    unfold inverse
    apply coords.injective
    rw [ContinuousLinearEquiv.apply_symm_apply]
    apply Subtype.ext
    change A y + t • N - p - L (A y + t • N - p) • N = _
    have horizontal : L (coords y) = 0 := (coords y).property
    rw [show A y + t • N - p = (coords y : Space n) + t • N by unfold A; abel,
      map_add,horizontal,map_smul,show L N = 1 from normal]
    simp
  obtain ⟨B,bp,smoothB,graph⟩ := implicitLevelChart level N normal
  let point := B ∘ A
  have center : A 0 = p := by simp [A]
  have base : point 0 = p := by simp [point,center,bp]
  have nearby : Tendsto A (𝓝 0) (𝓝 p) := by simpa only [center] using smoothA.continuous.tendsto 0
  have chartNear : ∀ᶠ y in 𝓝 0, ContDiffAt ℝ ∞ point y ∧ point y ∈ S ∧ inverse (point y) = y := by
    filter_upwards [nearby.eventually smoothB,nearby.eventually graph] with y sm g
    have horizontal : L (coords y) = 0 := (coords y).property
    have fix : A y - fderiv ℝ r p (A y - p) • N = A y := by
      change A y - L (A y - p) • N = A y
      simp [A,horizontal]
    rw [fix] at g
    obtain ⟨_,onS,t,move⟩ := g
    refine ⟨sm.comp y smoothA.contDiffAt,onS,?_⟩
    rw [show point y = A y + t • N from move,recover]
  have rightNear : ∀ᶠ q in 𝓝 p, q ∈ S → point (inverse q) = q := by
    filter_upwards [graph,(local_data level).2.2.2] with q g eq hq
    have id := g.1
    rw [eq.mp hq,zero_smul,add_zero] at id
    rw [show point (inverse q) = B (A (inverse q)) from rfl,projEq]
    exact id
  have nearPoint : Tendsto point (𝓝 0) (𝓝 p) := by
    simpa only [base] using chartNear.self_of_nhds.1.continuousAt.tendsto
  obtain ⟨D,hD,openD,origin⟩ := _root_.mem_nhds_iff.mp
    (chartNear.and (nearPoint.eventually rightNear.eventually_nhds))
  have left : LeftInvOn inverse point D := fun _ hy => (hD hy).1.2.2
  have patch (y) (hy : y ∈ D) : ∀ᶠ q in 𝓝 (point y), q ∈ S →
      inverse q ∈ D ∧ point (inverse q) = q := by
    have near := smoothInverse.continuous.continuousAt.preimage_mem_nhds
      (openD.mem_nhds (show inverse (point y) ∈ D by rwa [left hy]))
    filter_upwards [near,(hD hy).2] with q hq e using fun mem => ⟨hq,e mem⟩
  exact ⟨⟨D,openD,point,fun _ hy => (hD hy).1.1.contDiffWithinAt,
    fun _ hy => (hD hy).1.2.1,inverse,left,patch,fun _ _ => smoothInverse.contDiffAt⟩,origin,base⟩

variable {C : Chart S}

-- Differentiate the right inverse only along the surface. An ambient
-- derivative of the identity off the graph would give a false conclusion.
lemma Chart.recoverTangent (C : Chart S) {y : Parameter n} (hy : y ∈ C.domain)
    {r : Space n → ℝ} (level : DefiningFunction ∞ S (C.point y) r) {v : Space n}
    (tangent : fderiv ℝ r (C.point y) v = 0) :
    fderiv ℝ C.point y (fderiv ℝ C.inverse (C.point y) v) = v := by
  obtain ⟨γ,center,velocity,within⟩ := curve_in_level level (v := v) tangent
  have inverseDiff := (C.inverseSmooth y hy).differentiableAt (by simp)
  have dinv : HasFDerivAt C.inverse (fderiv ℝ C.inverse (C.point y)) (γ 0) := by
    rw [center]; exact inverseDiff.hasFDerivAt
  have dchart : HasFDerivAt C.point (fderiv ℝ C.point y) ((C.inverse ∘ γ) 0) := by
    rw [comp_apply,center,C.left hy]; exact (C.differentiable hy).hasFDerivAt
  have id : C.point ∘ (C.inverse ∘ γ) =ᶠ[𝓝 0] γ := by
    filter_upwards [within,velocity.continuousAt.eventually (center.symm ▸ C.patch y hy)]
      with t ht eq using (eq ht).2
  exact (dchart.comp_hasDerivAt 0 (dinv.comp_hasDerivAt 0 velocity)).unique
    (velocity.congr_of_eventuallyEq id)

-- Given a complex tangent vector v at p, cancel its normal components
-- at nearby points using the fixed transverse vector N from p. 64.
private lemma extendVector {p v : Space n} {r : Space n → ℝ}
    (level : DefiningFunction ∞ S p r) (tangent : v ∈ ComplexTangent r p) :
    ∃ (V : Set (Space n)) (X : Space n → Space n), IsOpen V ∧ p ∈ V ∧
      ContDiffOn ℝ ∞ X V ∧ X p = v ∧
      ∀ q ∈ V, q ∈ S → DefiningFunction ∞ S q r ∧ X q ∈ ComplexTangent r q := by
  obtain ⟨N,normal,rotated,_⟩ := (p064_l103 level).2.2.2
  obtain ⟨_,V,hV,op,smooth,regular⟩ := level
  let D := fderiv ℝ r
  let X (q : Space n) := D q N • v - D q (I • N) • I • v -
    D q v • N + D q (I • v) • I • N
  have coeff (w : Space n) : ContDiffOn ℝ ∞ (fun q => D q w) V :=
    (smooth.fderiv_of_isOpen op (by simp)).clm_apply contDiffOn_const
  refine ⟨V,X,op,mem_of_mem_nhds hV,?_,?_,?_⟩
  · exact ((((coeff N).smul contDiffOn_const).sub
      ((coeff (I • N)).smul contDiffOn_const)).sub
        ((coeff v).smul contDiffOn_const)).add ((coeff (I • v)).smul contDiffOn_const)
  · simp [X,D,normal,rotated,tangent.1,tangent.2]
  · intro q hq hs
    refine ⟨⟨hs,V,op.mem_nhds hq,op,smooth,regular⟩,?_,?_⟩
    · simp only [X,D,map_add,map_sub,map_smul,smul_eq_mul]
      ring
    · have rotate (a : ℝ) (w : Space n) : I • a • w = a • I • w := smul_comm _ _ _
      simp only [X,D,smul_add,smul_sub,rotate,J_sq,map_add,map_sub,map_smul,map_neg,smul_eq_mul]
      ring

-- Express the field and its rotation in one real coordinate chart.
private lemma localPair {y : Parameter n} (hy : y ∈ C.domain) {r : Space n → ℝ}
    (level : DefiningFunction ∞ S (C.point y) r) {v : Space n}
    (tangent : v ∈ ComplexTangent r (C.point y)) :
    ∃ (V : Set (Parameter n)) (a b : Parameter n → Parameter n),
      IsOpen V ∧ y ∈ V ∧ V ⊆ C.domain ∧ ContDiffOn ℝ ∞ a V ∧ ContDiffOn ℝ ∞ b V ∧
      fderiv ℝ C.point y (a y) = v ∧
      ∀ z ∈ V, fderiv ℝ C.point z (b z) = I • fderiv ℝ C.point z (a z) := by
  obtain ⟨U,X,openU,center,smoothX,atCenter,along⟩ := extendVector level tangent
  let V := C.domain ∩ C.point ⁻¹' U
  have openV : IsOpen V := by
    apply isOpen_iff_mem_nhds.mpr
    rintro z ⟨hz,hx⟩
    exact inter_mem (C.openDomain.mem_nhds hz)
      ((C.differentiable hz).continuousAt.preimage_mem_nhds (openU.mem_nhds hx))
  let P (z : Parameter n) := fderiv ℝ C.inverse (C.point z)
  have smoothP : ContDiffOn ℝ ∞ P V := by
    intro z hz
    exact (((C.inverseSmooth z hz.1).fderiv_right (m := ∞) (by simp)).comp z
      (C.smooth.contDiffAt (C.openDomain.mem_nhds hz.1))).contDiffWithinAt
  have field : ContDiffOn ℝ ∞ (X ∘ C.point) V :=
    smoothX.comp (C.smooth.mono inter_subset_left) (fun _ hz => hz.2)
  refine ⟨V,fun z => P z (X (C.point z)),fun z => P z (I • X (C.point z)),
    openV,⟨hy,center⟩,inter_subset_left,smoothP.clm_apply field,
    smoothP.clm_apply ((contDiffOn_const (c := I)).smul field),?_,?_⟩
  · change fderiv ℝ C.point y (P y (X (C.point y))) = v
    rw [atCenter]
    exact C.recoverTangent hy level tangent.1
  · intro z hz
    obtain ⟨definer,inPlane⟩ := along _ hz.2 (C.surface hz.1)
    unfold P
    rw [C.recoverTangent hz.1 definer inPlane.2,C.recoverTangent hz.1 definer inPlane.1]

-- Multiplying both real coordinate fields by a scalar test function
-- supported strictly inside V produces a smooth test density on the chart.
private lemma supportedField {a : Parameter n → Parameter n} {V : Set (Parameter n)}
    (openV : IsOpen V) (smooth : ContDiffOn ℝ ∞ a V) {φ : Parameter n → ℝ}
    (test : ContDiff ℝ ∞ φ) (inside : tsupport φ ⊆ V) :
    ContDiff ℝ ∞ (fun y => φ y • a y) := by
  apply contDiff_iff_contDiffAt.mpr
  intro y
  by_cases hy : y ∈ V
  · exact test.contDiffAt.smul (smooth.contDiffAt (openV.mem_nhds hy))
  · apply (contDiffAt_const (c := (0 : Parameter n))).congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp
      (show y ∉ tsupport φ from fun h => hy (inside h))] with z hz
    change φ z = 0 at hz
    simp [hz]

private lemma testField (C : Chart S) (weak : distributionalCR S u)
    (smooth : ContDiffOn ℝ 1 (u ∘ C.point) C.domain)
    {V : Set (Parameter n)} (openV : IsOpen V) (sub : V ⊆ C.domain)
    {a b : Parameter n → Parameter n}
    (smoothA : ContDiffOn ℝ ∞ a V) (smoothB : ContDiffOn ℝ ∞ b V)
    (anti : ∀ z ∈ V, fderiv ℝ C.point z (b z) = I • fderiv ℝ C.point z (a z)) :
    ∀ y ∈ V, fderiv ℝ (u ∘ C.point) y (a y) + I * fderiv ℝ (u ∘ C.point) y (b y) = 0 := by
  let D := fderiv ℝ (u ∘ C.point)
  let G (y : Parameter n) := D y (a y) + I * D y (b y)
  have d : ContinuousOn D V :=
    (smooth.continuousOn_fderiv_of_isOpen C.openDomain le_rfl).mono sub
  have continuous : ContinuousOn G V :=
    (d.clm_apply smoothA.continuousOn).add (continuousOn_const.mul (d.clm_apply smoothB.continuousOn))
  have zero : ∀ᵐ y ∂volume, y ∈ V → G y = 0 := by
    apply openV.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (continuous.locallyIntegrableOn openV.measurableSet)
    intro φ test compact inside
    have rotated (y) (_ : y ∈ C.domain) :
        fderiv ℝ C.point y (φ y • b y) = I • fderiv ℝ C.point y (φ y • a y) := by
      by_cases hy : y ∈ V
      · rw [map_smul,map_smul,anti y hy,smul_comm I (φ y)]
      · have vanish := image_eq_zero_of_notMem_tsupport (show y ∉ tsupport φ from
          fun h => hy (inside h))
        simp [vanish]
    let T : Density C := ⟨fun y => φ y • a y,fun y => φ y • b y,
      supportedField openV smoothA test inside,supportedField openV smoothB test inside,
      tsupport φ,compact,inside.trans sub,
      fun _ hy => by simp [image_eq_zero_of_notMem_tsupport hy],rotated⟩
    have identity (y : Parameter n) : φ y • G y = T.action (u ∘ C.point) y := by
      change φ y • (D y (a y) + I * D y (b y)) =
        D y (φ y • a y) + I * D y (φ y • b y)
      rw [map_smul,map_smul]
      simp only [Complex.real_smul]
      ring
    simp_rw [identity]
    rw [← T.byParts smooth]
    exact weak.2.2 _ T
  have ae : G =ᵐ[volume.restrict V] (fun _ => 0) := (ae_restrict_iff' openV.measurableSet).mpr zero
  exact fun _ hy => Measure.eqOn_open_of_ae_eq ae openV continuous continuousOn_const hy

lemma pointwise {C : Chart S} {y : Parameter n} (hy : y ∈ C.domain)
    (weak : distributionalCR S u) (regular : RegularOnSubset 1 S u)
    {F : Space n → ℂ} (trace : germTrace 1 S u (C.point y) F)
    {r : Space n → ℝ} (level : DefiningFunction ∞ S (C.point y) r)
    {v : Space n} (tangent : v ∈ ComplexTangent r (C.point y)) :
    p111_l11 F (C.point y) (v,I • v) = 0 := by
  obtain ⟨V,a,b,openV,center,sub,smoothA,smoothB,atCenter,anti⟩ := localPair hy level tangent
  have smooth : ContDiffOn ℝ 1 (u ∘ C.point) C.domain := by
    intro z hz
    obtain ⟨G,localTrace⟩ := regular _ (C.surface hz)
    exact (C.pullback hz localTrace).1.contDiffWithinAt
  have result := testField C weak smooth openV sub smoothA smoothB anti y center
  rw [(C.pullback hy trace).2,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
    anti y center,atCenter] at result
  exact result

end CRTest

lemma distributionalCR_iff_pointwise (regular : RegularOnSubset 1 S u) :
    distributionalCR S u ↔ OnceDifferentiableCR S u := by
  refine ⟨fun weak => ⟨weak.1,?_⟩,classical_to_distributional⟩
  intro p hp
  obtain ⟨F,trace⟩ := regular p hp
  refine ⟨F,trace,fun r level v tangent => ?_⟩
  obtain ⟨C,hy,center⟩ := CRTest.chartAt level
  subst p
  exact CRTest.pointwise hy weak regular trace level tangent

/-- Remark 3.2.4, p. 111. The distributional tangential derivative of a
continuous trace is independent of coordinates. When the trace is of class
C¹, the resulting weak equations are equivalent to the pointwise ones. -/
theorem p111_l22 (continuous : ContinuousOn u S) :
    (∀ (C D : CRTest.Chart S) (T : CRTest.Density C) (R : CRTest.Density D)
      (σ : CRTest.Parameter n → CRTest.Parameter n), T.Reparametrizes R σ →
        T.weakDerivative u = R.weakDerivative u) ∧
    (RegularOnSubset 1 S u → (ContinuousCR S u ↔ OnceDifferentiableCR S u)) :=
  ⟨fun _ _ T R _ change => T.changeOfChart R change continuous,distributionalCR_iff_pointwise⟩

abbrev WeakCRCompatibility := @p111_l22

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter03
