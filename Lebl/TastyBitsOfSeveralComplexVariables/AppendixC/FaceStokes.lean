import Lebl.TastyBitsOfSeveralComplexVariables.AppendixC.Intrinsic
import Lebl.TastyBitsOfSeveralComplexVariables.AppendixC.HalfSpace
import Lebl.TastyBitsOfSeveralComplexVariables.AppendixC.ReflectionSeries

/-!
## Theorem C.6 in one chart, p. 224

Lebl illustrates Stokes' theorem by treating one coordinate at a
time. This supplied chart argument uses the same omitted-coordinate
calculation. Project the intrinsic form onto each ordered list of
coordinate directions with one omitted. The compact support in the
chart image pulls back to a compact subset of the parameter window.

For a boundary chart we first extend the coefficients across the
face and cut off the extension. Relative derivatives of the original
form agree with the resulting ordinary derivatives. This allows the
full-space and half-space identities of `HalfSpace` to be used
without a global extension assumption. In a terminal curve chart,
subtract the positive ray contribution from the full line integral.
-/

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.AppendixC
open Set Function MeasureTheory Filter Intrinsic
open scoped ContDiff Topology
namespace FaceStokes
variable {n k : ℕ} {M : Set (R n)}

def axes (m : ℕ) (i : Fin m) : R m := Pi.single i 1

/-- Evaluate the chart component of the differential on the ordered axes. -/
def interiorDensity (w : forms M (k + 1) k) (c : Patch M (k + 1)) (x : R (k + 1)) : ℂ :=
  (Intrinsic.differential M (k + 1) k w).val c x (axes (k + 1))

/-- Restriction to the face, before the outward-first sign is applied. -/
def faceDensity (w : forms M (k + 1) k) (c : Patch M (k + 1)) (y : R k) : ℂ :=
  w.val c (plane k y) (plane k ∘ axes k)

lemma remLast : (Fin.last k).removeNth (axes (k + 1)) = plane k ∘ axes k := by
  funext i
  change axes (k + 1) ((Fin.last k).succAbove i) = (Fin.last k).insertNth 0 (axes k i)
  funext j
  refine (Fin.last k).succAboveCases ?_ (fun l => ?_) j
  · simp [axes]
  · rw [Fin.insertNth_apply_succAbove]
    simp [axes, Pi.single_apply]

lemma plane_mem (model : Model (k + 1)) (y : R k) : plane k y ∈ model.region := by
  cases model with
  | full => exact mem_univ _
  | upper => simp [Model.region, Upper, p216_l27, plane]
  | terminal =>
    change plane 0 y (Fin.last 0) ≤ 0
    simp [plane]

lemma sideClosed {m : ℕ} (model : Model m) : IsClosed model.region := by
  cases model with
  | full => exact isClosed_univ
  | upper l => exact isClosed_le continuous_const (continuous_apply (Fin.last l))
  | terminal => exact isClosed_le (continuous_apply 0) continuous_const

/-- A smooth extension of a coefficient on a closed half-space can be cut
off in the ambient variables without changing it anywhere on that side. -/
lemma halfExtension {m : ℕ} {f : R m → ℂ} (h : R m →L[ℝ] ℝ) (axis : R m) (unit : h axis = 1)
    (smooth : ContDiffOn ℝ ∞ f (Reflection.positive h)) (compact : HasCompactSupport f) :
    ∃ g : R m → ℂ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ EqOn g f (Reflection.positive h) := by
  have closed : IsClosed (Reflection.positive h) := isClosed_le continuous_const h.continuous
  have support : IsCompact (tsupport f) := compact
  have bounded (m : ℕ) : ∃ C, ∀ x ∈ Reflection.positive h,
      ‖iteratedFDerivWithin ℝ m f (Reflection.positive h) x‖ ≤ C := by
    have order : (m : ℕ∞ω) ≤ ∞ := (WithTop.coe_lt_coe.mpr (ENat.coe_lt_top m)).le
    have continuous := smooth.continuousOn_iteratedFDerivWithin order
      (Reflection.uniquePositive h axis unit)
    obtain ⟨C, bound⟩ := (support.inter_right closed).exists_bound_of_continuousOn
      (continuous.mono inter_subset_right)
    refine ⟨max C 0, ?_⟩
    intro x hx
    by_cases active : x ∈ tsupport f
    · exact (bound x ⟨active, hx⟩).trans (le_max_left _ _)
    have vanish := (notMem_tsupport_iff_eventuallyEq.mp active).filter_mono
      (nhdsWithin_le_nhds (s := Reflection.positive h))
    rw [vanish.iteratedFDerivWithin_eq (vanish.eq_of_nhdsWithin hx) m,
      iteratedFDerivWithin_zero, Pi.zero_apply, norm_zero]
    exact le_max_right _ _
  obtain ⟨g, regular, same⟩ := Reflection.boundedExtension h axis unit smooth bounded
  obtain ⟨r, sub⟩ := support.isBounded.subset_ball 0
  let cutoff : ContDiffBump (0 : R m) := ⟨max r 1, max r 1 + 1,
    lt_of_lt_of_le zero_lt_one (le_max_right _ _), by linarith⟩
  refine ⟨(cutoff : R m → ℝ) • g, cutoff.contDiff.smul regular,
    cutoff.hasCompactSupport.smul_right, ?_⟩
  intro x hx
  change cutoff x • g x = f x
  rw [same hx]
  by_cases zero : f x = 0
  · rw [zero, smul_zero]
  have inside := sub (subset_tsupport f zero)
  rw [cutoff.one_of_mem_closedBall
    (Metric.mem_closedBall.mpr ((Metric.mem_ball.mp inside).le.trans (le_max_left _ _))), one_smul]

lemma compactExtension {m : ℕ} (model : Model m) {f : R m → ℂ}
    (smooth : ContDiffOn ℝ ∞ f model.region) (compact : HasCompactSupport f) :
    ∃ g : R m → ℂ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ EqOn g f model.region := by
  cases model with
  | full => exact ⟨f, contDiffOn_univ.mp smooth, compact, fun _ _ => rfl⟩
  | upper l =>
    let h : R (l + 1) →L[ℝ] ℝ := ContinuousLinearMap.proj (Fin.last l)
    exact halfExtension h (fun _ => 1) rfl smooth compact
  | terminal =>
    let h : R 1 →L[ℝ] ℝ := -ContinuousLinearMap.proj 0
    have ray : Model.terminal.region = Reflection.positive h := by
      ext y
      exact (neg_nonneg (a := y 0)).symm
    rw [ray] at smooth ⊢
    exact halfExtension h (fun _ => -1) (neg_neg _) smooth compact

variable (w : forms M (k + 1) k) (c : Patch M (k + 1))

def omitted (i : Fin (k + 1)) (x : R (k + 1)) : ℂ :=
  w.val c x (i.removeNth (axes (k + 1)))

lemma coefficientExtensions
    (compact : HasCompactSupport (w.val c)) (inside : tsupport (w.val c) ⊆ source c)
    (i : Fin (k + 1)) :
    ∃ f : R (k + 1) → ℂ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
      EqOn f (omitted w c i) c.model.region := by
  let evaluate := ContinuousAlternatingMap.apply ℝ (R (k + 1)) ℂ (i.removeNth (axes (k + 1)))
  have regular : ContDiffOn ℝ ∞ (w.val c) c.model.region := by
    intro x hx
    by_cases active : x ∈ tsupport (w.val c)
    · have member := inside active
      apply (smoothComponent w c x member).mono_of_mem_nhdsWithin
      rw [source]
      exact inter_mem (mem_nhdsWithin_of_mem_nhds (c.openV.mem_nhds member.1)) self_mem_nhdsWithin
    · have zero := (notMem_tsupport_iff_eventuallyEq.mp active).filter_mono
        (nhdsWithin_le_nhds (s := c.model.region))
      exact (contDiffWithinAt_const (c := (0 : Fiber (k + 1) k))).congr_of_eventuallyEq_of_mem zero hx
  apply compactExtension c.model
  · exact evaluate.contDiff.comp_contDiffOn regular
  · exact compact.comp_left (map_zero evaluate)

lemma planeClosed (k : ℕ) : Topology.IsClosedEmbedding (plane k) := by
  have injective : Injective (plane k) :=
    (show LeftInverse (dropLast k) (plane k) from drop_plane).injective
  exact LinearMap.isClosedEmbedding_of_injective (f := (plane k).toLinearMap)
    (LinearMap.ker_eq_bot.mpr injective)

/-- Expand the alternating derivative on the axes. Outside the chart
window every extended coefficient vanishes locally within the model,
so all the relative derivatives vanish as well. -/
lemma interiorFormula {f : Fin (k + 1) → R (k + 1) → ℂ}
    (inside : tsupport (w.val c) ⊆ source c)
    (smooth : ∀ i, ContDiff ℝ ∞ (f i)) (same : ∀ i, EqOn (f i) (omitted w c i) c.model.region)
    {x : R (k + 1)} (hx : x ∈ c.model.region) :
    interiorDensity w c x = ∑ i, parity i * pd i (f i) x := by
  by_cases point : x ∈ source c
  · have sub : source c ⊆ c.model.region := inter_subset_right
    change values w c x (axes (k + 1)) = _
    rw [onSource w c point, extDerivWithin_apply
      ((smoothComponent w c x point).differentiableWithinAt (by simp)) (uniqueSource c x point)]
    apply Finset.sum_congr rfl
    intro i _
    have changeSet := fderivWithin_congr' ((same i).mono sub) point (𝕜 := ℝ)
    have derivative := ((smooth i).differentiable (by simp) x).fderivWithin (uniqueSource c x point)
    change (-1 : ℤ)^i.val • fderivWithin ℝ (omitted w c i) (source c) x (axes (k + 1) i) = _
    rw [← changeSet, derivative, zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
    rfl
  · change values w c x (axes (k + 1)) = _
    rw [values, indicator_of_notMem point]
    change 0 = _
    symm
    apply Finset.sum_eq_zero
    intro i _
    have vanish := notMem_tsupport_iff_eventuallyEq.mp (mt (@inside x) point)
    have localZero : f i =ᶠ[𝓝[c.model.region] x] 0 := by
      filter_upwards [self_mem_nhdsWithin, vanish.filter_mono nhdsWithin_le_nhds] with y hy zero
      rw [same i hy, omitted, zero]
      rfl
    have derivative := (hasFDerivWithinAt_const (𝕜 := ℝ) (0 : ℂ) x c.model.region).congr_of_eventuallyEq
      localZero (localZero.eq_of_nhdsWithin hx)
    unfold pd
    rw [← ((smooth i).differentiable (by simp) x).fderivWithin (AtlasChange.modelUnique c.model x hx),
      derivative.fderivWithin (AtlasChange.modelUnique c.model x hx)]
    simp

/-- Moving the compact support through the continuous inverse gives
compact support in the parameter window, including its face. -/
lemma compactInParameters {K : Set (R n)} (compact : IsCompact K) (sub : K ⊆ M ∩ c.W)
    (localized : ∀ x ∈ source c, c.φ x ∉ K → w.val c x = 0) :
    HasCompactSupport (w.val c) ∧ tsupport (w.val c) ⊆ source c := by
  have image := compact.image_of_continuousOn (c.backCont.mono sub)
  have contains : support (w.val c) ⊆ c.back '' K := by
    intro x hx
    have member : x ∈ source c := by
      by_contra outside
      exact hx (w.property.2.1 c x outside)
    exact ⟨c.φ x, Classical.byContradiction fun outside => hx (localized x member outside), c.left member⟩
  refine ⟨HasCompactSupport.of_support_subset_isCompact image contains, ?_⟩
  exact (closure_minimal contains image.isClosed).trans ((image_mono sub).trans c.onto.image_subset)

lemma summandIntegrable {f : Fin (k + 1) → R (k + 1) → ℂ}
    (smooth : ∀ i, ContDiff ℝ ∞ (f i)) (compact : ∀ i, HasCompactSupport (f i))
    (i : Fin (k + 1)) : Integrable (fun x => parity i * pd i (f i) x) := by
  have derivative : Continuous (pd i (f i)) :=
    ((smooth i).continuous_fderiv (by simp)).clm_apply continuous_const
  exact (derivative.integrable_of_hasCompactSupport
    ((compact i).fderiv_apply ℝ (Pi.single i 1))).const_mul _

lemma interiorIntegrable {f : Fin (k + 1) → R (k + 1) → ℂ}
    (smooth : ∀ i, ContDiff ℝ ∞ (f i)) (compact : ∀ i, HasCompactSupport (f i)) :
    Integrable (fun x => ∑ i, parity i * pd i (f i) x) := by
  exact integrable_finsetSum _ (fun i _ => summandIntegrable smooth compact i)

/-- An interior patch contributes no face. At an upper face move the
last axis to the front and reverse it. At the terminal end of a curve
the outward direction is already positive. -/
def faceSign : {m : ℕ} → Model m → ℂ
  | _, .full _ => 0
  | _, .upper l => (-1 : ℂ)^(l + 1)
  | _, .terminal => 1

lemma fullCancellation {f : Fin (k + 1) → R (k + 1) → ℂ}
    (smooth : ∀ i, ContDiff ℝ ∞ (f i)) (compact : ∀ i, HasCompactSupport (f i)) :
    (∫ x, ∑ i, parity i * pd i (f i) x) = 0 := by
  rw [integral_finsetSum _ (fun i _ => summandIntegrable smooth compact i)]
  apply Finset.sum_eq_zero
  intro i _
  rw [integral_const_mul, p224_l03_interior i (f i) ((smooth i).of_le (by simp)) (compact i), mul_zero]

lemma negativeRay : Model.terminal.region =ᵐ[volume] (Upper 0)ᶜ := by
  have nonzero : ∀ᵐ x : R 1 ∂volume, x ≠ 0 := by
    rw [ae_iff]
    simp
  filter_upwards [nonzero] with x hx
  have coord : x 0 ≠ 0 := by
    intro zero
    apply hx
    funext i
    rw [Subsingleton.elim i (0 : Fin 1)]
    exact zero
  apply propext
  change x 0 ≤ 0 ↔ ¬0 ≤ x 0
  exact ⟨fun h => not_le.mpr (lt_of_le_of_ne h coord), fun h => (lt_of_not_ge h).le⟩

/-- All three models have the same formula once the boundary sign is
included. For the terminal ray its endpoint has measure zero. -/
lemma modelFormula (model : Model (k + 1)) {f : Fin (k + 1) → R (k + 1) → ℂ}
    (smooth : ∀ i, ContDiff ℝ ∞ (f i)) (compact : ∀ i, HasCompactSupport (f i)) :
    (∫ x in model.region, ∑ i, parity i * pd i (f i) x) =
      faceSign model * ∫ y, f (Fin.last k) (plane k y) := by
  cases model with
  | full => simp [Model.region, faceSign, fullCancellation smooth compact]
  | upper => exact (p224_l03_local f smooth compact).2
  | terminal =>
    have measurable : MeasurableSet (Upper 0) := (sideClosed (.upper 0)).measurableSet
    erw [setIntegral_congr_set negativeRay, setIntegral_compl measurable
      (interiorIntegrable smooth compact), fullCancellation smooth compact,
      (p224_l03_local f smooth compact).2]
    simp [faceSign]

/-- Keep the actual edge only. In a full chart there is no edge. -/
def faceDomain (c : Patch M (k + 1)) :=
  {y : R k | plane k y ∈ source c ∧ source c ∉ 𝓝 (plane k y)}

lemma wallOutside (model : Model (k + 1)) (y : R k) (nonzero : faceSign model ≠ 0) :
    model.region ∉ 𝓝 (plane k y) := by
  cases model with
  | full => exact (nonzero rfl).elim
  | upper =>
    have wall : plane k y ∈ Wall k := by simp [Wall, p216_l29, plane]
    exact fun openSide => (p217_l38 (plane_mem (.upper k) y)).mp openSide wall
  | terminal =>
    let z := plane 0 y
    have coord : z 0 = 0 := by
      change plane 0 y (Fin.last 0) = 0
      simp [plane]
    let ray (t : ℝ) : R 1 := fun _ => t
    have tends : Tendsto ray (𝓝[>] 0) (𝓝 z) := by
      have eq : ray 0 = z := by ext i; rw [Subsingleton.elim i (0 : Fin 1), coord]
      rw [← eq]
      exact (show Continuous ray from continuous_pi fun _ => continuous_id).continuousWithinAt
    intro near
    obtain ⟨t, ht, pos⟩ := ((tends.eventually near).and self_mem_nhdsWithin).exists
    exact (show t ≤ 0 from ht).not_gt pos

lemma actualFace (c : Patch M (k + 1)) (nonzero : faceSign c.model ≠ 0) :
    faceDomain c = plane k ⁻¹' source c := by
  ext y
  refine ⟨fun hy => hy.1, fun hy => ⟨hy, ?_⟩⟩
  exact fun near => wallOutside c.model y nonzero (mem_of_superset near inter_subset_right)

/-- The edge in parameter space is precisely the source of the
boundary parametrization constructed on p. 218. -/
lemma restrictedSource (c : Patch M (k + 1)) {x} (hx : x ∈ source c) (edge : source c ∉ 𝓝 x) :
    faceDomain c = source (p218_l04 c hx edge) := by
  ext y
  change (plane k y ∈ source c ∧ source c ∉ 𝓝 (plane k y)) ↔
    plane k y ∈ c.V ∧ y ∈ (univ : Set (R k))
  rw [edge_chart c hx edge]
  have wall : plane k y ∈ Wall k := by simp [Wall, p216_l29, plane]
  simp [wall]

end FaceStokes

open FaceStokes in
/-- Stokes' formula in a single chart for an intrinsic form
supported in a compact subset of the chart image. Both integrals are
absolutely convergent. The boundary coordinate order omits the last
axis and the outward-first convention contributes the displayed sign. -/
theorem p224_l03_patch {n k : ℕ} {M : Set (R n)}
    (w : forms M (k + 1) k) (c : Patch M (k + 1))
    {K : Set (R n)} (compact : IsCompact K) (sub : K ⊆ M ∩ c.W)
    (localized : ∀ x ∈ source c, c.φ x ∉ K → w.val c x = 0) :
    IntegrableOn (interiorDensity w c) (source c) ∧
    IntegrableOn (faceDensity w c) (faceDomain c) ∧
    (∫ x in source c, interiorDensity w c x) =
      faceSign c.model * ∫ y in faceDomain c, faceDensity w c y := by
  obtain ⟨small, inside⟩ := compactInParameters w c compact sub localized
  choose f smooth support same using coefficientExtensions w c small inside
  have side : source c ⊆ c.model.region := inter_subset_right
  have interior : EqOn (interiorDensity w c)
      (fun x => ∑ i, parity i * pd i (f i) x) c.model.region :=
    fun _ hx => interiorFormula w c inside smooth same hx
  have face : faceDensity w c = f (Fin.last k) ∘ plane k := by
    funext y
    rw [comp_apply, same _ (plane_mem c.model y), omitted, remLast]
    rfl
  refine ⟨(interiorIntegrable smooth support).integrableOn.congr_fun (interior.mono side).symm
    (source_measurable c), ?_, ?_⟩
  · rw [face]
    have regular := (smooth (Fin.last k)).continuous.comp (plane k).continuous
    exact (regular.integrable_of_hasCompactSupport
      ((support (Fin.last k)).comp_isClosedEmbedding (planeClosed k))).integrableOn
  have restrictInterior :
      (∫ x in c.model.region, interiorDensity w c x) = ∫ x in source c, interiorDensity w c x := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (sideClosed c.model).measurableSet side
    intro x hx
    change values w c x (axes (k + 1)) = 0
    rw [values, indicator_of_notMem hx.2]
    rfl
  rw [← restrictInterior, setIntegral_congr_fun (sideClosed c.model).measurableSet interior,
    modelFormula c.model smooth support]
  by_cases zero : faceSign c.model = 0
  · rw [zero, zero_mul, zero_mul]
  rw [actualFace c zero]
  have restrictFace : (∫ y, faceDensity w c y) = ∫ y in plane k ⁻¹' source c, faceDensity w c y := by
    rw [← setIntegral_univ]
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero MeasurableSet.univ (subset_univ _)
    intro y hy
    rw [faceDensity, w.property.2.1 c _ hy.2]
    rfl
  rw [← restrictFace, face]
  rfl

abbrev IntrinsicStokesInOneChart := @p224_l03_patch

end Lebl.TastyBitsOfSeveralComplexVariables.AppendixC
