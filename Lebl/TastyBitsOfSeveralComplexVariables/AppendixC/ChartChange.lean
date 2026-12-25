import Lebl.TastyBitsOfSeveralComplexVariables.AppendixC.Integration
import Mathlib.MeasureTheory.Function.Jacobian

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.AppendixC
open Set Filter Function MeasureTheory
open scoped Topology ContDiff
variable {n k : ℕ} {M : Set (R n)}

namespace AtlasChange

variable (c d : Patch M k)

/-- The model regions have unique derivatives even on the face, since
each is convex with nonempty interior. -/
lemma modelUnique (model : Model k) : UniqueDiffOn ℝ model.region := by
  cases model with
  | full => exact uniqueDiffOn_univ
  | upper k =>
    apply uniqueDiffOn_convex
    · intro x hx y hy a b ha hb _
      exact add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)
    · exact ⟨fun _ => 1,mem_interior_iff_mem_nhds.mpr
        ((p217_l38 (k := k) (x := fun _ => 1) (show (0 : ℝ) ≤ 1 by norm_num)).mpr (show (1 : ℝ) ≠ 0 by norm_num))⟩
  | terminal =>
    apply uniqueDiffOn_convex
    · intro x hx y hy a b ha hb _
      exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha hx)
        (mul_nonpos_of_nonneg_of_nonpos hb hy)
    · refine ⟨fun _ => -1,mem_interior_iff_mem_nhds.mpr ?_⟩
      apply mem_of_superset ((isOpen_lt (continuous_apply (0 : Fin 1)) continuous_const).mem_nhds
        (show (fun _ : Fin 1 => (-1 : ℝ)) 0 < 0 by norm_num))
      exact fun x h => show x 0 ≤ 0 from le_of_lt h

lemma overlapWindow : Overlap c d = source c ∩ interior (c.φ ⁻¹' d.W) := by
  ext x
  constructor
  · intro hx
    exact ⟨hx.1,mem_interior_iff_mem_nhds.mpr
      ((c.smooth x hx.1).continuousAt.preimage_mem_nhds (d.openW.mem_nhds hx.2.2))⟩
  rintro ⟨hs,hw⟩
  exact ⟨hs,(c.into hs).1,show x ∈ c.φ ⁻¹' d.W from interior_subset hw⟩

lemma measurableOverlap : MeasurableSet (Overlap c d) := by
  rw [overlapWindow]
  exact (source_measurable c).inter isOpen_interior.measurableSet

lemma uniqueOverlap : UniqueDiffOn ℝ (Overlap c d) := by
  rw [overlapWindow,source,inter_comm c.V]
  intro x hx
  exact ((modelUnique c.model x hx.1.1).inter (c.openV.mem_nhds hx.1.2)).inter
    (isOpen_interior.mem_nhds hx.2)

lemma intoOverlap : MapsTo (Transition c d) (Overlap c d) (Overlap d c) := by
  intro x hx
  refine ⟨d.onto hx.2,?_⟩
  change d.φ (d.back (c.φ x)) ∈ M ∩ c.W
  rw [d.right hx.2]
  exact c.into hx.1

lemma inverseOverlap : LeftInvOn (Transition d c) (Transition c d) (Overlap c d) := by
  intro x hx
  change c.back (d.φ (d.back (c.φ x))) = x
  rw [d.right hx.2,c.left hx.1]

lemma imageOverlap : Transition c d '' Overlap c d = Overlap d c := by
  refine Subset.antisymm (intoOverlap c d).image_subset ?_
  exact fun _ hy => ⟨_,intoOverlap d c hy,inverseOverlap d c hy⟩

/-- Differentiate the identity between the two parametrizations on
the overlap. Uniqueness promotes the resulting equality there to
an equality of linear maps on the full parameter space. -/
lemma chartDerivative {x} (hx : x ∈ Overlap c d) :
    fderiv ℝ c.φ x = (fderiv ℝ d.φ (Transition c d x)).comp
      (fderivWithin ℝ (Transition c d) (Overlap c d) x) := by
  have left := ((c.smooth x hx.1).differentiableAt (by simp)).hasFDerivAt
  have right := ((d.smooth _ (intoOverlap c d hx).1).differentiableAt
    (by simp)).hasFDerivAt
  have change := ((p218_l35 c d x hx).differentiableWithinAt
    (by simp)).hasFDerivWithinAt
  have equal : EqOn c.φ (d.φ ∘ Transition c d) (Overlap c d) :=
    fun _ hy => (d.right hy.2).symm
  exact (uniqueOverlap c d x hx).eq left.hasFDerivWithinAt
    ((right.comp_hasFDerivWithinAt x change).congr equal (equal hx))

/-- Selecting rows amounts to composing with the coordinate projection. -/
lemma minorDeterminant (φ : R k → R n) (I : Fin k → Fin n) (t : R k) :
    Minor φ I t = LinearMap.det
      ((LinearMap.funLeft ℝ ℝ I).comp (fderiv ℝ φ t).toLinearMap) := by
  rw [← LinearMap.det_toMatrix']
  rfl

lemma minorChange (I : Fin k → Fin n) {x} (hx : x ∈ Overlap c d) :
    Minor c.φ I x = Minor d.φ I (Transition c d x) *
      LinearMap.det (fderivWithin ℝ (Transition c d) (Overlap c d) x).toLinearMap := by
  rw [minorDeterminant,minorDeterminant,chartDerivative c d hx,
    ContinuousLinearMap.toLinearMap_comp,← LinearMap.comp_assoc,LinearMap.det_comp]

/-- The overlap of two chart images has the same integral in either
parametrization. The positive determinant is the required Jacobian. -/
lemma overlapIntegral (compatible : positive c d) (g : Index n k → R n → ℂ) (S : Index n k) :
    ∫ x in Overlap c d, density c.φ g S x = ∫ y in Overlap d c, density d.φ g S y := by
  let D := fderivWithin ℝ (Transition c d) (Overlap c d)
  have derivative : ∀ x ∈ Overlap c d, HasFDerivWithinAt (Transition c d) (D x)
      (Overlap c d) x := fun x hx =>
    ((p218_l35 c d x hx).differentiableWithinAt (by simp)).hasFDerivWithinAt
  rw [← imageOverlap c d,integral_image_eq_integral_abs_det_fderiv_smul volume
    (measurableOverlap c d) derivative (inverseOverlap c d).injOn]
  apply setIntegral_congr_fun (measurableOverlap c d)
  intro x hx
  have sign : 0 < (D x).det := compatible x hx
  have eq : d.φ (Transition c d x) = c.φ x := d.right hx.2
  simp only [density,eq,minorChange c d _ hx,abs_of_pos sign,Complex.real_smul,
    Complex.ofReal_mul]
  change _ = Complex.ofReal (LinearMap.det (D x).toLinearMap) * _
  unfold D
  ring

lemma restrictToOverlap {g : Index n k → R n → ℂ} (S : Index n k)
    (supported : ∀ p ∈ M, g S p ≠ 0 → p ∈ d.W) :
    ∫ x in source c, density c.φ g S x = ∫ x in Overlap c d, density c.φ g S x := by
  apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (source_measurable c)
    (show Overlap c d ⊆ source c from inter_subset_left)
  intro x hx
  have point := (c.into hx.1).1
  have zero : g S (c.φ x) = 0 := by
    by_contra nonzero
    exact hx.2 ⟨hx.1,point,supported (c.φ x) point nonzero⟩
  simp [density,zero]

lemma commonSupport (compatible : positive c d) {g : Index n k → R n → ℂ}
    (S : Index n k) (first : ∀ p ∈ M, g S p ≠ 0 → p ∈ c.W)
    (second : ∀ p ∈ M, g S p ≠ 0 → p ∈ d.W) :
    ∫ x in source c, density c.φ g S x = ∫ y in source d, density d.φ g S y := by
  rw [restrictToOverlap c d S second,restrictToOverlap d c S first,
    overlapIntegral c d compatible]

end AtlasChange

/-- Page 218, single-chart case of independence. On overlaps the chain
rule gives one common determinant factor for all coordinate minors.
It is positive by the orientation, even along the boundary. -/
theorem p218_l37_single {a : Orientation M k} {c d : Patch M k}
    {g : Index n k → R n → ℂ} {z w : ℂ}
    (first : HasSinglePatchIntegral a c g z) (second : HasSinglePatchIntegral a d g w) :
    z = w := by
  obtain ⟨hc,_,supportC,_,rfl⟩ := first
  obtain ⟨hd,_,supportD,_,rfl⟩ := second
  refine Finset.sum_congr rfl fun S _ => ?_
  apply AtlasChange.commonSupport c d (a.compatible c hc d hd) S
  · intro p hp nz
    exact supportC S (show (⟨p,hp⟩ : M) ∈ tsupport (fun q : M => g S q) from
      subset_tsupport _ nz)
  · intro p hp nz
    exact supportD S (show (⟨p,hp⟩ : M) ∈ tsupport (fun q : M => g S q) from
      subset_tsupport _ nz)

abbrev SingleChartIndependence := @p218_l37_single

end Lebl.TastyBitsOfSeveralComplexVariables.AppendixC
