import Lebl.TastyBitsOfSeveralComplexVariables.AppendixC.BoundaryTrace
import Lebl.TastyBitsOfSeveralComplexVariables.AppendixC.TopIntegral

/-!
## The induced integral in positive boundary dimension, pp. 218 and 224

The face coordinates have the inward direction last. Their order
can differ from a positive boundary chart. Change variables with
the sign prescribed by the outward-first convention of p. 218.
A second partition of unity on the boundary allows us to compare
the restricted pieces with arbitrary induced boundary charts.
-/

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.AppendixC
open Set Function MeasureTheory Filter Intrinsic FaceStokes AtlasChange
open scoped ContDiff Topology
variable {n k : ℕ} {M : Set (R n)}

namespace FaceStokes

lemma covered (a : Orientation M k) : EmbeddedWithBoundary M k := by
  intro p hp
  obtain ⟨c,_,w⟩ := a.covers p hp
  exact ⟨c,w⟩

/-- The boundary is relatively closed. In each chart its complement
corresponds to the interior of the source. -/
lemma compactBoundary (a : Orientation M k) (compact : IsCompact M) :
    IsCompact (Boundary M k) := by
  have sub : Boundary M k ⊆ M := fun _ hp => hp.1
  apply compact.of_isClosed_subset _ sub
  apply isClosed_of_closure_subset
  intro p hp
  have hm := closure_minimal sub compact.isClosed hp
  obtain ⟨c, hw⟩ := covered a p hm
  refine ⟨hm, c, hw, ?_⟩
  intro inside
  have near : ∀ᶠ x in 𝓝[M ∩ c.W] p, c.back x ∈ interior (source c) :=
    (c.backCont p ⟨hm,hw⟩).preimage_mem_nhdsWithin
      (isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr inside))
  rw [nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds (c.openW.mem_nhds hw))] at near
  haveI := mem_closure_iff_nhdsWithin_neBot.mp hp
  have hw' : ∀ᶠ x in 𝓝[Boundary M k] p, x ∈ c.W :=
    mem_nhdsWithin_of_mem_nhds (c.openW.mem_nhds hw)
  have member : ∀ᶠ x in 𝓝[Boundary M k] p, x ∈ Boundary M k := self_mem_nhdsWithin
  obtain ⟨x, hx, w, h⟩ := (member.and
    (hw'.and (near.filter_mono (nhdsWithin_mono p sub)))).exists
  have target : x ∈ M ∩ c.W := ⟨hx.1,w⟩
  exact (boundary_in_chart c (c.onto target)).mp (by rw [c.right target]; exact hx)
    (mem_interior_iff_mem_nhds.mp h)

/-- Changing from the restricted chart to an oriented boundary chart
turns the signed transition determinant into the positive Jacobian. -/
lemma signedChange {u : forms M k k} {c d : Patch M k}
    (hc : compactIn u c) (hd : compactIn u d)
    (pos : ∀ x ∈ Overlap c d, 0 < (-1 : ℝ)^(k + 1) * (transitionDerivative c d x).det) :
    (-1 : ℂ)^(k + 1) * patchValue c u = patchValue d u := by
  have derivative : ∀ x ∈ Overlap c d, HasFDerivWithinAt (Transition c d)
      (transitionDerivative c d x) (Overlap c d) x := fun x hx =>
    ((p218_l35 c d x hx).differentiableWithinAt (by simp)).hasFDerivWithinAt
  rw [overlapValue c hd, overlapValue d hc, ← imageOverlap c d,
    integral_image_eq_integral_abs_det_fderiv_smul volume
      (measurableOverlap c d) derivative (inverseOverlap c d).injOn,
    ← integral_const_mul]
  apply setIntegral_congr_fun (measurableOverlap c d)
  intro x hx
  have eq := abs_of_pos (pos x hx)
  rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul] at eq
  change (-1 : ℂ)^(k + 1) * u.val c x (axes k) =
    |(transitionDerivative c d x).det| • top d (Transition c d x) u
  have coeff : u.val c x (axes k) =
      (transitionDerivative c d x).det • top d (Transition c d x) u := by
    rw [u.property.2.2 c d x hx]
    exact transformTop _ _
  rw [coeff, eq, mul_smul]
  simp [Complex.real_smul]

variable {b : Orientation M k}

lemma sumIntegral {ι : Type} (P : WeightCover b) (compact : IsCompact M)
    (I : Finset ι) (u : ι → forms M k k) :
    P.integral (∑ i ∈ I, u i) = ∑ i ∈ I, P.integral (u i) := by
  unfold WeightCover.integral
  rw [Finset.sum_comm (s := I)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [P.partSum]
  exact patchSum j.val I _ (fun i _ => P.compactPart compact (u i) j)

lemma integralInChart (P : WeightCover b) (compact : IsCompact M)
    {u : forms M k k} {c : Patch M k} (loc : compactIn u c)
    (pos : ∀ d ∈ b.atlas, ∀ x ∈ Overlap c d,
      0 < (-1 : ℝ)^(k + 1) * (transitionDerivative c d x).det) :
    (-1 : ℂ)^(k + 1) * patchValue c u = P.integral u := by
  have split := patchSum c P.indices (P.part u) (fun j _ => loc.part P j)
  rw [P.sumParts] at split
  rw [split, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact signedChange (loc.part P j) (P.compactPart compact u j) (pos _ j.property)

lemma signAtEdge (positive : 0 < k) (c : Patch M (k + 1)) {x} (hx : x ∈ source c)
    (edge : source c ∉ 𝓝 x) : faceSign c.model = (-1 : ℂ)^(k + 1) := by
  have outside : c.model.region ∉ 𝓝 x :=
    fun h => edge (inter_mem (c.openV.mem_nhds hx.1) h)
  generalize c.model = model at outside ⊢
  cases model with
  | full => exact (outside univ_mem).elim
  | upper => rfl
  | terminal => exact (lt_irrefl _ positive).elim

variable {a : Orientation M (k + 1)}

lemma noFace (c : Patch M (k + 1)) (empty : ¬ ∃ x ∈ source c, source c ∉ 𝓝 x) :
    faceDomain c = ∅ ∧ Disjoint (Boundary M (k + 1)) c.W := by
  refine ⟨eq_empty_of_forall_notMem fun y hy => empty ⟨_, hy.1, hy.2⟩, ?_⟩
  apply disjoint_left.mpr
  intro p hp hw
  have target : p ∈ M ∩ c.W := ⟨hp.1,hw⟩
  exact empty ⟨_, c.onto target,
    (boundary_in_chart c (c.onto target)).mp (by rw [c.right target]; exact hp)⟩

lemma zeroOutside {K : Set (R n)} {u : forms M k k}
    (h : supportedIn u K) (empty : Disjoint M K) : u = 0 := by
  apply Subtype.ext
  funext c x
  by_cases hx : x ∈ source c
  · exact h c x hx (disjoint_left.mp empty (c.into hx).1)
  exact u.property.2.1 c x hx

lemma zeroIntegral (P : WeightCover b) : P.integral 0 = 0 := by
  apply Finset.sum_eq_zero
  intro j _
  have zero : P.part (0 : forms M k k) j = 0 := by
    apply Subtype.ext
    funext c x
    change P.weight j (c.φ x) • (0 : Fiber k k) = 0
    ext
    simp
  simp [zero, patchValue]

/-- Compare one compactly supported piece with an arbitrary partition
on the boundary. A chart with no edge contributes zero on both sides. -/
lemma boundaryPiece {b : Orientation (Boundary M (k + 1)) k}
    (induced : OutwardFirstBoundary a b) (compact : IsCompact M) (P : WeightCover b)
    (c : Patch M (k + 1)) (hc : c ∈ a.atlas) (u : forms M (k + 1) k)
    {K : Set (R n)} (small : IsCompact K) (sub : K ⊆ M ∩ c.W) (loc : supportedIn u K) :
    faceSign c.model * (∫ y in faceDomain c, faceDensity u c y) =
    P.integral (boundaryTrace (covered a) k u) := by
  have closed := compactBoundary a compact
  have support : supportedIn (boundaryTrace (covered a) k u) (Boundary M (k + 1) ∩ K) :=
    Restriction.supported (fun _ hp => hp.1) (covered a) loc
  by_cases meets : ∃ x ∈ source c, source c ∉ 𝓝 x
  · obtain ⟨x,hx,edge⟩ := meets
    let r := p218_l04 c hx edge
    have localTrace : compactIn (boundaryTrace (covered a) k u) r :=
      ⟨_, closed.inter small, fun _ h => ⟨h.1,(sub h.2).2⟩, support⟩
    have density :
        (∫ y in faceDomain c, faceDensity u c y) =
          patchValue r (boundaryTrace (covered a) k u) := by
      unfold patchValue
      rw [restrictedSource c hx edge]
      apply setIntegral_congr_fun (source_measurable r)
      intro y hy
      have face : y ∈ faceDomain c := by rw [restrictedSource c hx edge]; exact hy
      change faceDensity u c y = (boundaryTrace (covered a) k u).val (p218_l04 c hx edge) y (axes k)
      rw [p224_l03_restriction _ _ _ hx edge face]
      rfl
    rw [density, signAtEdge b.pos c hx edge]
    exact integralInChart P closed localTrace (induced c hc x hx edge)
  obtain ⟨empty, disjoint⟩ := noFace c meets
  have zero := zeroOutside support (disjoint.mono_right
    (show Boundary M (k + 1) ∩ K ⊆ c.W from fun _ h => (sub h.2).2))
  rw [empty, setIntegral_empty, mul_zero, zero, zeroIntegral]

end FaceStokes

/-- The signed face sum is the oriented integral of the restriction
for every induced orientation of positive boundary dimension. -/
lemma boundarySumIntegral {a : Orientation M (k + 1)}
    {b : Orientation (Boundary M (k + 1)) k} (induced : OutwardFirstBoundary a b)
    (compact : IsCompact M) (P : WeightCover a) (u : forms M (k + 1) k) :
    HasTopIntegral b (boundaryTrace (covered a) k u) (faceSum P u) := by
  have closed := compactBoundary a compact
  obtain ⟨Q⟩ := existsWeights b closed
  have eq : faceSum P u = Q.integral (boundaryTrace (covered a) k u) := by
    have total := sumIntegral Q closed P.indices
      (fun i => boundaryTrace (covered a) k (P.part u i))
    rw [← map_sum, P.sumParts] at total
    rw [total]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact boundaryPiece induced compact Q i.val i.property (P.part u i)
      (P.compactBlock compact i) (P.inChart i) (P.localized u i)
  rw [eq]
  exact Q.hasIntegral closed _

/-- Stokes' theorem for positive-dimensional boundary charts.
Existence and uniqueness of the common value are both asserted. -/
theorem p224_l03_boundary {a : Orientation M (k + 1)}
    {b : Orientation (Boundary M (k + 1)) k} (induced : OutwardFirstBoundary a b)
    (compact : IsCompact M) (u : forms M (k + 1) k) :
    ∃ z, HasTopIntegral b (boundaryTrace (covered a) k u) z ∧
      HasTopIntegral a (Intrinsic.differential M (k + 1) k u) z ∧
      (∀ y, HasTopIntegral b (boundaryTrace (covered a) k u) y → y = z) ∧
      (∀ y, HasTopIntegral a (Intrinsic.differential M (k + 1) k u) y → y = z) := by
  obtain ⟨P⟩ := existsWeights a compact
  have boundary := boundarySumIntegral induced compact P u
  have interior := interiorSumIntegral P compact u
  rw [sumCharts P u compact] at interior
  exact ⟨_, boundary, interior,
    fun _ h => h.unique boundary (compactBoundary a compact) b.compatible,
    fun _ h => h.unique interior compact a.compatible⟩

abbrev StokesPositiveBoundaryDimension := @p224_l03_boundary

end Lebl.TastyBitsOfSeveralComplexVariables.AppendixC
