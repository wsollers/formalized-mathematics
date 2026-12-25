import Lebl.TastyBitsOfSeveralComplexVariables.AppendixC.FaceStokes

/-!
## Cutting the form into chart contributions, pp. 221 and 224

This supplied step in the proof of Theorem C.6 uses a smooth partition
of unity as on p. 221. Compactness gives one finite set of indices for
the entire manifold. Multiply the form before differentiating. A piece
vanishes near every point outside the closed support of its weight,
so its differential also has compact support in the same chart.
-/

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.AppendixC
open Set Function MeasureTheory Filter Intrinsic FaceStokes
open scoped ContDiff Topology Manifold
variable {n k q : ℕ} {M K : Set (R n)}

namespace Intrinsic

def scaleForm (u : R n → ℝ) (regular : ContDiff ℝ ∞ u) (w : forms M k q) : forms M k q := by
  refine ⟨fun c x => u (c.φ x) • w.val c x, ?_, ?_, ?_⟩
  · intro c x hx
    exact (regular.contDiffAt.comp x (c.smooth x hx)).contDiffWithinAt.smul
      (smoothComponent w c x hx)
  · intro c x hx
    simp only [w.property.2.1 c x hx]
    ext v
    simp
  intro c d x hx
  dsimp only
  rw [w.property.2.2 c d x hx, show d.φ (Transition c d x) = c.φ x from d.right hx.2]
  ext
  rfl

def supportedIn (w : forms M k q) (K : Set (R n)) :=
  ∀ c, ∀ x ∈ source c, c.φ x ∉ K → w.val c x = 0

lemma supportedIn.derivative {w : forms M k q} (h : supportedIn w K) (closed : IsClosed K) :
    supportedIn (Intrinsic.differential M k q w) K := by
  intro c x hx outside
  have near : ∀ᶠ y in 𝓝 x, c.φ y ∉ K :=
    (c.smooth x hx).continuousAt.preimage_mem_nhds (closed.isOpen_compl.mem_nhds outside)
  have same : w.val c =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [near] with y hy
    by_cases inner : y ∈ source c
    · exact h c y inner hy
    exact w.property.2.1 c y inner
  have zero : HasFDerivAt (w.val c) (0 : R k →L[ℝ] Fiber k q) x :=
    (hasFDerivAt_const _ _).congr_of_eventuallyEq same
  change values w c x = 0
  rw [onSource w c hx, extDerivWithin, zero.hasFDerivWithinAt.fderivWithin (uniqueSource c x hx)]
  exact map_zero (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ (R k) ℂ (n := q))

structure WeightCover (a : Orientation M k) where
  indices : Finset a.atlas
  weight : a.atlas → R n → ℝ
  nonneg : ∀ i p, 0 ≤ weight i p
  regular : ∀ i, ContDiff ℝ ∞ (weight i)
  subordinate : ∀ i, tsupport (weight i) ⊆ i.val.W
  total : ∀ p ∈ M, ∑ i ∈ indices, weight i p = 1

lemma existsWeights (a : Orientation M k) (compact : IsCompact M) : Nonempty (WeightCover a) := by
  let W (i : a.atlas) := i.val.W
  have cover : M ⊆ ⋃ i, W i := by
    intro x hx
    obtain ⟨c,ha,hw⟩ := a.covers x hx
    exact mem_iUnion.mpr ⟨⟨c,ha⟩,hw⟩
  obtain ⟨ρ,hr⟩ := SmoothPartitionOfUnity.exists_isSubordinate
    𝓘(ℝ,R n) compact.isClosed W (fun i => i.val.openW) cover
  have finite : {i : a.atlas | (support (ρ i) ∩ M).Nonempty}.Finite :=
    ρ.locallyFinite.finite_nonempty_inter_compact compact
  refine ⟨⟨finite.toFinset, fun i => ρ i, ρ.nonneg,
    fun i => contMDiff_iff_contDiff.mp (ρ i).contMDiff, hr, ?_⟩⟩
  intro p hp
  have total := ρ.sum_eq_one hp
  rw [finsum_eq_sum_of_support_subset _ (s := finite.toFinset) (fun i hi =>
    finite.mem_toFinset.mpr ⟨p,hi,hp⟩)] at total
  exact total

namespace WeightCover
variable {a : Orientation M k} (P : WeightCover a)

def block (i : a.atlas) := M ∩ tsupport (P.weight i)

lemma compactBlock (compact : IsCompact M) (i : a.atlas) : IsCompact (P.block i) :=
  compact.inter_right (isClosed_tsupport _)

lemma inChart (i : a.atlas) : P.block i ⊆ M ∩ i.val.W :=
  inter_subset_inter_right _ (P.subordinate i)

def part (w : forms M k q) (i : a.atlas) := scaleForm (P.weight i) (P.regular i) w

lemma localized (w : forms M k q) (i : a.atlas) : supportedIn (P.part w i) (P.block i) := by
  intro c x hx outside
  have zero : P.weight i (c.φ x) = 0 := by
    by_contra nz
    exact outside ⟨(c.into hx).1, subset_tsupport (P.weight i) nz⟩
  change P.weight i (c.φ x) • w.val c x = 0
  ext v
  simp [zero]

lemma sumParts (w : forms M k q) : ∑ i ∈ P.indices, P.part w i = w := by
  apply Subtype.ext
  funext c x
  by_cases hx : x ∈ source c
  · rw [Submodule.coe_sum, Finset.sum_apply, Finset.sum_apply]
    change ∑ i ∈ P.indices, P.weight i (c.φ x) • w.val c x = w.val c x
    rw [← Finset.sum_smul, P.total _ (c.into hx).1, one_smul]
  rw [w.property.2.1 c x hx]
  exact (∑ i ∈ P.indices, P.part w i).property.2.1 c x hx

lemma sumDifferentials (w : forms M k q) :
    ∑ i ∈ P.indices, Intrinsic.differential M k q (P.part w i) =
      Intrinsic.differential M k q w := by
  rw [← map_sum, P.sumParts]

end WeightCover
end Intrinsic

namespace FaceStokes
variable {a : Orientation M (k + 1)} (P : WeightCover a) (w : forms M (k + 1) k)

def interiorSum :=
  ∑ i ∈ P.indices, ∫ x in source i.val, interiorDensity (P.part w i) i.val x

def faceSum :=
  ∑ i ∈ P.indices, faceSign i.val.model *
    ∫ y in faceDomain i.val, faceDensity (P.part w i) i.val y

lemma sumCharts (compact : IsCompact M) : interiorSum P w = faceSum P w := by
  apply Finset.sum_congr rfl
  intro i _
  exact (p224_l03_patch (P.part w i) i.val (P.compactBlock compact i)
    (P.inChart i) (P.localized w i i.val)).2.2

end FaceStokes

/-- Partition the form, then sum the local identities. This step does
not yet identify the sums with integrals independent of the choices. -/
theorem p224_l03_partition (a : Orientation M (k + 1)) (compact : IsCompact M)
    (w : forms M (k + 1) k) :
    ∃ P : WeightCover a,
      (∑ i ∈ P.indices, P.part w i) = w ∧
      (∑ i ∈ P.indices, Intrinsic.differential M (k + 1) k (P.part w i)) =
        Intrinsic.differential M (k + 1) k w ∧
      (∀ i : a.atlas, IsCompact (P.block i) ∧ P.block i ⊆ M ∩ i.val.W ∧
        supportedIn (P.part w i) (P.block i) ∧
        supportedIn (Intrinsic.differential M (k + 1) k (P.part w i)) (P.block i) ∧
        IntegrableOn (interiorDensity (P.part w i) i.val) (source i.val) ∧
        IntegrableOn (faceDensity (P.part w i) i.val) (faceDomain i.val)) ∧
      interiorSum P w = faceSum P w := by
  obtain ⟨P⟩ := existsWeights a compact
  refine ⟨P, P.sumParts w, P.sumDifferentials w, ?_, sumCharts P w compact⟩
  intro i
  have closed := P.compactBlock compact i
  have loc := P.localized w i
  have chart := p224_l03_patch (P.part w i) i.val closed (P.inChart i) (loc i.val)
  exact ⟨closed, P.inChart i, loc, loc.derivative closed.isClosed, chart.1, chart.2.1⟩

abbrev StokesPartitionOfUnity := @p224_l03_partition

end Lebl.TastyBitsOfSeveralComplexVariables.AppendixC
