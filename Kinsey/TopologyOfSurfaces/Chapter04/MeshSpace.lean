import Kinsey.TopologyOfSurfaces.Chapter04.Incidence
import Kinsey.TopologyOfSurfaces.Chapter04.Compact

namespace Kinsey.TopologyOfSurfaces.Chapter04
open Set Function
noncomputable section

variable {m n : ℕ} {L : Mesh m n} {X : Type*} [TopologicalSpace X]

def OnMesh (L : Mesh m n) (w : Fin n → ℝ) :=
  ∃ i, ∀ v, v ∉ L i → w v = 0

abbrev MeshSpace (L : Mesh m n) :=
  {w : Fin n → ℝ // (∀ v, 0 ≤ w v) ∧ OnMesh L w ∧ ∑ v, w v = 1}

private lemma sumOnFace (s : Finset (Fin n)) (w : Fin n → ℝ)
    (off : ∀ v, v ∉ s → w v = 0) : ∑ v : ↥s, w v.val = ∑ v, w v := by
  rw [Finset.sum_coe_sort]
  exact Finset.sum_subset (Finset.subset_univ s) fun v _ h => off v h

def meshChart (L : Mesh m n) (i : Fin m) (p : Face (L i)) : MeshSpace L := by
  have off (v) (h : v ∉ L i) : weight p v = 0 := by simp [weight,h]
  refine ⟨weight p,?_,⟨i,off⟩,?_⟩
  · intro v
    by_cases h : v ∈ L i
    · simpa [weight,h] using p.property.1 ⟨v,h⟩
    · exact le_of_eq (off v h).symm
  · rw [← sumOnFace (L i) _ off]
    refine Eq.trans ?_ p.property.2
    apply Finset.sum_congr rfl
    intro v _
    simp [weight,v.property]

lemma meshChart_cont (L : Mesh m n) (i : Fin m) : Continuous (meshChart L i) := by
  suffices Continuous (fun p : Face (L i) => weight p) from this.subtype_mk _
  apply continuous_pi
  intro v
  by_cases h : v ∈ L i
  · simp only [weight,dif_pos h]
    exact (continuous_apply _).comp continuous_subtype_val
  · simp only [weight,dif_neg h]
    exact continuous_const

lemma meshChart_on (w : MeshSpace L) (i : Fin m) (off : ∀ v, v ∉ L i → w.val v = 0) :
    ∃ p, meshChart L i p = w := by
  let p : Face (L i) := ⟨fun v => w.val v.val,fun v => w.property.1 v.val,
    (sumOnFace _ _ off).trans w.property.2.2⟩
  refine ⟨p,Subtype.ext ?_⟩
  change weight p = w.val
  funext v
  by_cases h : v ∈ L i
  · simp [weight,h,p]
  · simp [weight,h,off v h]

lemma meshChart_cover (w : MeshSpace L) : ∃ i p, meshChart L i p = w := by
  obtain ⟨i,off⟩ := w.property.2.1
  exact ⟨i,meshChart_on w i off⟩

lemma meshSpace_compact (L : Mesh m n) : CompactSpace (MeshSpace L) := by
  have cover : (⋃ i, range (meshChart L i)) = univ :=
    iUnion_eq_univ_iff.mpr fun w => meshChart_cover w
  constructor
  rw [← cover]
  exact isCompact_iUnion fun i => isCompact_range (meshChart_cont L i)

def triangulateCharts [T2Space X] (h : ClosedSurfaceIncidence L)
    (chart : ∀ i, Face (L i) → X) (cont : ∀ i, Continuous (chart i))
    (fibers : ∀ i j p q, chart i p = chart j q ↔ weight p = weight q)
    (covers : ∀ x, ∃ i p, chart i p = x) : Triangulation (Fin m) (Fin n) X := by
  refine ⟨L,h.1,h.2.1,chart,cont,fibers,iUnion_eq_univ_iff.mpr covers,?_⟩
  intro U closed
  have eq : U = ⋃ i, chart i '' (chart i ⁻¹' U) := by
    refine Subset.antisymm (fun x hx => ?_) (iUnion_subset fun _ => image_preimage_subset _ _)
    obtain ⟨i,p,rfl⟩ := covers x
    exact mem_iUnion.mpr ⟨i,p,hx,rfl⟩
  rw [eq]
  exact isClosed_iUnion_of_finite fun i => ((closed i).isCompact.image (cont i)).isClosed

def triangulateMesh [T2Space X] (h : ClosedSurfaceIncidence L)
    (e : MeshSpace L ≃ₜ X) : Triangulation (Fin m) (Fin n) X := by
  refine triangulateCharts h (fun i => e ∘ meshChart L i)
    (fun i => e.continuous.comp (meshChart_cont L i)) ?_ ?_
  · intro i j p q
    exact ⟨fun same => congrArg (fun w : MeshSpace L => w.val) (e.injective same),
      fun same => congrArg e (Subtype.ext same)⟩
  · intro x
    obtain ⟨i,p,hp⟩ := meshChart_cover (e.symm x)
    exact ⟨i,p,(congrArg e hp).trans (e.apply_symm_apply x)⟩

-- The identification topology, not a choice of how to draw the triangles,
-- makes every realization of the same labelled list homeomorphic.
theorem meshCoordinates (T : Triangulation (Fin m) (Fin n) X) :
    Nonempty (X ≃ₜ MeshSpace T.labels) := by
  have cover (x : X) : ∃ i p, T.chart i p = x := iUnion_eq_univ_iff.mp T.cover x
  choose i p hp using cover
  let f := fun x => meshChart T.labels (i x) (p x)
  have onChart (j) (q : Face (T.labels j)) : f (T.chart j q) = meshChart T.labels j q :=
    Subtype.ext ((T.fibers _ _ _ _).mp (hp (T.chart j q)))
  have bij : Bijective f := by
    constructor
    · intro x y same
      exact (hp x).symm.trans (((T.fibers _ _ _ _).mpr
        (congrArg (fun w : MeshSpace T.labels => w.val) same)).trans (hp y))
    · intro w
      obtain ⟨j,q,hq⟩ := meshChart_cover w
      exact ⟨_,(onChart j q).trans hq⟩
  have cont : Continuous f := by
    apply continuous_iff_isClosed.mpr
    intro U closed
    apply T.finalTopology
    intro j
    rw [← preimage_comp,show f ∘ T.chart j = meshChart T.labels j from funext (onChart j)]
    exact closed.preimage (meshChart_cont _ _)
  letI := (theorem_4_12 T).mpr inferInstance
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f bij) cont⟩

end
end Kinsey.TopologyOfSurfaces.Chapter04
