import Wilansky.TopologyForAnalysis.Appendix.FirstCountability
import Wilansky.TopologyForAnalysis.Chapter10.Separable
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Topology.Order.Monotone

noncomputable section
namespace Wilansky.TopologyForAnalysis.Appendix
open Set Filter Topology TopologicalSpace

namespace StepFunctions

-- Varying the height joins each step to zero. Taking the closure keeps
-- the space connected and adds the cuts at irrational points.
def ray (a : ℝ) (t : unitInterval) (x : ℝ) : ℝ := if a ≤ x then t.val else 0

def family : Set (ℝ → ℝ) := ⋃ q : ℚ, range (ray q)
abbrev Space := ↥(closure family)

private theorem path (a : ℝ) : Continuous (ray a) := by
  apply continuous_pi
  intro x
  by_cases h : a ≤ x
  · simp only [ray,if_pos h]
    exact continuous_subtype_val
  · simp only [ray,if_neg h]
    exact continuous_const

private theorem compact : CompactSpace Space := by
  have cube : IsCompact {f : ℝ → ℝ | ∀ x, f x ∈ Icc (0 : ℝ) 1} :=
    isCompact_pi_infinite (s := fun _ : ℝ => Icc (0 : ℝ) 1) fun _ => isCompact_Icc
  apply isCompact_iff_compactSpace.mp
  apply cube.of_isClosed_subset isClosed_closure
  apply closure_minimal _ cube.isClosed
  apply iUnion_subset
  rintro q _ ⟨t,rfl⟩ x
  by_cases h : (q : ℝ) ≤ x
  · simpa only [ray,if_pos h] using t.property
  · simp [ray,h]

private theorem connected : ConnectedSpace Space := by
  have joint : (⋂ q : ℚ, range (ray q)).Nonempty :=
    ⟨0,mem_iInter.mpr fun q => ⟨0,by funext x; simp [ray]⟩⟩
  have joined : IsPreconnected family :=
    isPreconnected_iUnion joint fun q => isPreconnected_range (path q)
  have member : ray ((0 : ℚ) : ℝ) 0 ∈ family :=
    mem_iUnion.mpr ⟨(0 : ℚ),mem_range_self _⟩
  exact isConnected_iff_connectedSpace.mp ⟨⟨_,subset_closure member⟩,joined.closure⟩

private theorem separable : SeparableSpace Space := by
  obtain ⟨D,few,dense⟩ := exists_countable_dense unitInterval
  let sample (q : ℚ) (t : unitInterval) : Space :=
    ⟨ray q t,subset_closure (mem_iUnion.mpr ⟨q,mem_range_self t⟩)⟩
  refine ⟨⟨⋃ q, sample q '' D,countable_iUnion (fun q => few.image (sample q)),
    Subtype.dense_iff.mpr ?_⟩⟩
  apply closure_minimal _ isClosed_closure
  apply iUnion_subset
  intro q
  refine ((path q).range_subset_closure_image_dense dense).trans (closure_mono ?_)
  rintro _ ⟨t,member,rfl⟩
  exact ⟨sample q t,mem_iUnion.mpr ⟨q,mem_image_of_mem _ member⟩,rfl⟩

private theorem increasing (f : Space) : Monotone f.val := by
  have closed : IsClosed {g : ℝ → ℝ | Monotone g} := isClosed_monotone
  refine closure_minimal (s := family) ?_ closed f.property
  apply iUnion_subset
  rintro q _ ⟨t,rfl⟩ x y le
  by_cases left : (q : ℝ) ≤ x
  · simp [ray,left,left.trans le]
  by_cases right : (q : ℝ) ≤ y
  · simpa [ray,left,right] using t.property.1
  · simp [ray,left,right]

-- A monotone function is pinned down by the rationals and its own
-- discontinuities, even against a competitor with different jumps.
private theorem point (f : Space) : IsGδ ({f} : Set Space) := by
  let D := range ((↑) : ℚ → ℝ) ∪ {x | ¬ ContinuousAt f.val x}
  have few : D.Countable := (countable_range _).union (increasing f).countable_not_continuousAt
  let fiber (x : ℝ) := {g : Space | g.val x = f.val x}
  have identity : ({f} : Set Space) = ⋂ x ∈ D, fiber x := by
    refine Subset.antisymm (singleton_subset_iff.mpr (mem_iInter₂.mpr fun _ _ => rfl)) ?_
    intro g hit
    have agree (x) (hx : x ∈ D) : g.val x = f.val x := mem_iInter₂.mp hit x hx
    have rat (q : ℚ) := agree q (.inl (mem_range_self q))
    change g = f
    apply Subtype.ext
    funext x
    by_cases cont : ContinuousAt f.val x
    · apply le_antisymm
      · by_contra! larger
        have near : f.val ⁻¹' Iio (g.val x) ∈ 𝓝[>] x :=
          mem_nhdsWithin_of_mem_nhds (cont.preimage_mem_nhds (Iio_mem_nhds larger))
        obtain ⟨b,above,inside⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp near
        obtain ⟨q,left,right⟩ := exists_rat_btwn (mem_Ioi.mp above)
        exact (lt_of_lt_of_le (show f.val q < g.val x from inside ⟨left,right⟩)
          (((increasing g) left.le).trans_eq (rat q))).false
      · by_contra! smaller
        have near : f.val ⁻¹' Ioi (g.val x) ∈ 𝓝[<] x :=
          mem_nhdsWithin_of_mem_nhds (cont.preimage_mem_nhds (Ioi_mem_nhds smaller))
        obtain ⟨a,below,inside⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp near
        obtain ⟨q,left,right⟩ := exists_rat_btwn (mem_Iio.mp below)
        exact (lt_of_lt_of_le (show g.val x < f.val q from inside ⟨left,right⟩)
          ((rat q).symm.trans_le ((increasing g) right.le))).false
    exact agree x (.inr cont)
  rw [identity]
  refine IsGδ.biInter few fun x _ => ?_
  have cont : Continuous (fun g : Space => g.val x) :=
    (continuous_apply x).comp continuous_subtype_val
  exact (isClosed_singleton (x := f.val x)).isGδ.preimage cont

private theorem cut (a : ℝ) : ray a 1 ∈ closure family := by
  have limit : Tendsto (fun b => ray b 1) (𝓝[<] a) (𝓝 (ray a 1)) := by
    apply tendsto_pi_nhds.mpr
    intro x
    apply tendsto_const_nhds.congr'
    by_cases h : a ≤ x
    · filter_upwards [self_mem_nhdsWithin] with b before
      simp [ray,h,(mem_Iio.mp before).le.trans h]
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (lt_of_not_ge h))] with b after
    simp [ray,h,not_le.mpr (mem_Ioi.mp after)]
  apply mem_closure_iff_nhds.mpr
  intro U near
  obtain ⟨b,below,inside⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp (limit near)
  obtain ⟨q,left,right⟩ := exists_rat_btwn (mem_Iio.mp below)
  exact ⟨ray q 1,inside ⟨left,right⟩,mem_iUnion.mpr ⟨q,mem_range_self _⟩⟩

private theorem noBasis : ¬ SecondCountableTopology Space := by
  intro second
  obtain ⟨B,few,_,basis⟩ := exists_countable_basis Space
  let step (a : ℝ) : Space := ⟨ray a 1,cut a⟩
  have chooseBasic (a : ℝ) : ∃ U : B, step a ∈ U.val ∧ ∀ g ∈ U.val, 0 < g.val a := by
    have cont : Continuous (fun g : Space => g.val a) :=
      (continuous_apply a).comp continuous_subtype_val
    have near : {g : Space | 0 < g.val a} ∈ 𝓝 (step a) :=
      cont.continuousAt.preimage_mem_nhds (Ioi_mem_nhds (show 0 < (step a).val a by simp [step,ray]))
    obtain ⟨U,member,hit,inside⟩ := basis.mem_nhds_iff.mp near
    exact ⟨⟨U,member⟩,hit,fun _ h => inside h⟩
  choose U hit positive using chooseBasic
  have distinct (a b : ℝ) (lt : a < b) : U a ≠ U b := by
    intro same
    have impossible := positive a (step b) (same.symm ▸ hit b)
    simp [step,ray,not_le.mpr lt] at impossible
  haveI := few.to_subtype
  have inj : Function.Injective U := fun a b eq =>
    le_antisymm (le_of_not_gt fun lt => distinct b a lt eq.symm)
      (le_of_not_gt fun lt => distinct a b lt eq)
  exact not_countable inj.countable

end StepFunctions

open StepFunctions

theorem p378_l56 : FirstCountableTopology Space ∧ CompactSpace Space ∧ T2Space Space ∧
    SeparableSpace Space ∧ ConnectedSpace Space ∧ ¬ PseudoMetrizableSpace Space := by
  haveI := StepFunctions.compact
  haveI := StepFunctions.separable
  have first := p362_l20 point (fun _ => ⟨univ,univ_mem,isCompact_univ.isCountablyCompact⟩)
  exact ⟨first,inferInstance,inferInstance,inferInstance,connected,
    fun pseudo => noBasis (Chapter10.corollary_10_1_1.mp pseudo).1⟩
abbrev ConnectedSeparableFirstCountableCompactumNotPseudometrizable := p378_l56

theorem p377_l46 : FirstCountableTopology Space ∧ ConnectedSpace Space ∧ CompactSpace Space ∧
    T2Space Space ∧ ¬ SecondCountableTopology Space :=
  ⟨p378_l56.1,p378_l56.2.2.2.2.1,p378_l56.2.1,p378_l56.2.2.1,noBasis⟩
abbrev ConnectedFirstCountableCompactumWithoutCountableBasis := p377_l46

theorem p377_l57 : SeparableSpace Space ∧ FirstCountableTopology Space ∧ CompactSpace Space ∧
    T2Space Space ∧ (∀ {ι : Type*} (U : ι → Set Space),
      Pairwise (fun i j => Disjoint (U i) (U j)) → (∀ i, IsOpen (U i)) →
      (∀ i, (U i).Nonempty) → Countable ι) ∧ ¬ SecondCountableTopology Space := by
  haveI := StepFunctions.separable
  exact ⟨inferInstance,p378_l56.1,p378_l56.2.1,p378_l56.2.2.1,
    fun {_} U apart opened inhabited =>
      Pairwise.countable_of_isOpen_disjoint (s := U) apart opened inhabited,
    noBasis⟩
abbrev SeparableFirstCountableChainConditionCompactumWithoutCountableBasis := p377_l57

end Wilansky.TopologyForAnalysis.Appendix
