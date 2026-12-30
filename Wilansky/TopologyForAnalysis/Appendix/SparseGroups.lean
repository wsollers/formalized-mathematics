import Wilansky.TopologyForAnalysis.Chapter07.SequentialProducts
import Wilansky.TopologyForAnalysis.Chapter07.ThinCubes
import Wilansky.TopologyForAnalysis.Chapter07.Countable
import Wilansky.TopologyForAnalysis.Chapter07.TotalBoundedness
import Wilansky.TopologyForAnalysis.Chapter08.Boundedness
import Wilansky.TopologyForAnalysis.Chapter04.BoundedFunctions
import Wilansky.TopologyForAnalysis.Chapter11.Extension
import Wilansky.TopologyForAnalysis.Appendix.Separability
import Mathlib.Order.Filter.AtTopBot.Finset
import Mathlib.Topology.Algebra.IsUniformGroup.Basic
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.Instances.ZMod
import Mathlib.Data.ZMod.Basic
import Mathlib.Topology.Algebra.Group.ClosedSubgroup

noncomputable section
namespace Wilansky.TopologyForAnalysis.Appendix
open Set Filter Topology TopologicalSpace Chapter04 Chapter06 Chapter07

theorem p354_l98 : CompleteSpace (ℝ → ℝ) ∧ IsTopologicalAddGroup (ℝ → ℝ) ∧
    ContinuousSMul ℝ (ℝ → ℝ) ∧ ∃ S : Set (ℝ → ℝ), IsCountablyCompact S ∧ ¬ IsCompact S := by
  let realBit : Bool → ℝ := fun bit => if bit then 1 else 0
  have faithful : Function.Injective realBit := by
    intro x y
    cases x <;> cases y <;> simp [realBit]
  let send : BinaryCube → ℝ → ℝ := fun f i => realBit (f i)
  have embedding : IsEmbedding send := IsEmbedding.piMap fun _ =>
    ((show Continuous realBit from continuous_of_discreteTopology).isClosedEmbedding
      faithful).isEmbedding
  obtain ⟨_,_,small,_,failure⟩ := p154_l09
  exact ⟨inferInstance,inferInstance,inferInstance,send '' thin false,
    small.image embedding.continuous,fun compact => failure (embedding.isCompact_iff.mpr compact)⟩
abbrev CountablyCompactNoncompactTraceInCompleteRealPower := p354_l98

abbrev RowCube := ℕ × ℝ → ZMod 2

def sparseGroup : AddSubgroup RowCube where
  carrier := {f | {i | f i ≠ 0}.Countable}
  zero_mem' := by simp
  add_mem' := by
    intro f g smallF smallG
    change {i | f i ≠ 0}.Countable at smallF
    change {i | g i ≠ 0}.Countable at smallG
    apply (smallF.union smallG).mono
    intro i changed
    by_contra absent
    simp only [mem_union,mem_setOf_eq,not_or,not_not] at absent
    exact changed (by simp [absent.1,absent.2])
  neg_mem' := by
    intro f small
    change {i | f i ≠ 0}.Countable at small
    change {i | (-f) i ≠ 0}.Countable
    simpa only [Pi.neg_apply,ne_eq,neg_eq_zero] using small

def boundedRows : AddSubgroup RowCube where
  carrier := {f | ∃ cutoff : ℕ, ∀ n ≥ cutoff, {r | f (n,r) ≠ 0}.Countable}
  zero_mem' := ⟨0,fun _ _ => by simp⟩
  add_mem' := by
    rintro f g ⟨a,first⟩ ⟨b,second⟩
    refine ⟨max a b,fun n late => ?_⟩
    apply ((first n ((le_max_left _ _).trans late)).union
      (second n ((le_max_right _ _).trans late))).mono
    intro r changed
    by_contra absent
    simp only [mem_union,mem_setOf_eq,not_or,not_not] at absent
    exact changed (by simp [absent.1,absent.2])
  neg_mem' := by
    rintro f ⟨cutoff,small⟩
    refine ⟨cutoff,fun n late => ?_⟩
    simpa only [Pi.neg_apply,ne_eq,neg_eq_zero] using small n late

private theorem sparseIncluded : sparseGroup ≤ boundedRows := by
  intro f small
  change {i | f i ≠ 0}.Countable at small
  refine ⟨0,fun n _ => ?_⟩
  apply (small.image Prod.snd).mono
  exact fun r hit => ⟨(n,r),hit,rfl⟩

private theorem sparseDense : Dense (sparseGroup : Set RowCube) := by
  classical
  intro point
  apply mem_closure_iff_nhds.mpr
  intro U near
  obtain ⟨indices,few,controls⟩ := p119_l36 near
  let mask : RowCube := fun i => if i ∈ indices then point i else 0
  exact ⟨mask,controls mask (fun _ member => if_pos member),
    few.countable.mono fun i changed => Classical.byContradiction fun outside =>
      changed (if_neg outside)⟩

private theorem sparseSequences : IsSeqCompact (sparseGroup : Set RowCube) := by
  classical
  intro terms inside
  let used := ⋃ n, {i | terms n i ≠ 0}
  have small : used.Countable := countable_iUnion fun n => inside n
  letI : Countable used := small
  haveI : SeqCompactSpace (used → ZMod 2) := theorem_7_4_2
  obtain ⟨limit,indices,increases,converges⟩ :=
    SeqCompactSpace.tendsto_subseq (fun n (i : used) => terms n i.val)
  let extend : RowCube := fun i => if member : i ∈ used then limit ⟨i,member⟩ else 0
  refine ⟨extend,small.mono (fun i changed => Classical.byContradiction fun outside =>
    changed (dif_neg outside)),indices,increases,tendsto_pi_nhds.mpr ?_⟩
  intro i
  by_cases member : i ∈ used
  · rw [show extend i = _ from dif_pos member]
    exact tendsto_pi_nhds.mp converges ⟨i,member⟩
  · rw [show extend i = 0 from dif_neg member]
    exact tendsto_const_nhds.congr' (.of_forall fun n => Eq.symm
      (Classical.byContradiction fun changed => member (mem_iUnion.mpr ⟨indices n,changed⟩)))

theorem p354_l100 : IsTopologicalAddGroup sparseGroup ∧ T2Space sparseGroup ∧
    CountablyCompactSpace sparseGroup ∧ ¬ CompactSpace sparseGroup := by
  refine ⟨inferInstance,inferInstance,
    isCountablyCompact_iff_countablyCompactSpace.mp sparseSequences.isCountablyCompact,
    fun compact => ?_⟩
  have closed := (isCompact_iff_compactSpace.mpr compact).isClosed
  have few : {i : ℕ × ℝ | (1 : ZMod 2) ≠ 0}.Countable :=
    show (fun _ => 1) ∈ (sparseGroup : Set RowCube) from
      closed.closure_eq ▸ sparseDense (fun _ => 1)
  exact not_countable_univ (few.mono fun _ _ => one_ne_zero)
abbrev CountableSupportGivesNoncompactCountablyCompactGroup := p354_l100

def sparseTrace : Set boundedRows := Subtype.val ⁻¹' (sparseGroup : Set RowCube)

theorem p387_l63 : IsTopologicalAddGroup boundedRows ∧ T35Space boundedRows ∧
    Dense sparseTrace ∧ IsSeqCompact sparseTrace ∧ IsCountablyCompact sparseTrace ∧
    ¬ CountablyCompactSpace boundedRows := by
  have same : Subtype.val '' sparseTrace = (sparseGroup : Set RowCube) := by
    ext f
    exact ⟨by rintro ⟨g,small,rfl⟩; exact small,fun small => ⟨⟨f,sparseIncluded small⟩,small,rfl⟩⟩
  have sequential : IsSeqCompact sparseTrace := by
    rw [Subtype.isSeqCompact_iff,same]
    exact sparseSequences
  refine ⟨inferInstance,inferInstance,?_,sequential,sequential.isCountablyCompact,?_⟩
  · intro point
    rw [closure_subtype,same]
    exact sparseDense point.val
  intro compact
  let steps : ℕ → boundedRows := fun k =>
    ⟨fun i => if i.1 < k then 1 else 0, k,fun n late => by simp [not_lt.mpr late]⟩
  obtain ⟨f,cluster⟩ := theorem_7_1_2_ii.mp compact steps
  obtain ⟨n,tail⟩ := f.property
  obtain ⟨r,zero⟩ : ∃ r, f.val (n,r) = 0 := by
    by_contra! nonzero
    exact not_countable_univ ((tail n le_rfl).mono fun r _ => nonzero r)
  have test : Continuous (fun g : boundedRows => g.val (n,r)) :=
    (continuous_apply _).comp continuous_subtype_val
  have near := (isOpen_discrete ({0} : Set (ZMod 2)) |>.preimage test).mem_nhds
    (show f ∈ (fun g : boundedRows => g.val (n,r)) ⁻¹' {0} from zero)
  obtain ⟨k,hit,late⟩ := ((mapClusterPt_iff_frequently.mp cluster _ near).and_eventually
    (eventually_gt_atTop n)).exists
  exact one_ne_zero (show (1 : ZMod 2) = 0 by simpa [steps,late] using hit)
abbrev DenseSequentiallyCompactSubspaceOfNonCountablyCompactGroup := p387_l63

theorem p359_l86 : Pseudocompact boundedRows ∧ ¬ CountablyCompactSpace boundedRows := by
  obtain ⟨_,_,dense,_,small,failure⟩ := p387_l63
  refine ⟨fun f => ?_,failure⟩
  have compact := (small.image f.continuous).isCompact
  have contains : range f ⊆ f '' sparseTrace := by
    simpa only [compact.isClosed.closure_eq,dense.closure_eq,image_univ] using
      (image_closure_subset_closure_image (s := sparseTrace) f.continuous)
  exact ⟨compact.bddAbove.mono contains,compact.bddBelow.mono contains⟩
abbrev PseudocompactGroupCanFailCountableCompactness := p359_l86

private theorem finiteControl {G : AddSubgroup RowCube} (includes : sparseGroup ≤ G)
    (f : C(G,ℝ)) {ε : ℝ} (positive : 0 < ε) :
    ∃ S : Finset (ℕ × ℝ), ∀ x y : G, (∀ i ∈ S, x.val i = y.val i) → dist (f x) (f y) ≤ ε := by
  classical
  -- First test only finitely supported pairs. A failed test adds both
  -- supports to the next test, so the two sequences eventually agree at each index.
  have finiteTest : ∃ S : Finset (ℕ × ℝ), ∀ (x y : G) (T : Finset (ℕ × ℝ)),
      (∀ i ∉ T, x.val i = 0 ∧ y.val i = 0) →
      (∀ i ∈ S, x.val i = y.val i) → dist (f x) (f y) ≤ ε := by
    by_contra! fails
    choose x y T supported agree far using fails
    let S : ℕ → Finset (ℕ × ℝ) :=
      Nat.rec (motive := fun _ => Finset (ℕ × ℝ)) ∅ (fun _ s => s ∪ T s)
    have grows : Monotone S := monotone_nat_of_le_succ fun n => Finset.subset_union_left
    have same (i : ℕ × ℝ) : ∀ᶠ n in atTop, (x (S n)).val i = (y (S n)).val i := by
      rcases Classical.em (∃ n : ℕ, i ∈ S n) with ⟨n,hit⟩ | appears
      · exact (eventually_ge_atTop n).mono fun k le => agree (S k) i (grows le hit)
      exact .of_forall fun n => by
        have outside : i ∉ T (S n) := fun hit =>
          appears ⟨n+1,Finset.mem_union_right _ hit⟩
        exact (supported _ i outside).1.trans (supported _ i outside).2.symm
    have small (n : ℕ) : (x (S n)).val ∈ sparseGroup := by
      apply (T (S n)).countable_toSet.mono
      exact fun i changed => Classical.byContradiction fun outside =>
        changed (supported _ i outside).1
    obtain ⟨z,hz,k,rising,limit⟩ := sparseSequences (x := fun n => (x (S n)).val) small
    let p : G := ⟨z,includes hz⟩
    have first : Tendsto (fun n => x (S (k n))) atTop (𝓝 p) := tendsto_subtype_rng.mpr limit
    have second : Tendsto (fun n => y (S (k n))) atTop (𝓝 p) := by
      apply tendsto_subtype_rng.mpr
      exact tendsto_pi_nhds.mpr fun i =>
        (tendsto_pi_nhds.mp limit i).congr' (rising.tendsto_atTop.eventually (same i))
    have bound : ε ≤ dist (f p) (f p) :=
      ge_of_tendsto (((f.continuous.tendsto p).comp first).dist
        ((f.continuous.tendsto p).comp second)) (.of_forall fun n => (far (S (k n))).le)
    exact positive.not_ge (by simpa using bound)
  obtain ⟨S,control⟩ := finiteTest
  let mask (x : G) (T : Finset (ℕ × ℝ)) : G :=
    ⟨fun i => if i ∈ T then x.val i else 0,includes (T.countable_toSet.mono
      fun _ changed => Classical.byContradiction fun absent => changed (if_neg absent))⟩
  have approx (x : G) : Tendsto (mask x) atTop (𝓝 x) := by
    apply tendsto_subtype_rng.mpr
    exact tendsto_pi_nhds.mpr fun i => tendsto_const_nhds.congr'
      ((eventually_finset_mem_atTop i).mono fun _ hit => (if_pos hit).symm)
  refine ⟨S,fun x y agree => ?_⟩
  apply le_of_tendsto (((f.continuous.tendsto x).comp (approx x)).dist
    ((f.continuous.tendsto y).comp (approx y)))
  exact .of_forall fun T => control (mask x T) (mask y T) T
    (fun _ absent => ⟨if_neg absent,if_neg absent⟩) (fun i hit => by simp [mask,agree i hit])

private theorem sparseUniform {G : AddSubgroup RowCube} (includes : sparseGroup ≤ G)
    (f : C(G,ℝ)) :
    @UniformContinuous G ℝ (IsTopologicalAddGroup.rightUniformSpace G) inferInstance f := by
  unfold UniformContinuous
  apply Metric.uniformity_basis_dist.tendsto_right_iff.mpr
  intro ε positive
  obtain ⟨S,control⟩ := finiteControl includes f (half_pos positive)
  let U := {g : G | ∀ i ∈ S, g.val i = 0}
  have near : U ∈ 𝓝 (0 : G) := by
    change ∀ᶠ g : G in 𝓝 0, ∀ i ∈ S, g.val i = 0
    apply (eventually_all_finset S).mpr
    intro i _
    have cont : Continuous (fun g : G => g.val i) := (continuous_apply i).comp continuous_subtype_val
    exact ((isOpen_discrete {0}).preimage cont).mem_nhds (x := (0 : G)) rfl
  change ∀ᶠ p : G × G in comap (fun q : G × G => q.2 + -q.1) (𝓝 0),
    dist (f p.1) (f p.2) < ε
  filter_upwards [preimage_mem_comap near] with p close
  refine (control _ _ (fun i hit => ?_)).trans_lt (half_lt_self positive)
  have zero : p.2.val i + -p.1.val i = 0 := close i hit
  exact (sub_eq_zero.mp (by rw [sub_eq_add_neg]; exact zero)).symm

theorem p355_l109 : IsTopologicalAddGroup sparseGroup ∧ T2Space sparseGroup ∧
    ¬ DiscreteTopology sparseGroup ∧ CountablyCompactSpace sparseGroup ∧
    (∀ f : C(sparseGroup,ℝ), @UniformContinuous sparseGroup ℝ
      (IsTopologicalAddGroup.rightUniformSpace sparseGroup) inferInstance f) ∧
    ¬ CompactSpace sparseGroup := by
  obtain ⟨group,separated,small,failure⟩ := p354_l100
  refine ⟨group,separated,fun discrete => ?_,small,sparseUniform le_rfl,failure⟩
  letI := metrizableSpaceMetric sparseGroup
  exact failure (theorem_7_2_1.1.mpr small)
abbrev NoncompactNondiscreteCountablyCompactUniformRealTestGroup := p355_l109

theorem p370_l35 : IsTopologicalAddGroup boundedRows ∧ T2Space boundedRows ∧
    (∀ f : C(boundedRows,ℝ), @UniformContinuous boundedRows ℝ
      (IsTopologicalAddGroup.rightUniformSpace boundedRows) inferInstance f) ∧
    ¬ NormalSpace boundedRows := by
  refine ⟨inferInstance,inferInstance,sparseUniform sparseIncluded,fun normal => ?_⟩
  exact p359_l86.2 (Chapter08.problem_8_5_103_corrected.mp p359_l86.1)
abbrev UniformRealTestsDoNotForceGroupNormality := p370_l35

open Chapter08 Cardinal in
theorem p379_l08 : IsTopologicalAddGroup sparseGroup ∧ T2Space sparseGroup ∧
    SeparableSpace (Beta sparseGroup) ∧ ¬ SeparableSpace sparseGroup := by
  haveI : SeparableSpace RowCube := p379_l43 (A := fun _ : ℕ × ℝ => ZMod 2)
    (by simp [mk_prod,mk_real,aleph0_mul_continuum])
  -- The product uniformity on the subgroup is its group uniformity.
  letI : UniformSpace RowCube := IsTopologicalAddGroup.rightUniformSpace RowCube
  haveI : IsUniformAddGroup RowCube := isUniformAddGroup_of_addCommGroup
  have extension : CStarEmbedded (Subtype.val : sparseGroup → RowCube) := by
    intro f _
    have uniform := sparseUniform (G := sparseGroup) le_rfl f
    rw [IsUniformAddGroup.rightUniformSpace_eq (G := ↥sparseGroup)] at uniform
    obtain ⟨F,regular,agrees⟩ := Chapter11.p234_l25 sparseDense uniform
    exact ⟨⟨F,regular.continuous⟩,funext agrees⟩
  obtain ⟨h,_⟩ := theorem_8_5_2 ⟨p172_l05 sparseDense,inferInstance⟩ extension
  refine ⟨inferInstance,inferInstance,h.surjective.denseRange.separableSpace h.continuous,?_⟩
  intro separable
  obtain ⟨D,few,dense⟩ := exists_countable_dense sparseGroup
  have small : (⋃ g ∈ D, {i | g.val i ≠ 0}).Countable :=
    few.biUnion fun g _ => g.property
  obtain ⟨i,unused⟩ : ∃ i, i ∉ ⋃ g ∈ D, {i | g.val i ≠ 0} := by
    by_contra! full
    exact not_countable_univ (small.mono fun i _ => full i)
  have fixed : ∀ g : sparseGroup, g.val i = 0 := by
    have regular : Continuous (fun g : sparseGroup => g.val i) :=
      (continuous_apply i).comp continuous_subtype_val
    exact fun g => closure_minimal (t := {g : sparseGroup | g.val i = 0})
      (fun d hit => Classical.byContradiction fun ne => unused (mem_iUnion₂.mpr ⟨d,hit,ne⟩))
      (isClosed_eq regular continuous_const) (dense g)
  have impossible : (1 : ZMod 2) = 0 :=
    closure_minimal (t := {g : RowCube | g i = 0})
      (fun g hit => fixed ⟨g,hit⟩) (isClosed_eq (continuous_apply i) continuous_const)
      (sparseDense (fun _ => 1))
  exact one_ne_zero impossible
abbrev NonseparableGroupWithSeparableStoneCech := p379_l08

end Wilansky.TopologyForAnalysis.Appendix
