import Wilansky.TopologyForAnalysis.Chapter07.SequentialProducts
import Wilansky.TopologyForAnalysis.Chapter06.SimpleExtensions

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter07
open Set Filter Function Topology TopologicalSpace Chapter06

abbrev BinaryCube := ℝ → Bool
def thin (background : Bool) : Set BinaryCube :=
  {f | {i | f i ≠ background}.Countable}

private theorem thinDense (b : Bool) : Dense (thin b) := by
  classical
  intro point
  apply mem_closure_iff_nhds.2
  intro U near
  obtain ⟨indices, few, forces⟩ := p119_l36 near
  let mask := fun i => if i ∈ indices then point i else b
  exact ⟨mask, forces mask (fun i selected => if_pos selected),
    few.countable.mono fun i changed => Classical.byContradiction fun outside =>
      changed (if_neg outside)⟩

private theorem thinSequential (b : Bool) : IsSeqCompact (thin b) := by
  classical
  intro terms inside
  let used := ⋃ n, {i | terms n i ≠ b}
  have small : used.Countable := countable_iUnion (fun n => inside n)
  letI : Countable used := small
  haveI : SeqCompactSpace (used → Bool) := theorem_7_4_2
  obtain ⟨limit, indices, increasing, converges⟩ :=
    SeqCompactSpace.tendsto_subseq (fun n (i : used) => terms n i.val)
  let extend := fun i => if member : i ∈ used then limit ⟨i,member⟩ else b
  refine ⟨extend, small.mono (fun i changed => Classical.byContradiction fun outside =>
    changed (dif_neg outside)), indices, increasing, tendsto_pi_nhds.2 ?_⟩
  intro i
  by_cases member : i ∈ used
  · rw [show extend i = _ from dif_pos member]
    exact tendsto_pi_nhds.1 converges ⟨i,member⟩
  · rw [show extend i = b from dif_neg member]
    exact tendsto_const_nhds.congr' (.of_forall fun n => Eq.symm
      (Classical.byContradiction fun changed => member (mem_iUnion.2 ⟨indices n, changed⟩)))

private theorem allTrueOutside : (fun _ : ℝ => true) ∉ thin false := by
  simpa [thin] using (not_countable_univ (α := ℝ))

theorem p154_l09 : T2Space BinaryCube ∧ IsSeqCompact (thin false) ∧
    IsCountablyCompact (thin false) ∧ ¬ IsClosed (thin false) ∧ ¬ IsCompact (thin false) := by
  have notClosed : ¬ IsClosed (thin false) := fun closed =>
    allTrueOutside (closed.closure_eq ▸ thinDense false _)
  exact ⟨inferInstance, thinSequential false, (thinSequential false).isCountablyCompact,
    notClosed, fun compact => notClosed compact.isClosed⟩
abbrev NonclosedSequentiallyAndCountablyCompactSubset := p154_l09

theorem p144_l09_converses :
    (CompactSpace (ℝ → unitInterval) ∧ CountablyCompactSpace (ℝ → unitInterval) ∧
      ¬ SeqCompactSpace (ℝ → unitInterval)) ∧
    (SeqCompactSpace ↥(thin false) ∧ CountablyCompactSpace ↥(thin false) ∧
      ¬ CompactSpace ↥(thin false)) := by
  have large := example_7_4_2 (I := ℝ) Cardinal.mk_real.ge
  exact ⟨⟨large.2.2.1, problem_7_4_201 _, large.2.2.2⟩,
    isSeqCompact_iff_seqCompactSpace.1 p154_l09.2.1,
    isCountablyCompact_iff_countablyCompactSpace.1 p154_l09.2.2.1,
    fun compact => p154_l09.2.2.2.2 (isCompact_iff_compactSpace.2 compact)⟩
abbrev CompactAndSequentiallyCompactAreIncomparable := p144_l09_converses

abbrev mixedCube := ↥(thin false ∪ thin true)
def light : Set mixedCube := Subtype.val ⁻¹' thin false

private theorem denseTrace (b : Bool) : Dense (Subtype.val ⁻¹' thin b : Set mixedCube) := by
  intro x
  rw [closure_subtype]
  apply closure_mono _ (thinDense b x.val)
  intro y member
  have accepted : y ∈ thin false ∪ thin true := by cases b; exact .inl member; exact .inr member
  exact ⟨⟨y, accepted⟩, member, rfl⟩

private theorem disjointThin : Disjoint (thin false) (thin true) := by
  apply disjoint_left.2
  intro point sparse dense
  change {i | point i ≠ false}.Countable at sparse
  change {i | point i ≠ true}.Countable at dense
  apply not_countable_univ (α := ℝ)
  apply (sparse.union dense).mono
  intro i _
  cases value : point i <;> simp [value]

def mixedTopology := SimpleExtension (inferInstance : TopologicalSpace mixedCube) light

theorem p154_l10 : @T2Space mixedCube mixedTopology ∧
    @SeqCompactSpace mixedCube mixedTopology ∧ @CountablyCompactSpace mixedCube mixedTopology ∧
    ¬ @RegularSpace mixedCube mixedTopology := by
  have nonopen : ¬ IsOpen light := by
    intro opened
    obtain ⟨x, first, second⟩ := (denseTrace true).inter_open_nonempty light opened
      ⟨⟨fun _ => false, .inl (by simp [thin])⟩, by simp [light, thin]⟩
    exact disjoint_left.1 disjointThin first second
  have sequential : @SeqCompactSpace mixedCube mixedTopology := by
    apply (@isSeqCompact_univ_iff mixedCube mixedTopology).mp
    intro sequence _
    let project := fun n => (sequence n).val
    have frequent : ∃ᶠ n in atTop, project n ∈ thin false ∨ project n ∈ thin true :=
      (Eventually.of_forall fun n => (sequence n).property).frequently
    obtain ⟨b, often⟩ : ∃ b, ∃ᶠ n in atTop, project n ∈ thin b := by
      rcases frequently_or_distrib.1 frequent with left | right
      · exact ⟨false, left⟩
      · exact ⟨true, right⟩
    obtain ⟨first, rising, inside⟩ := extraction_of_frequently_atTop often
    obtain ⟨point, belongs, second, increasing, limit⟩ :=
      thinSequential b (x := project ∘ first) inside
    have accepted : point ∈ thin false ∪ thin true := by
      cases b; exact .inl belongs; exact .inr belongs
    let x : mixedCube := ⟨point, accepted⟩
    have original : Tendsto (sequence ∘ (first ∘ second)) atTop (𝓝 x) :=
      tendsto_subtype_rng.2 limit
    refine ⟨x, trivial, first ∘ second, rising.comp increasing, ?_⟩
    cases b
    · rw [mixedTopology, p111_l31 (show x ∈ light from belongs), tendsto_inf]
      exact ⟨original, tendsto_principal.2 (.of_forall fun n => inside (second n))⟩
    · rw [mixedTopology, p111_l37 (show x ∉ light from
        fun left => disjoint_left.1 disjointThin left belongs)]
      exact original
  exact ⟨t2Space_antitone inf_le_left (inferInstance : T2Space mixedCube), sequential,
    @p144_l09 mixedCube mixedTopology (.inr sequential), p111_l26 (denseTrace false) nonopen⟩
abbrev SequentiallyCompactHausdorffNonregularExtension := p154_l10

abbrev enlargedCube := ↥(insert (fun _ : ℝ => true) (thin false))
abbrev sparsePoint := ↥(thin false)
def tip : enlargedCube := ⟨fun _ => true, mem_insert _ _⟩
def liftSparse (x : sparsePoint) : enlargedCube := ⟨x.val, Or.inr x.property⟩

private theorem enlargedSequential : SeqCompactSpace enlargedCube := by
  apply isSeqCompact_iff_seqCompactSpace.1
  intro terms inside
  have frequent : ∃ᶠ n in atTop, terms n = tip.val ∨ terms n ∈ thin false :=
    (Eventually.of_forall inside).frequently
  rcases frequently_or_distrib.1 frequent with repeated | sparse
  · obtain ⟨indices, increasing, constant⟩ := extraction_of_frequently_atTop repeated
    exact ⟨tip.val, tip.property, indices, increasing,
      tendsto_const_nhds.congr' (.of_forall fun n => (constant n).symm)⟩
  obtain ⟨point, belongs, indices, increasing, limit⟩ :=
    (thinSequential false).subseq_of_frequently_in sparse
  exact ⟨point, .inr belongs, indices, increasing, limit⟩

theorem p154_l10_regular : RegularSpace (enlargedCube × sparsePoint) ∧
    SeqCompactSpace (enlargedCube × sparsePoint) ∧
    CountablyCompactSpace (enlargedCube × sparsePoint) ∧
    ¬ NormalSpace (enlargedCube × sparsePoint) := by
  classical
  haveI := enlargedSequential
  haveI : SeqCompactSpace sparsePoint := isSeqCompact_iff_seqCompactSpace.1 (thinSequential false)
  haveI sequential : SeqCompactSpace (enlargedCube × sparsePoint) := by
    constructor
    intro terms _
    obtain ⟨x, first, rises, firstLimit⟩ := SeqCompactSpace.tendsto_subseq (fun n => (terms n).1)
    obtain ⟨y, second, increases, secondLimit⟩ :=
      SeqCompactSpace.tendsto_subseq (fun n => (terms (first n)).2)
    exact ⟨(x,y), trivial, first ∘ second, rises.comp increases,
      (firstLimit.comp increases.tendsto_atTop).prodMk_nhds secondLimit⟩
  refine ⟨inferInstance, sequential, inferInstance, fun normal => ?_⟩
  let edge := {p : enlargedCube × sparsePoint | p.1 = tip}
  let diag := {p : enlargedCube × sparsePoint | p.1.val = p.2.val}
  have closedEdge : IsClosed edge := isClosed_eq continuous_fst continuous_const
  have closedDiag : IsClosed diag := isClosed_eq
    (continuous_subtype_val.comp continuous_fst) (continuous_subtype_val.comp continuous_snd)
  have apart : Disjoint edge diag := by
    apply disjoint_left.2
    intro p equal same
    have impossible : tip.val = p.2.val := (congrArg Subtype.val
      (show p.1 = tip from equal)).symm.trans same
    apply allTrueOutside
    change tip.val ∈ thin false
    rw [impossible]
    exact p.2.property
  obtain ⟨U, V, openU, openV, along, diagonalInside, disjoint⟩ :=
    normal_separation closedEdge closedDiag apart
  have step (y : sparsePoint) :
      ∃ z : sparsePoint, (liftSparse z, y) ∈ U ∧ ∀ i, y.val i = true → z.val i = true := by
    have near := (openU.preimage (continuous_id.prodMk (continuous_const (y := y)))).mem_nhds
      (show tip ∈ (fun a => (a, y)) ⁻¹' U from along (show (tip,y) ∈ edge from rfl))
    rw [nhds_subtype_eq_comap, mem_comap] at near
    obtain ⟨N, around, included⟩ := near
    obtain ⟨F, few, forces⟩ := p119_l36 around
    let z : BinaryCube := fun i => if i ∈ F then true else y.val i
    have sparse : z ∈ thin false := by
      apply (few.countable.union (show {i | y.val i ≠ false}.Countable from y.property)).mono
      intro i different
      by_cases inside : i ∈ F
      · exact .inl inside
      · exact .inr (by simpa [z, inside] using different)
    exact ⟨⟨z, sparse⟩, included (forces z fun i member => if_pos member),
      fun i present => by simp [z, present]⟩
  choose advance hits retains using step
  let start : sparsePoint := ⟨fun _ => false, by simp [thin]⟩
  let chain : ℕ → sparsePoint := Nat.rec start (fun _ current => advance current)
  obtain ⟨z, indices, increasing, limit⟩ := SeqCompactSpace.tendsto_subseq chain
  have shifted : Tendsto (fun k => chain (indices k + 1)) atTop (𝓝 z) := by
    apply tendsto_subtype_rng.2
    apply tendsto_pi_nhds.2
    intro i
    have coord := tendsto_pi_nhds.1 (tendsto_subtype_rng.1 limit) i
    have eventuallySame : ∀ᶠ k in atTop, (chain (indices k)).val i = z.val i :=
      coord.eventually (eventually_mem_set.2 ((isOpen_discrete {z.val i}).mem_nhds rfl))
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventuallySame, (tendsto_add_atTop_nat 1).eventually eventuallySame]
      with k current next
    have propagate (m n : ℕ) (later : m ≤ n) (present : (chain m).val i = true) :
        (chain n).val i = true := by
      induction n, later using Nat.le_induction with
      | base => exact present
      | succ n _ previous => exact retains (chain n) i previous
    cases color : z.val i
    · cases value : (chain (indices k+1)).val i
      · rfl
      have impossible := propagate _ (indices (k+1)) (increasing (Nat.lt_succ_self k)) value
      exact False.elim (Bool.false_ne_true ((next.trans color).symm.trans impossible))
    · exact (retains (chain (indices k)) i (current.trans color)).symm
  have lifted : Tendsto (fun k => liftSparse (chain (indices k+1))) atTop (𝓝 (liftSparse z)) := by
    have projected := tendsto_subtype_rng.1 shifted
    apply tendsto_subtype_rng.2
    exact projected
  have joint := lifted.prodMk_nhds limit
  obtain ⟨k, inside⟩ := (joint.eventually (eventually_mem_set.2
    (openV.mem_nhds (diagonalInside (show (liftSparse z,z) ∈ diag from rfl))))).exists
  exact disjoint_left.1 disjoint (hits (chain (indices k))) inside
abbrev RegularSequentiallyCompactNonnormalProduct := p154_l10_regular

end Wilansky.TopologyForAnalysis.Chapter07
