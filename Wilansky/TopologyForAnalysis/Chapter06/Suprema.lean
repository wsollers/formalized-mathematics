import Wilansky.TopologyForAnalysis.Chapter03.Arithmetic
import Wilansky.TopologyForAnalysis.Chapter04.Hereditary
import Wilansky.TopologyForAnalysis.Chapter05.CompactMaps
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Metrizable.Basic

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter06
open Set Filter Topology TopologicalSpace
variable {X I D : Type*}

abbrev p109_l21 (spaces : I → TopologicalSpace X) := ⨅ i, spaces i
abbrev SupTopology := @p109_l21

theorem p109_l24 (spaces : I → TopologicalSpace X) :
    generateFrom (⋃ i, {U | IsOpen[spaces i] U}) = SupTopology spaces :=
  generateFrom_iUnion_isOpen _
abbrev GenerateFromAllOpens := @p109_l24

theorem p110_l08 (spaces : I → TopologicalSpace X) (candidate : TopologicalSpace X) :
    candidate ≤ SupTopology spaces ↔ ∀ i, candidate ≤ spaces i := le_iInf_iff
abbrev LeastCommonRefinement := @p110_l08

theorem example_6_2_1 {B : Set (Set ℝ)} (basis : IsTopologicalBasis B) :
    generateFrom (preimage (Prod.snd : ℝ × ℝ → ℝ) '' B) ⊓
    generateFrom (preimage (Prod.fst : ℝ × ℝ → ℝ) '' B) =
      (inferInstance : TopologicalSpace (ℝ × ℝ)) := by
  rw [← induced_generateFrom_eq, ← induced_generateFrom_eq, ← basis.eq_generateFrom,
    inf_comm] <;> rfl
abbrev PlaneFromStripBases := @example_6_2_1

theorem p110_l23 (point : ℝ × ℝ) (N : Set (ℝ × ℝ)) (near : N ∈ 𝓝 point) :
    ∃ radius > (0 : ℝ), (Prod.fst ⁻¹' Metric.ball point.1 radius) ∩
      (Prod.snd ⁻¹' Metric.ball point.2 radius) ⊆ N := by
  obtain ⟨radius,positive,inside⟩ := Metric.mem_nhds_iff.mp near
  refine ⟨radius,positive,fun y member => inside ?_⟩
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
  exact ⟨member.1, member.2⟩
abbrev NeighborhoodContainsOpenSquare := p110_l23

theorem theorem_6_2_1_filter (spaces : I → TopologicalSpace X) (F : Filter X) (x : X) :
    F ≤ @nhds X (SupTopology spaces) x ↔ ∀ i, F ≤ @nhds X (spaces i) x := by
  rw [SupTopology, p109_l21, nhds_iInf, le_iInf_iff]
abbrev FilterConvergesInEachTopology := @theorem_6_2_1_filter

theorem theorem_6_2_1_net [Preorder D] [IsDirectedOrder D] [Nonempty D]
    (spaces : I → TopologicalSpace X) (net : D → X) (x : X) :
    Tendsto net atTop (@nhds X (SupTopology spaces) x) ↔
      ∀ i, Tendsto net atTop (@nhds X (spaces i) x) :=
  theorem_6_2_1_filter spaces (map net atTop) x
abbrev NetConvergesInEachTopology := @theorem_6_2_1_net

theorem remark_6_2_1 (spaces : I → TopologicalSpace X) (x : X) (N : Set X)
    (near : N ∈ @nhds X (SupTopology spaces) x) :
    ∃ parts : Set (Set X), parts.Finite ∧ (∀ U ∈ parts, ∃ i, IsOpen[spaces i] U) ∧
      x ∈ ⋂₀ parts ∧ ⋂₀ parts ⊆ N := by
  letI := SupTopology spaces
  obtain ⟨_,⟨parts,⟨finite,chosen⟩,rfl⟩,member,inside⟩ :=
    (isTopologicalBasis_of_subbasis (p109_l24 spaces).symm).mem_nhds_iff.mp near
  exact ⟨parts,finite,fun _ hu => mem_iUnion.mp (chosen hu),member,inside⟩
abbrev FiniteIntersectionRefinement := @remark_6_2_1

theorem pseudoFamily {Y : ℕ → Type*} [spaces : ∀ i, TopologicalSpace (Y i)]
    [∀ i, PseudoMetrizableSpace (Y i)] (tests : ∀ i, X → Y i) :
    @PseudoMetrizableSpace X (SupTopology fun i => induced (tests i) (spaces i)) := by
  letI := SupTopology fun i => induced (tests i) (spaces i)
  haveI : PseudoMetrizableSpace (∀ i, Y i) := by
    letI := fun i => pseudoMetrizableSpaceUniformity (Y i)
    haveI := fun i => pseudoMetrizableSpaceUniformity_countably_generated (Y i)
    infer_instance
  exact (inducing_iInf_to_pi tests).pseudoMetrizableSpace

theorem theorem_6_2_2 (spaces : ℕ → TopologicalSpace X)
    (compatible : ∀ i, @PseudoMetrizableSpace X (spaces i)) :
    @PseudoMetrizableSpace X (SupTopology spaces) := by
  have identityFamily : (fun i => induced (id : X → X) (spaces i)) = spaces :=
    funext fun i => @induced_id X (spaces i)
  have diagonal := @pseudoFamily X (fun _ => X) spaces compatible (fun _ => id)
  rw [identityFamily] at diagonal
  exact diagonal
abbrev CountableSupPseudometrizable := @theorem_6_2_2

theorem p111_l05 (distances : ℕ → X → X → ℝ)
    (valid : ∀ n, Chapter02.IsSemimetric (distances n)) :
    Chapter02.IsSemimetric (Chapter03.CombinedDistance distances) ∧
    ∀ {D : Type*} [Preorder D] [IsDirectedOrder D] [Nonempty D] (net : D → X) (x : X),
      Tendsto net atTop (@nhds X (Chapter02.DistanceTopology
        (Chapter03.CombinedDistance distances)) x) ↔
      Tendsto net atTop (@nhds X (SupTopology fun n =>
        Chapter02.DistanceTopology (distances n)) x) := by
  refine ⟨Chapter03.problem_3_5_101_a valid,?_⟩
  intro D order directed inhabited net x
  rw [theorem_6_2_1_net]
  exact Chapter03.problem_3_5_101_b valid net x
abbrev WeightedSupDistance := @p111_l05

abbrev problem_6_2_1 :=
  example_6_2_1 Real.isTopologicalBasis_Ioo_rat
abbrev RationalStripsSuffice := problem_6_2_1

variable {spaces : Set (TopologicalSpace X)} {fine coarse : TopologicalSpace X}

theorem problem_6_2_2 (maximum : IsLeast spaces fine) : sInf spaces = fine :=
  maximum.csInf_eq
abbrev SupWithLargestMember := @problem_6_2_2

theorem problem_6_2_3 (member : fine ∈ spaces) (stronger : fine < coarse) :
    sInf spaces = sInf (spaces \ {coarse}) := by
  refine le_antisymm (sInf_le_sInf diff_subset) (le_sInf fun t ht => ?_)
  by_cases same : t = coarse
  · subst t
    exact (sInf_le (show fine ∈ spaces \ {coarse} from ⟨member,stronger.ne⟩)).trans stronger.le
  exact sInf_le ⟨ht,same⟩
abbrev RemoveRedundantTopology := @problem_6_2_3

def problem_6_2_4_def (family : Set (TopologicalSpace X)) := sInf (upperBounds family)
abbrev InfTopology := @problem_6_2_4_def
theorem problem_6_2_4_a (family : Set (TopologicalSpace X)) :
    (upperBounds family).Nonempty ∧ IsLUB family (InfTopology family) :=
  ⟨⟨⊤,fun _ _ => le_top⟩,⟨fun _ member => le_sInf fun _ bound => bound member,
    fun _ bound => sInf_le bound⟩⟩
abbrev GreatestCommonCoarsening := @problem_6_2_4_a
theorem problem_6_2_4_b (family : Set (TopologicalSpace X)) (U : Set X) :
    IsOpen[InfTopology family] U ↔ ∀ t ∈ family, IsOpen[t] U := by
  rw [(problem_6_2_4_a family).2.unique (isLUB_sSup family), isOpen_sSup_iff]
abbrev InfOpensAreCommonOpens := @problem_6_2_4_b

theorem problem_6_2_5 (sequence : ℕ → TopologicalSpace X)
    (compatible : ∀ n, @PseudoMetrizableSpace X (sequence n)) (index : ℕ)
    (metric : @MetrizableSpace X (sequence index)) :
    @MetrizableSpace X (SupTopology sequence) := by
  letI := SupTopology sequence
  haveI := theorem_6_2_2 sequence compatible
  haveI : T2Space X := t2Space_antitone (iInf_le sequence index)
    (@t2Space_of_metrizableSpace X (sequence index) metric)
  infer_instance
abbrev MetricMemberMakesMetricSup := @problem_6_2_5

theorem problem_6_2_6 (sequence : ℕ → TopologicalSpace X)
    (countable : ∀ n, @FirstCountableTopology X (sequence n)) :
    @FirstCountableTopology X (SupTopology sequence) := by
  refine @FirstCountableTopology.mk X (SupTopology sequence) fun x => ?_
  rw [SupTopology, p109_l21, nhds_iInf]
  haveI : ∀ n, IsCountablyGenerated (@nhds X (sequence n) x) :=
    fun n => @FirstCountableTopology.nhds_generated_countable X (sequence n) (countable n) x
  infer_instance
abbrev CountableSupFirstCountable := @problem_6_2_6

theorem problem_6_2_104_a (family : Set (TopologicalSpace X)) :
    (⋃ t ∈ family, {U | IsOpen[t] U}) ⊆ {U | IsOpen[sInf family] U} :=
  iUnion₂_subset fun _ member _ opened => sInf_le member _ opened
abbrev SupIncludesEveryOpen := @problem_6_2_104_a

theorem problem_6_2_105 (first : @T1Space X fine) (second : @T1Space X coarse) :
    @T1Space X (fine ⊔ coarse) := by
  have cofiniteBound (topology : TopologicalSpace X) (closedPoints : @T1Space X topology) :
      topology ≤ .cofinite := by
    letI := topology
    haveI := closedPoints
    exact Chapter04.problem_4_1_5
  exact t1Space_antitone (sup_le (cofiniteBound fine first) (cofiniteBound coarse second))
    (Chapter04.p067_l08 X)
abbrev InfPreservesClosedPoints := @problem_6_2_105

theorem problem_6_2_106_a (separated : @T2Space X (fine ⊔ coarse))
    (F : Filter X) [F.NeBot] {x y : X} (first : F ≤ @nhds X fine x)
    (second : F ≤ @nhds X coarse y) : x = y := by
  letI := fine ⊔ coarse
  exact tendsto_nhds_unique (tendsto_id.mono_right (first.trans (nhds_mono le_sup_left)))
    (tendsto_id.mono_right (second.trans (nhds_mono le_sup_right)))
abbrev CommonHausdorffInfDeterminesLimit := @problem_6_2_106_a

theorem problem_6_2_107_a (different : fine ≠ coarse)
    (left : @T2Space X fine) (right : @T2Space X coarse) :
    ¬ @CompactSpace X (fine ⊓ coarse) :=
  fun compact => different ((Chapter05.p104_l14 inf_le_left compact left).symm.trans
    (Chapter05.p104_l14 inf_le_right compact right))
abbrev DistinctHausdorffSupNotCompact := @problem_6_2_107_a
theorem problem_6_2_107_b (different : fine ≠ coarse)
    (left : @CompactSpace X fine) (right : @CompactSpace X coarse) :
    ¬ @T2Space X (fine ⊔ coarse) := by
  intro separated
  have leftEq : fine = fine ⊔ coarse := Chapter05.p104_l14 le_sup_left left separated
  have rightEq : coarse = fine ⊔ coarse := Chapter05.p104_l14 le_sup_right right separated
  exact different (leftEq.trans rightEq.symm)
abbrev DistinctCompactInfNotHausdorff := @problem_6_2_107_b

end Wilansky.TopologyForAnalysis.Chapter06
