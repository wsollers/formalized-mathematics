import Wilansky.TopologyForAnalysis.Chapter13.WeakCompactness
import Wilansky.TopologyForAnalysis.Chapter13.Ascoli

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter13
open Set Topology TopologicalSpace
variable {X Y : Type*} [TopologicalSpace X] [CompactSpace X] [MetricSpace Y] [CompactSpace Y]
  {S : Set C(X,Y)}

lemma pointInducing (common : Equicontinuous (fun f : S => ⇑f.val)) :
    IsInducing (fun f : S => ⇑f.val) := by
  constructor
  exact ((theorem_13_3_2 common).1.trans (compactInduced (fun f : S => f.val))).symm

theorem problem_13_4_110_a (common : Equicontinuous (fun f : S => ⇑f.val)) :
    (IsCompact S ↔ IsCountablyCompact S) ∧ (IsCompact S ↔ IsSeqCompact S) := by
  have induce := pointInducing common
  rw [isCompact_iff_compactSpace,isCountablyCompact_iff_countablyCompactSpace,
    isSeqCompact_iff_seqCompactSpace,← isCompact_univ_iff,← isCountablyCompact_univ_iff,
    ← isSeqCompact_univ_iff,induce.isCompact_iff,induce.isCountablyCompact_iff,induce.isSeqCompact_iff]
  exact theorem_13_4_3_a (by rintro _ ⟨g,_,rfl⟩; exact g.val.continuous)
abbrev EquicontinuousCompactOpenEquivalence := @problem_13_4_110_a -- 318:34-35 | Equicontinuity transfers the absolute pointwise compactness equivalences to compact-open.
theorem problem_13_4_110_b (common : Equicontinuous (fun f : S => ⇑f.val)) :
    (IsCompact (closure S) ↔ IsCountablyCompact (closure S)) ∧
    (IsCompact (closure S) ↔ IsSeqCompact (closure S)) := by
  have regular : Continuous (fun f : C(X,Y) => ⇑f) := continuous_pi fun x => continuous_eval_const x
  exact problem_13_4_110_a (Equicontinuous.closure' (u := fun f : C(X,Y) => ⇑f) common regular)
abbrev EquicontinuousCompactOpenRelativeEquivalence := @problem_13_4_110_b -- 318:34-35 | Equicontinuity extends to compact-open closure, giving the relative equivalences too. | Equicontinuous.closure'

theorem example_13_4_1 [T2Space X]
    (closed : IsClosed[PointTopology (fun f : C(X,Y) => ⇑f)] S)
    (common : Equicontinuous (fun f : S => ⇑f.val))
    (values : ∀ x, IsCompact (valuesAt S x)) :
    let read := fun f : S => ⇑f.val
    @SeqCompactSpace S (PointTopology read) ∧ @SeqCompactSpace S (CompactTests read) ∧
      @SeqCompactSpace S (TestTopology read {K | IsCompact K}) := by
  have regular : Continuous (fun f : C(X,Y) => ⇑f) := continuous_pi fun x => continuous_eval_const x
  have closedCompact : IsClosed S := closed.mono regular.le_induced
  have compact := (theorem_13_3_4 closedCompact).mpr ⟨common,values⟩
  have sequential := isSeqCompact_iff_seqCompactSpace.mp
    ((problem_13_4_110_a common).2.mp compact)
  obtain ⟨point,uniform⟩ := theorem_13_3_2 common
  dsimp only
  rw [← uniform,← point,show PointTopology (fun f : S => ⇑f.val) = (inferInstance : TopologicalSpace S)
    from (pointInducing common).eq_induced.symm]
  exact ⟨sequential,sequential,sequential⟩
abbrev SequentialCompactnessInThreeTopologies := @example_13_4_1 -- 317:3-13 | Ascoli and pointwise compactness imply sequential compactness in all three topologies on this family.

end Wilansky.TopologyForAnalysis.Chapter13
