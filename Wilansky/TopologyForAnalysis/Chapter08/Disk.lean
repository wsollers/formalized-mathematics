import Wilansky.TopologyForAnalysis.Chapter08.Comparison

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter08
open Set Topology Metric OnePoint

abbrev openDisk := ball (0 : ℂ) 1
abbrev closedDisk := closedBall (0 : ℂ) 1
def diskInclusion : openDisk → closedDisk := Set.inclusion ball_subset_closedBall

theorem problem_8_4_2_disk : HausdorffCompactification diskInclusion := by
  have inside : openDisk ⊆ closedDisk := ball_subset_closedBall
  refine ⟨⟨isCompact_iff_compactSpace.mp (isCompact_closedBall _ _),
    IsEmbedding.inclusion inside,(denseRange_inclusion_iff inside).mpr ?_⟩,inferInstance⟩
  exact (closure_ball _ one_ne_zero).ge
abbrev OpenDiskDenseInClosedDisk := problem_8_4_2_disk

theorem problem_8_4_2 :
    Dominates diskInclusion ((↑) : openDisk → OnePoint openDisk) ∧
      ¬ Dominates ((↑) : openDisk → OnePoint openDisk) diskInclusion := by
  haveI : LocallyCompactSpace (↥openDisk) := isOpen_ball.locallyCompactSpace
  let east : closedDisk := ⟨1,by simp [closedDisk]⟩
  let west : closedDisk := ⟨-1,by simp [closedDisk]⟩
  have boundary (p : closedDisk) (unit : ‖p.val‖ = 1) : p ∉ range diskInclusion := by
    rintro ⟨x,rfl⟩
    change ‖x.val‖ = 1 at unit
    have inside : dist x.val 0 < 1 := x.property
    rw [dist_zero_right] at inside
    exact inside.ne unit
  have missing := boundary east (by simp [east])
  haveI : NoncompactSpace (↥openDisk) := not_compactSpace_iff.mp fun compact =>
    missing ((isCompact_range problem_8_4_2_disk.1.2.1.continuous).isClosed.closure_subset
      (problem_8_4_2_disk.1.2.2 east))
  refine ⟨theorem_8_4_2_a problem_8_4_2_disk,?_⟩
  rintro ⟨h,onto,agrees⟩
  have only (p : closedDisk) (absent : p ∉ range diskInclusion) : h ∞ = p := by
    obtain ⟨q,rfl⟩ := onto p
    induction q using OnePoint.rec with
    | infty => rfl
    | coe x => exact (absent ⟨x,(congrFun agrees x).symm⟩).elim
  have equal := (only east missing).symm.trans (only west (boundary west (by simp [west])))
  have impossible : (1 : ℂ) = -1 := congrArg Subtype.val equal
  norm_num at impossible
abbrev DiskStrictlyDominatesSphereCompactification := problem_8_4_2

end Wilansky.TopologyForAnalysis.Chapter08
