import Kinsey.TopologyOfSurfaces.Chapter04.QuotientCharts
import Kinsey.TopologyOfSurfaces.Chapter09.ThreeSphere

namespace Kinsey.TopologyOfSurfaces.Chapter07
open Chapter04 Chapter09
noncomputable section

lemma contractTwoSphere {x : Chapter02.UnitTwoSphere} (p : Path x x) :
    p.Homotopic (Path.refl x) := by
  letI := roundSphereLoops (n := 2) (by decide) x
  exact ((p201_l08 x).2 _ _).mp (Subsingleton.elim _ _)

theorem p172_l22_homotopy (x : Sky) (p : Path x x) : p.Homotopic (Path.refl x) := by
  let e := globeCoordinates
  obtain ⟨H⟩ := contractTwoSphere (p.map e.continuous)
  refine ⟨{
    toFun := fun u => e.symm (H u)
    continuous_toFun := e.symm.continuous.comp H.toHomotopy.continuous
    map_zero_left := fun s => ?_
    map_one_left := fun s => ?_
    prop' := fun t s hs => ?_ }⟩
  · exact (congrArg e.symm (H.toHomotopy.apply_zero s)).trans (e.symm_apply_apply (p s))
  · exact (congrArg e.symm (H.toHomotopy.apply_one s)).trans (e.symm_apply_apply x)
  · rcases hs with rfl | h
    · exact (congrArg e.symm (H.source t)).trans ((e.symm_apply_apply x).trans p.source.symm)
    · rw [Set.mem_singleton_iff] at h
      subst s
      exact (congrArg e.symm (H.target t)).trans ((e.symm_apply_apply x).trans p.target.symm)
abbrev EverySphereLoopContracts := p172_l22_homotopy

end
end Kinsey.TopologyOfSurfaces.Chapter07
