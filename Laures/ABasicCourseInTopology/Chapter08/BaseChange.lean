import Laures.ABasicCourseInTopology.Chapter08.Lifting
import Laures.ABasicCourseInTopology.Chapter08.Operations

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter08
open Chapter02
open scoped unitInterval
variable {X B T : Type*} [TopologicalSpace X] [TopologicalSpace B] [TopologicalSpace T]
  {p : C(X,B)} {f g : C(T,B)}

def transportPullback (coveringMap : Covering p) (homotopy : f.Homotopy g) : C(FiberProduct f p,FiberProduct g p) := by
  let baseHomotopy : C(I × FiberProduct f p,B) := ⟨fun z => homotopy (z.1,z.2.val.1),by fun_prop⟩
  have initialCondition (z : FiberProduct f p) : baseHomotopy (0,z) = p z.val.2 := (homotopy.apply_zero _).trans z.property
  let liftedHomotopy := coveringMap.liftHomotopy baseHomotopy (rightProjection f p) initialCondition
  exact ⟨fun z => ⟨(z.val.1,liftedHomotopy (1,z)),(homotopy.apply_one z.val.1).symm.trans
    (congrFun (coveringMap.liftHomotopy_lifts baseHomotopy (rightProjection f p) initialCondition) (1,z)).symm⟩,
    (continuous_subtype_val.fst.prodMk (liftedHomotopy.continuous.comp (continuous_const.prodMk
      continuous_id))).subtype_mk _⟩

lemma reversePullbackTransport (coveringMap : Covering p) (homotopy : f.Homotopy g) :
    Function.LeftInverse (transportPullback coveringMap homotopy.symm) (transportPullback coveringMap homotopy) := by
  intro z
  let basePath : C(I,B) := ⟨fun t => homotopy (t,z.val.1),by fun_prop⟩
  let startProjects := (homotopy.apply_zero z.val.1).trans z.property
  let liftedPath := coveringMap.liftPath basePath z.val.2 startProjects
  let reverseTime : C(I,I) := ⟨unitInterval.symm,unitInterval.continuous_symm⟩
  have reverseStart : basePath.comp reverseTime 0 = p (liftedPath 1) := by
    simpa [reverseTime] using (congrFun (coveringMap.liftPath_lifts basePath z.val.2 startProjects) 1).symm
  have reverseLift : liftedPath.comp reverseTime = coveringMap.liftPath (basePath.comp reverseTime) (liftedPath 1) reverseStart :=
    (coveringMap.eq_liftPath_iff' _).mpr ⟨funext fun t => congrFun (coveringMap.liftPath_lifts ..) (reverseTime t),
      by simp [reverseTime]⟩
  apply Subtype.ext
  refine Prod.ext rfl ?_
  change coveringMap.liftPath (basePath.comp reverseTime) (liftedPath 1) reverseStart 1 = z.val.2
  rw [← reverseLift,ContinuousMap.comp_apply,show reverseTime 1 = 0 from unitInterval.symm_one]
  exact coveringMap.liftPath_zero ..

theorem exercise_8_4_144 (coveringMap : Covering p) (homotopic : f.Homotopic g) :
    ∃ e : FiberProduct f p ≃ₜ FiberProduct g p, BaseChange p g ∘ e = BaseChange p f := by
  obtain ⟨homotopy⟩ := homotopic
  refine ⟨⟨⟨transportPullback coveringMap homotopy,transportPullback coveringMap homotopy.symm,reversePullbackTransport coveringMap homotopy,?_⟩,
    (transportPullback coveringMap homotopy).continuous,(transportPullback coveringMap homotopy.symm).continuous⟩,rfl⟩
  have rightInverse := reversePullbackTransport coveringMap homotopy.symm
  rwa [ContinuousMap.Homotopy.symm_symm] at rightInverse
abbrev HomotopicPullbacks := @exercise_8_4_144

end Laures.ABasicCourseInTopology.Chapter08
