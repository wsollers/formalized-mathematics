import Lebl.GuideToCultivatingComplexAnalysis.AppendixA.Balls

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.AppendixA

variable {X : Type*} [MetricSpace X]

/-- Definition A.2.17. A closed superset cannot exclude a point
whose every ball meets S. Conversely, if a ball misses S, its
complement is a closed superset excluding the center. -/
theorem definition_A_2_17 (S : Set X) :
    closure S = ⋂₀ {T : Set X | IsClosed T ∧ S ⊆ T} := by
  ext x
  rw [Metric.mem_closure_iff, Set.mem_sInter]
  constructor
  · intro meets T conditions
    obtain ⟨closed, contains⟩ := conditions
    by_contra outside
    have openComplement := (OpenAndClosedCriteria T).2.mp closed
    obtain ⟨r, positive, inside⟩ :=
      (OpenAndClosedCriteria _).1.mp openComplement x outside
    obtain ⟨y, member, near⟩ := meets r positive
    rw [dist_comm] at near
    exact inside (Metric.mem_ball.mpr near) (contains member)
  · intro every r positive
    by_contra misses
    have closed := (BallMarginAndClosedBall x positive).1.isClosed_compl
    have contains : S ⊆ (Metric.ball x r)ᶜ := by
      intro y member near
      rw [Metric.mem_ball, dist_comm] at near
      exact misses ⟨y, member, near⟩
    exact every _ ⟨closed, contains⟩ (Metric.mem_ball_self positive)
abbrev CloseByIntersection := @definition_A_2_17 -- 243:16-21

end Lebl.GuideToCultivatingComplexAnalysis.AppendixA
