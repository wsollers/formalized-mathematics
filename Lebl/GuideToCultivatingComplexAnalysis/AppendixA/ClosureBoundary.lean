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

/-- Proposition A.2.18. The whole space is one closed superset.
Their intersection is closed by Proposition A.2.7 and contains
S. If S is closed it is itself a member of the family. -/
theorem proposition_A_2_18 (S : Set X) :
    IsClosed (closure S) ∧ S ⊆ closure S ∧ (IsClosed S → closure S = S) := by
  let family := {T : Set X | IsClosed T ∧ S ⊆ T}
  have whole : Set.univ ∈ family := ⟨isClosed_univ, Set.subset_univ _⟩
  have contains : S ⊆ ⋂₀ family := by
    intro x member
    apply Set.mem_sInter.mpr
    intro T inFamily
    exact inFamily.2 member
  rw [CloseByIntersection S]
  refine ⟨?_, contains, ?_⟩
  · change IsClosed (⋂₀ family)
    rw [Set.sInter_eq_iInter]
    exact (LawsOfClosedSets (fun _ : Unit => Set.univ) (fun T : family => T.val)
      (fun _ => whole.1) (fun T => T.property.1)).2.2.1
  · intro closed
    apply Set.Subset.antisymm _ contains
    intro x member
    exact Set.mem_sInter.mp member S ⟨closed, Set.Subset.rfl⟩
abbrev ClosureProperties := @proposition_A_2_18 -- 243:23-28

/-- Example A.2.19. Every closed superset of (0,1) contains
both endpoints, since a ball around either endpoint meets the
open interval. The closed interval is itself such a superset. -/
theorem example_A_2_19 :
    closure (Set.Ioo (0 : ℝ) 1) = Set.Icc 0 1 ∧
      ∀ T : Set ℝ, IsClosed T → Set.Ioo 0 1 ⊆ T → 0 ∈ T ∧ 1 ∈ T := by
  have endpoints (T : Set ℝ) (closed : IsClosed T) (contains : Set.Ioo 0 1 ⊆ T) :
      0 ∈ T ∧ 1 ∈ T := by
    have outside := (OpenAndClosedCriteria T).2.mp closed
    have balls := (OpenAndClosedCriteria Tᶜ).1.mp outside
    constructor
    · by_contra missing
      obtain ⟨r, positive, disjoint⟩ := balls 0 missing
      obtain ⟨t, above, below⟩ := exists_between (lt_min positive zero_lt_one)
      have near : t ∈ Metric.ball 0 r := by
        rw [(SymmetricIntervals 0 r).1, zero_sub, zero_add]
        exact ⟨(neg_lt_zero.mpr positive).trans above, (lt_min_iff.mp below).1⟩
      exact disjoint near (contains ⟨above, (lt_min_iff.mp below).2⟩)
    · by_contra missing
      obtain ⟨r, positive, disjoint⟩ := balls 1 missing
      obtain ⟨t, above, below⟩ := exists_between (max_lt zero_lt_one (sub_lt_self 1 positive))
      have near : t ∈ Metric.ball 1 r := by
        rw [(SymmetricIntervals 1 r).1]
        exact ⟨(max_lt_iff.mp above).2, below.trans (lt_add_of_pos_right _ positive)⟩
      exact disjoint near (contains ⟨(max_lt_iff.mp above).1, below⟩)
  refine ⟨?_, endpoints⟩
  rw [CloseByIntersection]
  apply Set.Subset.antisymm
  · intro x member
    have closed := (RealIntervalsAndRays (zero_lt_one : (0 : ℝ) < 1)).2.2.2.1
    exact Set.mem_sInter.mp member (Set.Icc 0 1) ⟨closed, Set.Ioo_subset_Icc_self⟩
  · rintro x ⟨lower, upper⟩
    apply Set.mem_sInter.mpr
    rintro T ⟨closed, contains⟩
    obtain ⟨left, right⟩ := endpoints T closed contains
    rcases lower.eq_or_lt with rfl | above
    · exact left
    rcases upper.eq_or_lt with rfl | below
    · exact right
    exact contains ⟨above, below⟩
abbrev CloseOpenUnitInterval := @example_A_2_19 -- 243:29-30

end Lebl.GuideToCultivatingComplexAnalysis.AppendixA
