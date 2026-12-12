import Rudin.PrinciplesOfMathematicalAnalysis.Chapter02.ExercisesSeparability

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter02
open Filter Topology Set

def exercise_2_27_condensation {X : Type*} [MetricSpace X] (E : Set X) (p : X) : Prop :=
  ∀ r > 0, ¬ (Metric.ball p r ∩ E).Countable
abbrev CondensationPoint := @exercise_2_27_condensation

theorem helper_condensation_nhds {X : Type*} [MetricSpace X] (E : Set X) (p : X) :
    exercise_2_27_condensation E p ↔ ∀ U ∈ 𝓝 p, ¬ (U ∩ E).Countable := by
  constructor
  · intro h U hU hc
    obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp hU
    exact h r hr (hc.mono (inter_subset_inter_left _ hs))
  · intro h r hr
    exact h _ (Metric.ball_mem_nhds p hr)
abbrev CondensationViaAllNeighborhoods := @helper_condensation_nhds

theorem helper_condensation_kernel {X : Type*} [MetricSpace X] [SecondCountableTopology X]
    (E : Set X) : Perfect {p | exercise_2_27_condensation E p} ∧
      (E \ {p | exercise_2_27_condensation E p}).Countable := by
  obtain ⟨b,hbc,_,hb⟩ := TopologicalSpace.exists_countable_basis X
  let v := {U ∈ b | (U ∩ E).Countable}
  let W := ⋃ U ∈ v, U
  have hw : IsOpen W := isOpen_biUnion (fun U hU => hb.isOpen hU.1)
  have hc : (W ∩ E).Countable := by
    simp only [W,iUnion_inter]
    exact Countable.biUnion (hbc.mono (sep_subset _ _)) (fun U hU => hU.2)
  have heq : {p | exercise_2_27_condensation E p} = Wᶜ := by
    ext p
    rw [mem_setOf_eq,helper_condensation_nhds]
    constructor
    · intro h hp
      obtain ⟨U,hU,hpU⟩ := mem_iUnion₂.mp hp
      exact h U ((hb.isOpen hU.1).mem_nhds hpU) hU.2
    · intro h U hU hct
      obtain ⟨V,hV,hpV,hVU⟩ := hb.mem_nhds_iff.mp hU
      exact h (mem_iUnion₂.mpr ⟨V,⟨hV,hct.mono (inter_subset_inter_left _ hVU)⟩,hpV⟩)
  rw [heq]
  constructor
  · refine ⟨hw.isClosed_compl,?_⟩
    rw [preperfect_iff_nhds]
    intro p hp U hU
    have hunc : ¬ (U ∩ Wᶜ).Countable := by
      intro hct
      have hp' : exercise_2_27_condensation E p := by rwa [← heq] at hp
      apply (helper_condensation_nhds E p).mp hp' U hU
      apply (hct.union hc).mono
      intro x hx
      by_cases hxW : x ∈ W
      · exact Or.inr ⟨hxW,hx.2⟩
      · exact Or.inl ⟨hx.1,hxW⟩
    by_contra! h
    exact hunc ((countable_singleton p).mono h)
  · exact hc.mono (by intro x hx; exact ⟨by simpa using hx.2,hx.1⟩)
abbrev CondensationKernelIsPerfectWithCountableRemainder := @helper_condensation_kernel

theorem exercise_2_27 {k : ℕ} (E : Set (EuclideanSpace ℝ (Fin k)))
    (hE : definition_2_4_uncountable E) :
    definition_2_18h {p | exercise_2_27_condensation E p} ∧
    definition_2_4_at_most_countable (E \ {p | exercise_2_27_condensation E p} : Set _) ∧
    {p | exercise_2_27_condensation E p}.Nonempty := by
  obtain ⟨hp,hc⟩ := helper_condensation_kernel E
  refine ⟨(helper_perfect_iff _).mpr hp,(helper_at_most_countable_iff _).mpr hc.to_subtype,?_⟩
  by_contra h
  have he : {p | exercise_2_27_condensation E p} = ∅ := not_nonempty_iff_eq_empty.mp h
  rw [he,sdiff_empty] at hc
  exact (helper_uncountable_iff E).mp hE hc.to_subtype
abbrev CondensationPointsFormPerfectSetWithCountableRemainder := @exercise_2_27

theorem exercise_2_28 {X : Type*} [MetricSpace X]
    (hX : exercise_2_22_separable X) (E : Set X) (hE : definition_2_18d E) :
    ∃ P C : Set X, definition_2_18h P ∧ definition_2_4_at_most_countable C ∧ E = P ∪ C := by
  letI := helper_source_separable hX
  obtain ⟨C,P,hC,hP,he⟩ := exists_countable_union_perfect_of_isClosed ((helper_closed_iff E).mp hE)
  exact ⟨P,C,(helper_perfect_iff P).mpr hP,(helper_at_most_countable_iff C).mpr hC.to_subtype,
    he.trans (union_comm C P)⟩
abbrev ClosedSeparableMetricSetsSplitIntoPerfectAndCountableParts := @exercise_2_28

theorem exercise_2_28_isolated {k : ℕ} (E : Set (EuclideanSpace ℝ (Fin k)))
    (hc : definition_2_4_countable E) (hE : definition_2_18d E) :
    ∃ p ∈ E, ¬ definition_2_18b E p := by
  by_contra! h
  have hp : definition_2_18h E := ⟨hE,h⟩
  have hi := ((helper_countable_iff E).mp hc).2
  have hn : E.Nonempty := Set.infinite_coe_iff.mp hi |>.nonempty
  exact (helper_uncountable_iff E).mp (theorem_2_43 E hp hn) ((helper_countable_iff E).mp hc).1
abbrev CountablyInfiniteClosedEuclideanSetHasIsolatedPoint := @exercise_2_28_isolated

end Rudin.PrinciplesOfMathematicalAnalysis.Chapter02
