import Rudin.PrinciplesOfMathematicalAnalysis.Chapter02.MetricSpaces
import Mathlib.Topology.Order.Monotone

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter02
open Filter Topology

theorem theorem_2_22 {I X : Type*} (E : I → Set X) : (⋃ i, E i)ᶜ = ⋂ i, (E i)ᶜ := Set.compl_iUnion E
abbrev ComplementOfUnionIsIntersectionOfComplements := @theorem_2_22

theorem theorem_2_23 {X : Type*} [MetricSpace X] (E : Set X) :
    definition_2_18f E ↔ definition_2_18d Eᶜ := by
  rw [helper_open_iff,helper_closed_iff,isClosed_compl_iff]
abbrev OpenExactlyWhenComplementClosed := @theorem_2_23

theorem corollary_2_23 {X : Type*} [MetricSpace X] (E : Set X) :
    definition_2_18d E ↔ definition_2_18f Eᶜ := by
  rw [helper_open_iff,helper_closed_iff,isOpen_compl_iff]
abbrev ClosedExactlyWhenComplementOpen := @corollary_2_23

theorem theorem_2_24a {I X : Type*} [MetricSpace X] (G : I → Set X)
    (hG : ∀ i, definition_2_18f (G i)) : definition_2_18f (⋃ i, G i) :=
  (helper_open_iff _).mpr (isOpen_iUnion (fun i => (helper_open_iff _).mp (hG i)))
abbrev ArbitraryUnionOfOpenSetsIsOpen := @theorem_2_24a

theorem theorem_2_24b {I X : Type*} [MetricSpace X] (F : I → Set X)
    (hF : ∀ i, definition_2_18d (F i)) : definition_2_18d (⋂ i, F i) :=
  (helper_closed_iff _).mpr (isClosed_iInter (fun i => (helper_closed_iff _).mp (hF i)))
abbrev ArbitraryIntersectionOfClosedSetsIsClosed := @theorem_2_24b

theorem theorem_2_24c {I X : Type*} [Finite I] [MetricSpace X] (G : I → Set X)
    (hG : ∀ i, definition_2_18f (G i)) : definition_2_18f (⋂ i, G i) :=
  (helper_open_iff _).mpr (isOpen_iInter_of_finite (fun i => (helper_open_iff _).mp (hG i)))
abbrev FiniteIntersectionOfOpenSetsIsOpen := @theorem_2_24c

theorem theorem_2_24d {I X : Type*} [Finite I] [MetricSpace X] (F : I → Set X)
    (hF : ∀ i, definition_2_18d (F i)) : definition_2_18d (⋃ i, F i) :=
  (helper_closed_iff _).mpr (isClosed_iUnion_of_finite (fun i => (helper_closed_iff _).mp (hF i)))
abbrev FiniteUnionOfClosedSetsIsClosed := @theorem_2_24d

theorem complement_intersection {I X : Type*} (F : I → Set X) : (⋂ i, F i)ᶜ = ⋃ i, (F i)ᶜ :=
  Set.compl_iInter F
abbrev ComplementOfIntersectionIsUnionOfComplements := @complement_intersection

def example_2_25_intervals (n : ℕ) : Set ℝ := Set.Ioo (-1/((n : ℝ)+1)) (1/((n : ℝ)+1))
abbrev ShrinkingReciprocalIntervals := @example_2_25_intervals

theorem example_2_25_intersection : (⋂ n, example_2_25_intervals n) = {0} := by
  ext x
  simp only [Set.mem_iInter,Set.mem_singleton_iff]
  constructor
  · intro hx
    by_contra hn
    have hx0 : 0 < |x| := abs_pos.mpr hn
    obtain ⟨n,hn⟩ := exists_nat_gt (1/|x|)
    have hsmall : (1 : ℝ)/((n : ℝ)+1) < |x| := by
      apply (div_lt_iff₀ (by positivity : (0 : ℝ)<n+1)).mpr
      have ht := (div_lt_iff₀ hx0).mp hn
      nlinarith
    have hh := hx n
    change -1/((n:ℝ)+1)<x ∧ x<1/((n:ℝ)+1) at hh
    have hh' : |x|<1/((n:ℝ)+1) := abs_lt.mpr ⟨by simpa only [neg_div] using hh.1,hh.2⟩
    linarith
  · rintro rfl n
    constructor
    · exact div_neg_of_neg_of_pos (by norm_num) (by positivity)
    · positivity
abbrev ShrinkingOpenIntervalsIntersectInSingleton := @example_2_25_intersection

theorem example_2_25_open_counterexample :
    (∀ n, IsOpen (example_2_25_intervals n)) ∧ ¬IsOpen (⋂ n, example_2_25_intervals n) := by
  refine ⟨fun _ => isOpen_Ioo,?_⟩
  rw [example_2_25_intersection]
  intro h
  have ha := h.preperfect 0 (Set.mem_singleton 0)
  exact Set.Infinite.of_accPt ha (Set.finite_singleton 0)
abbrev InfiniteIntersectionOfOpenSetsNeedNotBeOpen := @example_2_25_open_counterexample

theorem example_2_25_closed_counterexample :
    (∀ n, IsClosed (example_2_25_intervals n)ᶜ) ∧ ¬IsClosed (⋃ n, (example_2_25_intervals n)ᶜ) := by
  refine ⟨fun _ => isOpen_Ioo.isClosed_compl,?_⟩
  rw [← complement_intersection,isClosed_compl_iff]
  exact example_2_25_open_counterexample.2
abbrev InfiniteUnionOfClosedSetsNeedNotBeClosed := @example_2_25_closed_counterexample

def definition_2_26_derived {X : Type*} [MetricSpace X] (E : Set X) : Set X :=
  {p | definition_2_18b E p}
abbrev SetOfLimitPoints := @definition_2_26_derived

def definition_2_26 {X : Type*} [MetricSpace X] (E : Set X) : Set X := E ∪ definition_2_26_derived E
abbrev ClosureByAdjoiningLimitPoints := @definition_2_26

theorem helper_closure_iff {X : Type*} [MetricSpace X] (E : Set X) : definition_2_26 E = closure E := by
  ext p
  simp only [definition_2_26,definition_2_26_derived,Set.mem_union,Set.mem_setOf_eq,
    helper_limit_point_iff,mem_closure_iff_clusterPt,clusterPt_principal]
abbrev SourceClosureAgreesWithMathlib := @helper_closure_iff

theorem theorem_2_27a {X : Type*} [MetricSpace X] (E : Set X) : definition_2_18d (definition_2_26 E) := by
  rw [helper_closed_iff,helper_closure_iff]; exact isClosed_closure
abbrev ClosureIsClosed := @theorem_2_27a

theorem theorem_2_27b {X : Type*} [MetricSpace X] (E : Set X) :
    E = definition_2_26 E ↔ definition_2_18d E := by
  rw [helper_closed_iff,helper_closure_iff,eq_comm,closure_eq_iff_isClosed]
abbrev SetEqualsClosureExactlyWhenClosed := @theorem_2_27b

theorem theorem_2_27c {X : Type*} [MetricSpace X] (E F : Set X) (hEF : E ⊆ F)
    (hF : definition_2_18d F) : definition_2_26 E ⊆ F := by
  rw [helper_closure_iff]
  exact closure_minimal hEF ((helper_closed_iff F).mp hF)
abbrev ClosureContainedInEveryClosedSuperset := @theorem_2_27c

theorem closure_is_smallest_closed_superset {X : Type*} [MetricSpace X] (E : Set X) :
    IsLeast {F : Set X | E ⊆ F ∧ definition_2_18d F} (definition_2_26 E) := by
  refine ⟨⟨?_,theorem_2_27a E⟩,?_⟩
  · rw [helper_closure_iff]; exact subset_closure
  · intro F hF; exact theorem_2_27c E F hF.1 hF.2
abbrev ClosureIsSmallestClosedSuperset := @closure_is_smallest_closed_superset

theorem theorem_2_28 (E : Set ℝ) (hne : E.Nonempty) (hb : BddAbove E) :
    sSup E ∈ definition_2_26 E ∧ (definition_2_18d E → sSup E ∈ E) := by
  rw [helper_closure_iff]
  have h := csSup_mem_closure hne hb
  refine ⟨h,?_⟩
  intro hc
  simpa only [((helper_closed_iff E).mp hc).closure_eq] using h
abbrev SupremumBelongsToClosureAndToClosedSet := @theorem_2_28

theorem theorem_2_28_approximation (E : Set ℝ) (hne : E.Nonempty) (hb : BddAbove E)
    (hnot : sSup E ∉ E) (h : ℝ) (hh : 0 < h) : ∃ x ∈ E, sSup E-h < x ∧ x < sSup E := by
  obtain ⟨x,hx,hl⟩ := exists_lt_of_lt_csSup hne (show sSup E-h < sSup E by linarith)
  refine ⟨x,hx,hl,lt_of_le_of_ne (le_csSup hb hx) ?_⟩
  intro he; exact hnot (he ▸ hx)
abbrev SupremumOutsideSetIsApproachedStrictlyFromBelow := @theorem_2_28_approximation

end Rudin.PrinciplesOfMathematicalAnalysis.Chapter02
