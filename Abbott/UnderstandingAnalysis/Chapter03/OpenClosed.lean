import Mathlib.Topology.DerivedSet
import Mathlib.Topology.Instances.Irrational
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Monotone
import Mathlib.Topology.MetricSpace.ProperSpace.Real
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.Instances.CantorSet

namespace Abbott.UnderstandingAnalysis.Chapter03
open Set Filter Metric
open scoped Topology

abbrev RationalPoints : Set ℝ := range ((↑) : ℚ → ℝ)

theorem theorem_P100L067 (x ε : ℝ) : ball x ε = Ioo (x-ε) (x+ε) := Real.ball_eq_Ioo x ε
abbrev NeighborhoodInterval := @theorem_P100L067

theorem definition_3_2_1 (A : Set ℝ) : IsOpen A ↔ ∀ x ∈ A, ∃ ε > 0, ball x ε ⊆ A := isOpen_iff
abbrev OpenNeighborhoodCriterion := @definition_3_2_1

theorem example_3_2_2_i : IsOpen (univ : Set ℝ) ∧ IsOpen (∅ : Set ℝ) := ⟨isOpen_univ,isOpen_empty⟩
abbrev EmptyAndUniversalOpen := @example_3_2_2_i

theorem example_3_2_2_ii (a b : ℝ) : IsOpen (Ioo a b) := isOpen_Ioo
abbrev OpenIntervals := @example_3_2_2_ii

theorem theorem_3_2_3_i {ι : Type*} (A : ι → Set ℝ) (h : ∀ i, IsOpen (A i)) : IsOpen (⋃ i, A i) := isOpen_iUnion h
abbrev OpenUnions := @theorem_3_2_3_i

theorem theorem_3_2_3_ii {ι : Type*} [Finite ι] (A : ι → Set ℝ) (h : ∀ i, IsOpen (A i)) :
    IsOpen (⋂ i, A i) := isOpen_iInter_of_finite h
abbrev FiniteOpenIntersections := @theorem_3_2_3_ii

theorem definition_3_2_4 (A : Set ℝ) (x : ℝ) : x ∈ derivedSet A ↔
    ∀ ε > 0, ∃ y ∈ ball x ε ∩ A, y ≠ x := by
  rw [mem_derivedSet,accPt_iff_nhds]
  refine ⟨fun h ε hε => h _ (ball_mem_nhds x hε), fun h U hU => ?_⟩
  obtain ⟨ε,hε,hs⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨y,⟨hy,ha⟩,hne⟩ := h ε hε
  exact ⟨y,⟨hs hy,ha⟩,hne⟩
abbrev LimitPointNeighborhoods := @definition_3_2_4

theorem theorem_3_2_5 (A : Set ℝ) (x : ℝ) : x ∈ derivedSet A ↔
    ∃ u : ℕ → ℝ, (∀ n, u n ∈ A ∧ u n ≠ x) ∧ Tendsto u atTop (𝓝 x) := by
  rw [mem_derivedSet,accPt_principal_iff_clusterPt,← mem_closure_iff_clusterPt,
    mem_closure_iff_seq_limit]
  rfl
abbrev LimitPointSequences := @theorem_3_2_5

theorem definition_3_2_6 (A : Set ℝ) (x : ℝ) : x ∈ A \ derivedSet A ↔ x ∈ A ∧ ¬ AccPt x (𝓟 A) := Iff.rfl
abbrev IsolatedPointCriterion := @definition_3_2_6

theorem definition_3_2_7 (A : Set ℝ) : IsClosed A ↔ derivedSet A ⊆ A := isClosed_iff_derivedSet_subset A
abbrev ClosedLimitPointCriterion := @definition_3_2_7

theorem theorem_3_2_8 (A : Set ℝ) : IsClosed A ↔ ∀ u : ℕ → ℝ, (∀ n, u n ∈ A) → CauchySeq u →
    ∃ x ∈ A, Tendsto u atTop (𝓝 x) := by
  constructor
  · intro h u hu hc
    obtain ⟨x,hx⟩ := cauchySeq_tendsto_of_complete hc
    exact ⟨x,h.mem_of_tendsto hx (Eventually.of_forall hu),hx⟩
  · intro h
    refine IsSeqClosed.isClosed fun u x hu hx => ?_
    obtain ⟨y,hy,hlim⟩ := h u hu hx.cauchySeq
    exact (tendsto_nhds_unique hlim hx) ▸ hy
abbrev ClosedCauchyCriterion := @theorem_3_2_8

theorem example_3_2_9_ii (a b : ℝ) : IsClosed (Icc a b) := isClosed_Icc
abbrev ClosedIntervals := @example_3_2_9_ii

theorem DenseLimitPoints {A : Set ℝ} (h : Dense A) : derivedSet A = univ := by
  refine eq_univ_of_forall fun x => (definition_3_2_4 A x).2 fun ε hε => ?_
  obtain ⟨y,hy,ha⟩ := h.inter_open_nonempty (Ioo x (x+ε)) isOpen_Ioo
    (nonempty_Ioo.mpr (by linarith))
  exact ⟨y,⟨by rw [Real.ball_eq_Ioo]; exact ⟨by linarith [hy.1],hy.2⟩,ha⟩,hy.1.ne'⟩

theorem example_3_2_9_iii : derivedSet RationalPoints = univ := DenseLimitPoints Rat.denseRange_cast
abbrev RationalLimitPoints := @example_3_2_9_iii

theorem theorem_3_2_10 (x : ℝ) : ∃ u : ℕ → ℝ, (∀ n, u n ∈ RationalPoints ∧ u n ≠ x) ∧ Tendsto u atTop (𝓝 x) :=
  (theorem_3_2_5 _ _).1 (by rw [example_3_2_9_iii]; trivial)
abbrev RationalSequenceApproximation := @theorem_3_2_10

theorem theorem_P103L034 (x : ℝ) : ∃ u : ℕ → ℝ, (∀ n, Irrational (u n) ∧ u n ≠ x) ∧ Tendsto u atTop (𝓝 x) :=
  (theorem_3_2_5 {y | Irrational y} x).1 (by rw [DenseLimitPoints dense_irrational]; trivial)
abbrev IrrationalSequenceApproximation := @theorem_P103L034

theorem definition_3_2_11 (A : Set ℝ) : closure A = A ∪ derivedSet A := closure_eq_self_union_derivedSet A
abbrev ClosureByLimitPoints := @definition_3_2_11

theorem theorem_3_2_12 (A : Set ℝ) : IsClosed (closure A) ∧ A ⊆ closure A ∧
    ∀ F, IsClosed F → A ⊆ F → closure A ⊆ F :=
  ⟨isClosed_closure,subset_closure,fun _ h hs => closure_minimal hs h⟩
abbrev LeastClosedSuperset := @theorem_3_2_12

theorem theorem_3_2_13 (A : Set ℝ) : (IsOpen A ↔ IsClosed Aᶜ) ∧ (IsClosed A ↔ IsOpen Aᶜ) :=
  ⟨isClosed_compl_iff.symm,isOpen_compl_iff.symm⟩
abbrev ComplementDuality := @theorem_3_2_13

theorem theorem_3_2_14_i {ι : Type*} [Finite ι] (A : ι → Set ℝ) (h : ∀ i, IsClosed (A i)) :
    IsClosed (⋃ i, A i) := isClosed_iUnion_of_finite h
abbrev FiniteClosedUnions := @theorem_3_2_14_i

theorem theorem_3_2_14_ii {ι : Type*} (A : ι → Set ℝ) (h : ∀ i, IsClosed (A i)) :
    IsClosed (⋂ i, A i) := isClosed_iInter h
abbrev ClosedIntersections := @theorem_3_2_14_ii

end Abbott.UnderstandingAnalysis.Chapter03
