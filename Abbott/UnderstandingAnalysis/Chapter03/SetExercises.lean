import Abbott.UnderstandingAnalysis.Chapter03.Compact
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Topology.DiscreteSubset
import Mathlib.Topology.GDelta.MetrizableSpace

namespace Abbott.UnderstandingAnalysis.Chapter03
open Set Filter Metric
open scoped Topology

theorem exercise_3_2_1_a {ι : Type*} [Finite ι] (U : ι → Set ℝ) (ho : ∀ i, IsOpen (U i))
    (x : ℝ) (hx : ∀ i, x ∈ U i) : ∃ ε > 0, ∀ i, ball x ε ⊆ U i := by
  obtain ⟨ε,hε,h⟩ := (definition_3_2_1 _).mp (theorem_3_2_3_ii U ho) x (mem_iInter.mpr hx)
  exact ⟨ε,hε,fun i => h.trans (iInter_subset _ i)⟩
abbrev FiniteCommonRadius := @exercise_3_2_1_a

theorem exercise_3_2_1_b : ∃ U : ℕ → Set ℝ, (∀ n, IsOpen (U n)) ∧ (⋂ n, U n) = {0} := by
  obtain ⟨U,hU,he⟩ := (isClosed_singleton (x := (0:ℝ))).isGδ.eq_iInter_nat
  exact ⟨U,hU,he.symm⟩
abbrev CountableOpenIntersectionSingleton := @exercise_3_2_1_b

theorem exercise_3_2_3_a : ¬ IsOpen RationalPoints ∧ ¬ IsClosed RationalPoints := by
  constructor
  · intro h
    obtain ⟨x,hx,hi⟩ := dense_irrational.inter_open_nonempty _ h (range_nonempty _)
    exact hi hx
  · intro h
    exact irrational_sqrt_two (show Real.sqrt 2 ∈ RationalPoints from
      (definition_3_2_7 _).mp h (by rw [example_3_2_9_iii]; trivial))
abbrev RationalsNeither := @exercise_3_2_3_a

theorem exercise_3_2_3_c : IsOpen ({0}ᶜ : Set ℝ) ∧ (0:ℝ) ∈ derivedSet ({0}ᶜ : Set ℝ) ∧
    ¬ IsClosed ({0}ᶜ : Set ℝ) := by
  have h := DenseLimitPoints (dense_compl_singleton (0:ℝ))
  have hm : (0:ℝ) ∈ derivedSet ({0}ᶜ : Set ℝ) := by rw [h]; trivial
  exact ⟨isClosed_singleton.isOpen_compl,hm,fun hc => (definition_3_2_7 _).mp hc hm rfl⟩
abbrev PuncturedRealLine := @exercise_3_2_3_c

theorem exercise_3_2_4_a (A : Set ℝ) (hn : A.Nonempty) (hb : BddAbove A) : sSup A ∈ closure A :=
  csSup_mem_closure hn hb
abbrev SupremumInClosure := @exercise_3_2_4_a

theorem exercise_3_2_4_b (A : Set ℝ) (ho : IsOpen A) (hb : BddAbove A) : sSup A ∉ A := by
  intro hx
  obtain ⟨ε,hε,hs⟩ := (definition_3_2_1 _).mp ho _ hx
  rw [Real.ball_eq_Ioo] at hs
  have h := le_csSup hb (hs (show sSup A + ε/2 ∈ Ioo (sSup A-ε) (sSup A+ε)
    from ⟨by linarith,by linarith⟩))
  linarith
abbrev OpenSupremumExcluded := @exercise_3_2_4_b

theorem exercise_3_2_5 (A : Set ℝ) : IsClosed A ↔ ∀ u : ℕ → ℝ, (∀ n, u n ∈ A) → CauchySeq u →
    ∃ x ∈ A, Tendsto u atTop (𝓝 x) := theorem_3_2_8 A
abbrev CauchyExercise := @exercise_3_2_5

theorem exercise_3_2_6_a : ∃ U : Set ℝ, IsOpen U ∧ RationalPoints ⊆ U ∧ U ≠ univ := by
  refine ⟨{Real.sqrt 2}ᶜ,isClosed_singleton.isOpen_compl,fun x hx he => ?_,by simp⟩
  exact irrational_sqrt_two ((show x = Real.sqrt 2 from he) ▸ hx)
abbrev ProperOpenContainingRationals := @exercise_3_2_6_a

theorem exercise_3_2_6_b : ∃ F : ℕ → Set ℝ, Antitone F ∧ (∀ n, IsClosed (F n) ∧ (F n).Nonempty) ∧
    (⋂ n, F n) = ∅ := by
  refine ⟨fun n => Ici (n:ℝ),fun _ _ h => Ici_subset_Ici.mpr (by exact_mod_cast h),
    fun _ => ⟨isClosed_Ici,nonempty_Ici⟩,eq_empty_iff_forall_notMem.mpr fun x hx => ?_⟩
  obtain ⟨n,hn⟩ := exists_nat_gt x
  exact hn.not_ge (mem_iInter.mp hx n)
abbrev NestedClosedEscape := @exercise_3_2_6_b

theorem exercise_3_2_6_c (U : Set ℝ) (ho : IsOpen U) (hn : U.Nonempty) : (U ∩ RationalPoints).Nonempty :=
  (show Dense RationalPoints from Rat.denseRange_cast).inter_open_nonempty U ho hn
abbrev RationalInOpen := @exercise_3_2_6_c

theorem exercise_3_2_6_e : IsClosed cantorSet := isClosed_cantorSet
abbrev ClosedCantorExercise := @exercise_3_2_6_e

theorem exercise_3_2_7_a (A : Set ℝ) : IsClosed (derivedSet A) := isClosed_derivedSet A
abbrev ClosedDerivedSet := @exercise_3_2_7_a

theorem exercise_3_2_7_b (A : Set ℝ) : derivedSet (A ∪ derivedSet A) = derivedSet A ∧
    IsClosed (closure A) ∧ ∀ F, IsClosed F → A ⊆ F → closure A ⊆ F :=
  ⟨by rw [← definition_3_2_11,derivedSet_closure],isClosed_closure,(theorem_3_2_12 A).2.2⟩
abbrev ClosureAddsNoLimitPoints := @exercise_3_2_7_b

theorem exercise_3_2_8_a (A B : Set ℝ) : IsClosed (closure (A ∪ B)) := isClosed_closure
abbrev ClosureUnionClosed := @exercise_3_2_8_a

theorem exercise_3_2_8_b (A B : Set ℝ) (ha : IsOpen A) (hb : IsClosed B) : IsOpen (A \ B) :=
  ha.inter hb.isOpen_compl
abbrev OpenMinusClosed := @exercise_3_2_8_b

theorem exercise_3_2_8_c (A B : Set ℝ) (ha : IsOpen A) (hb : IsClosed B) : IsOpen (Aᶜ ∪ B)ᶜ :=
  (ha.isClosed_compl.union hb).isOpen_compl
abbrev ComplementClosedUnion := @exercise_3_2_8_c

theorem exercise_3_2_8_d (A B : Set ℝ) (hb : IsClosed B) : IsClosed ((A ∩ B) ∪ (Aᶜ ∩ B)) := by
  rwa [← union_inter_distrib_right,union_compl_self,univ_inter]
abbrev ClosedPartitionUnion := @exercise_3_2_8_d

theorem exercise_3_2_8_e (A : Set ℝ) : (closure A)ᶜ ∩ closure Aᶜ = (closure A)ᶜ := by
  exact inter_eq_self_of_subset_left ((compl_subset_compl.mpr subset_closure).trans subset_closure)
abbrev ExteriorAndComplementClosure := @exercise_3_2_8_e

theorem exercise_3_2_9_a {ι : Type*} (E : ι → Set ℝ) :
    (⋃ i, E i)ᶜ = ⋂ i, (E i)ᶜ ∧ (⋂ i, E i)ᶜ = ⋃ i, (E i)ᶜ :=
  ⟨compl_iUnion E,compl_iInter E⟩
abbrev GeneralDeMorgan := @exercise_3_2_9_a

theorem exercise_3_2_9_b {ι : Type*} (E : ι → Set ℝ) (h : ∀ i, IsClosed (E i)) :
    IsClosed (⋂ i, E i) ∧ (Finite ι → IsClosed (⋃ i, E i)) := by
  constructor
  · rw [← isOpen_compl_iff,compl_iInter]
    exact isOpen_iUnion fun i => (h i).isOpen_compl
  · intro hfin
    rw [← isOpen_compl_iff,compl_iUnion]
    exact isOpen_iInter_of_finite fun i => (h i).isOpen_compl
abbrev ClosedFamiliesByDuality := @exercise_3_2_9_b

theorem DiscreteIsolated (A : Set ℝ) : IsDiscrete (A \ derivedSet A) := by
  refine isDiscrete_iff_forall_mem_exists_isOpen.mpr fun x hx => ?_
  have hn := mt (definition_3_2_4 A x).2 hx.2
  push Not at hn
  obtain ⟨ε,hε,he⟩ := hn
  refine ⟨ball x ε,isOpen_ball,eq_singleton_iff_unique_mem.mpr ⟨⟨mem_ball_self hε,hx⟩,?_⟩⟩
  exact fun y hy => he y ⟨hy.1,hy.2.1⟩

theorem exercise_3_2_10_iii (A : Set ℝ) : (A \ derivedSet A).Countable :=
  (isLindelof_iff_lindelofSpace.mpr inferInstance).countable_of_isDiscrete (DiscreteIsolated A)
abbrev CountablyManyIsolated := @exercise_3_2_10_iii

theorem exercise_3_3_12 (A : Set ℝ) (hb : Bornology.IsBounded A) (hi : A.Infinite) : (derivedSet A).Nonempty := by
  by_contra! he
  have hc := (definition_3_2_7 A).2 (by simp [he])
  exact hi ((exercise_3_3_3 _ hc hb).finite (by simpa [he] using DiscreteIsolated A))
abbrev BoundedInfiniteLimitPoint := @exercise_3_3_12

theorem exercise_3_2_10_i (A : Set ℝ) (h : A ⊆ Icc 0 1) (hi : A.Infinite) : (derivedSet A).Nonempty :=
  exercise_3_3_12 A (isCompact_Icc.isBounded.subset h) hi
abbrev BoundedInfiniteCannotBeWithoutLimits := @exercise_3_2_10_i

theorem exercise_3_2_11_a (A B : Set ℝ) : closure (A ∪ B) = closure A ∪ closure B := closure_union
abbrev BinaryClosureUnion := @exercise_3_2_11_a

theorem exercise_3_2_11_b : ∃ A : ℚ → Set ℝ, closure (⋃ q, A q) ≠ ⋃ q, closure (A q) := by
  refine ⟨fun q => {(q:ℝ)},?_⟩
  simp only [isClosed_singleton.closure_eq]
  have he : (⋃ q : ℚ, {(q:ℝ)}) = RationalPoints := by ext; simp [RationalPoints]
  rw [he]
  exact fun h => exercise_3_2_3_a.2 (h ▸ isClosed_closure)
abbrev InfiniteClosureUnionFails := @exercise_3_2_11_b

theorem exercise_3_2_13 (A : Set ℝ) : IsClopen A ↔ A = ∅ ∨ A = univ := isClopen_iff
abbrev RealClopenSets := @exercise_3_2_13

theorem exercise_3_2_14_a (A : Set ℝ) : (IsClosed A ↔ closure A = A) ∧ (IsOpen A ↔ interior A = A) :=
  ⟨⟨IsClosed.closure_eq,fun h => h ▸ isClosed_closure⟩,
    ⟨IsOpen.interior_eq,fun h => h ▸ isOpen_interior⟩⟩
abbrev FixedClosureInterior := @exercise_3_2_14_a

theorem exercise_3_2_14_b (A : Set ℝ) : (closure A)ᶜ = interior Aᶜ ∧ (interior A)ᶜ = closure Aᶜ :=
  ⟨interior_compl.symm,closure_compl.symm⟩
abbrev InteriorClosureDuality := @exercise_3_2_14_b

end Abbott.UnderstandingAnalysis.Chapter03
