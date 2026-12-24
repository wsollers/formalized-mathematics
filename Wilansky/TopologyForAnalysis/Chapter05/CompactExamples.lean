import Wilansky.TopologyForAnalysis.Chapter05.LocalCompactness
import Wilansky.TopologyForAnalysis.Chapter04.UniqueSequences
import Mathlib.Topology.Order.IsLUB
import Mathlib.Order.Interval.Set.Infinite

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter05
open Set Filter Topology TopologicalSpace Chapter01 Chapter02 Chapter03 Chapter04
variable {X : Type*}

theorem problem_5_4_5_a : Continuous[⊥,inferInstance] (id : ℝ → ℝ) ∧
    ¬ @IsClosedMap ℝ ℝ ⊥ inferInstance id := by
  refine ⟨continuous_id_of_le bot_le,fun closed => ?_⟩
  have discreteClosed : IsClosed[⊥] (Iio (0 : ℝ)) :=
    (@isOpen_compl_iff ℝ (Iio 0) ⊥).mp trivial
  have usualClosed := closed (Iio 0) discreteClosed
  rw [image_id] at usualClosed
  have zeroLimit : (0 : ℝ) ∈ closure (Iio 0) := by
    rw [closure_Iio]
    exact mem_Iic.mpr le_rfl
  exact lt_irrefl (0 : ℝ) (mem_Iio.mp (usualClosed.closure_subset zeroLimit))
abbrev NoncompactSourceMayNotGiveClosedMap := problem_5_4_5_a

private theorem discrete_ne_usual : ⊥ ≠ (inferInstance : TopologicalSpace ℝ) := by
  intro equal
  have openZero : IsOpen[⊥] ({0} : Set ℝ) := trivial
  rw [equal] at openZero
  exact not_isOpen_singleton (0 : ℝ) openZero

theorem problem_5_4_5_b : Function.Injective (id : ℝ → ℝ) ∧
    Continuous[⊥,inferInstance] (id : ℝ → ℝ) ∧ ¬ @IsEmbedding ℝ ℝ ⊥ inferInstance id := by
  refine ⟨Function.injective_id,problem_5_4_5_a.1,?_⟩
  rintro ⟨⟨inducedEq⟩,_⟩
  exact discrete_ne_usual (inducedEq.trans (@induced_id ℝ inferInstance))
abbrev NoncompactSourceMayNotGiveEmbedding := problem_5_4_5_b
theorem problem_5_4_5_c : ∃ t u : TopologicalSpace ℝ, t < u ∧ @T2Space ℝ t ∧ @T2Space ℝ u := by
  exact ⟨⊥,inferInstance,lt_of_le_of_ne bot_le discrete_ne_usual,
    problem_4_1_4_c bot_le (inferInstance : T2Space ℝ),inferInstance⟩
abbrev ComparableDistinctHausdorffTopologies := problem_5_4_5_c

theorem problem_5_4_13 [TopologicalSpace X] [Infinite X] [DiscreteTopology X] :
    ¬ CountablyCompactSpace X := by
  intro compact
  obtain ⟨x,_,cluster⟩ := CountablyCompactSpace.isCountablyCompact_univ.exists_accPt_of_infinite
    (Subset.rfl : (univ : Set X) ⊆ univ) infinite_univ
  obtain ⟨y,⟨same,_⟩,different⟩ := accPt_iff_nhds.mp cluster _ ((isOpen_discrete {x}).mem_nhds rfl)
  exact different same
abbrev InfiniteDiscreteNotCountablyCompact := @problem_5_4_13

theorem compactByOneMember [TopologicalSpace X] {S : Set X}
    (few : ∀ U : Set X, IsOpen U → U.Nonempty → (S \ U).Finite) : IsCompact S := by
  classical
  apply isCompact_of_finite_subcover
  intro ι V opened cover
  rcases S.eq_empty_or_nonempty with rfl | ⟨x,member⟩
  · exact ⟨∅,empty_subset _⟩
  obtain ⟨i,hit⟩ := mem_iUnion.mp (cover member)
  obtain ⟨J,reduced⟩ := (few _ (opened i) ⟨x,hit⟩).isCompact.elim_finite_subcover
    V opened (sdiff_subset.trans cover)
  refine ⟨insert i J,fun y inside => ?_⟩
  by_cases belongs : y ∈ V i
  · exact mem_iUnion₂.mpr ⟨i,Finset.mem_insert_self _ _,belongs⟩
  obtain ⟨j,selected,present⟩ := mem_iUnion₂.mp (reduced ⟨inside,belongs⟩)
  exact mem_iUnion₂.mpr ⟨j,Finset.mem_insert_of_mem selected,present⟩

theorem problem_5_4_14 (S : Set X) : @IsCompact X .cofinite S :=
  @compactByOneMember X .cofinite S fun _ opened points =>
    (opened points).subset fun _ member => member.2
abbrev EveryCofiniteSubsetCompact := @problem_5_4_14

theorem problem_5_4_12_hint {S : Set X} (large : S.Infinite) : @Dense X .cofinite S ∧
    @LocallyCompactSpace S (induced Subtype.val (.cofinite : TopologicalSpace X)) := by
  letI : TopologicalSpace X := .cofinite
  refine ⟨cofiniteDense large,⟨fun x U near => ⟨U,near,Subset.rfl,?_⟩⟩⟩
  exact Subtype.isCompact_iff.mpr (problem_5_4_14 _)
abbrev InfiniteCofiniteSubspacesDenseLocallyCompact := @problem_5_4_12_hint

private def evens : Set ℕ := range (fun n : ℕ => 2*n)
private theorem manyEvens : evens.Infinite :=
  infinite_range_of_injective (by intro m n equal; dsimp at equal; omega)
private theorem manyOdds : evensᶜ.Infinite := by
  apply (infinite_range_of_injective (f := fun n : ℕ => 2*n+1)
    (by intro m n equal; dsimp at equal; omega)).mono
  rintro _ ⟨n,rfl⟩ ⟨m,equal⟩
  change 2 * m = 2 * n + 1 at equal
  omega

theorem problem_5_4_12_a : @T1Space ℕ .cofinite ∧ ∃ S : Set ℕ,
    @Dense ℕ .cofinite S ∧ @LocallyCompactSpace S (induced Subtype.val .cofinite) ∧
    ¬ IsOpen[.cofinite] S :=
  ⟨p067_l08 _,evens,(problem_5_4_12_hint manyEvens).1,(problem_5_4_12_hint manyEvens).2,
    fun opened => manyOdds (opened manyEvens.nonempty)⟩
abbrev DenseLocallyCompactNotOpenInTOne := problem_5_4_12_a
theorem problem_5_4_12_b : @RegularSpace Bool ⊤ ∧ @Dense Bool ⊤ {true} ∧
    @LocallyCompactSpace ↥({true} : Set Bool) (induced Subtype.val ⊤) ∧
    ¬ IsOpen[⊤] ({true} : Set Bool) := by
  letI : TopologicalSpace Bool := ⊤
  refine ⟨p068_l33 _,fun x => mem_closure_iff.mpr ?_,⟨fun _ S near =>
    ⟨S,near,Subset.rfl,(toFinite _).isCompact⟩⟩,?_⟩
  · intro U opened hit
    rcases (isOpen_top_iff _).mp opened with rfl | rfl
    · exact hit.elim
    · exact ⟨true,trivial,rfl⟩
  · rw [isOpen_top_iff]; simp [Set.ext_iff]
abbrev DenseLocallyCompactNotOpenInRegular := problem_5_4_12_b

theorem problem_5_4_113_d : ∃ K : Set ℕ, @IsCompact ℕ .cofinite K ∧
    IsOpen[.cofinite] K ∧ ¬ IsClosed[.cofinite] K := by
  refine ⟨{0}ᶜ,problem_5_4_14 _,(example_2_1_3 _).mpr (.inr (by simp)),?_⟩
  rw [example_2_1_9]
  exact not_or.mpr ⟨by simp,(finite_singleton _).infinite_compl⟩
abbrev CofiniteCompactOpenNeedNotBeClosed := problem_5_4_113_d

def p107_l46 : TopologicalSpace ℕ where
  IsOpen U := U.Nonempty → (evens \ U).Finite
  isOpen_univ := by simp
  isOpen_inter U V left right := by
    rintro ⟨x,first,second⟩
    apply ((left ⟨x,first⟩).union (right ⟨x,second⟩)).subset
    grind
  isOpen_sUnion family opened := by
    rintro ⟨x,U,member,inside⟩
    exact (opened U member ⟨x,inside⟩).subset fun _ pair =>
      ⟨pair.1,fun hit => pair.2 (subset_sUnion_of_mem member hit)⟩
abbrev CofiniteOnEvens := p107_l46

section
local instance : TopologicalSpace ℕ := CofiniteOnEvens
theorem p107_l50 : T1Space ℕ := by
  refine ⟨fun x => isOpen_compl_iff.mp ?_⟩
  exact fun _ => (finite_singleton x).subset fun _ pair => not_not.mp pair.2
abbrev CofiniteOnEvensHasClosedPoints := p107_l50
theorem p107_l48 : IsClosed evensᶜ ∧ IsDiscrete evensᶜ ∧ ¬ CompactSpace ℕ := by
  have closed : IsClosed evensᶜ := isClosed_compl_iff.mpr (show IsOpen evens from by
    intro _; simp)
  have discrete : IsDiscrete evensᶜ := by
    apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
    intro n outside
    refine ⟨insert n evens,fun _ => by rw [show evens \ insert n evens = ∅ by grind]; simp,?_⟩
    grind
  exact ⟨closed,discrete,fun compact => manyOdds (closed.isCompact.finite discrete)⟩
abbrev OddIntegersClosedDiscretePreventCompactness := p107_l48
theorem p107_l49 : IsCompact evens ∧ Dense evens := by
  refine ⟨compactByOneMember (fun _ opened => opened),fun n => mem_closure_iff.mpr ?_⟩
  intro U opened member
  by_contra missing
  exact manyEvens ((opened ⟨n,member⟩).subset fun y even => ⟨even,fun hit => missing ⟨y,hit,even⟩⟩)
abbrev EvenIntegersCompactDense := p107_l49
theorem problem_5_4_114 : T1Space ℕ ∧ ∃ K : Set ℕ, IsCompact K ∧ ¬ IsCompact (closure K) :=
  ⟨p107_l50,evens,p107_l49.1,by rw [p107_l49.2.closure_eq,isCompact_univ_iff]; exact p107_l48.2.2⟩
abbrev CompactClosureMayFailInTOne := problem_5_4_114
end

theorem problem_5_4_104 : ∃ (K : Set ℝ) (U : ℝ → Set ℝ), IsCompact K ∧
    (∀ x, (interior (U x)).Nonempty) ∧ K ⊆ ⋃ x, U x ∧
    ¬ ∃ J : Finset ℝ, K ⊆ ⋃ x ∈ J, U x := by
  let U (x : ℝ) := insert x (Iio (0:ℝ))
  refine ⟨Icc 0 1,U,isCompact_Icc,fun x => ⟨-1,mem_interior_iff_mem_nhds.mpr
    (mem_of_superset (isOpen_Iio.mem_nhds (show (-1:ℝ) < 0 by norm_num)) (subset_insert x _))⟩,
    fun x _ => mem_iUnion.mpr ⟨x,.inl rfl⟩,?_⟩
  rintro ⟨J,cover⟩
  apply (Icc_infinite (show (0:ℝ) < 1 from zero_lt_one))
  apply J.finite_toSet.subset
  intro x member
  obtain ⟨y,selected,hit⟩ := mem_iUnion₂.mp (cover member)
  exact (hit.resolve_right (not_lt.mpr member.1)).symm ▸ selected
abbrev InteriorNonemptyDoesNotMakeOpenCover := problem_5_4_104

end Wilansky.TopologyForAnalysis.Chapter05
