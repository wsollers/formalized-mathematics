import Wilansky.TopologyForAnalysis.Chapter05.SeparatedSets
import Wilansky.TopologyForAnalysis.Chapter05.ClassifyingSubspaces
import Wilansky.TopologyForAnalysis.Chapter03.ArithmeticExamples
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Topology.ExtremallyDisconnected

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter05
open Set Topology Filter Chapter02 Chapter03 Chapter04
variable {X : Type*} [TopologicalSpace X]

def p091_l27 := insert (0 : ℝ) (range reciprocal)
abbrev ReciprocalSpace := p091_l27
def tip : ↥ReciprocalSpace := ⟨0,.inl rfl⟩
def term (n : ℕ) : ↥ReciprocalSpace := ⟨reciprocal n,.inr (mem_range_self n)⟩

private theorem termDistinct : Function.Injective term :=
  fun _ _ equal => reciprocalDecreases.injective (congrArg Subtype.val equal)
private theorem tipDifferent (n : ℕ) : term n ≠ tip :=
  fun equal => (reciprocalPositive n).ne' (congrArg Subtype.val equal)

theorem p091_l28 : Tendsto term atTop (𝓝 tip) := tendsto_subtype_rng.2 reciprocalLimit
abbrev ReciprocalsConvergeWithinSubspace := p091_l28

private theorem smallReciprocals : ReciprocalSpace.Countable :=
  (countable_range reciprocal).insert _
private theorem smallDisconnected : TotallyDisconnectedSpace ↥ReciprocalSpace :=
  totallyDisconnectedSpace_subtype_iff.2 smallReciprocals.isTotallyDisconnected

theorem example_5_2_6 : connectedComponent tip = {tip} ∧ ¬ IsOpen ({tip} : Set ↥ReciprocalSpace) := by
  letI := smallDisconnected
  refine ⟨connectedComponent_eq_singleton _,fun opened => ?_⟩
  obtain ⟨n,equal⟩ := (p091_l28.eventually (eventually_mem_set.2 (opened.mem_nhds rfl))).exists
  exact tipDifferent n equal
abbrev LimitComponentNotOpen := example_5_2_6

theorem p091_l31 (n : ℕ) : IsClopen ({term n} : Set ↥ReciprocalSpace) := by
  let others := fun k => term (Function.update id n (n+1) k)
  have limit : Tendsto others atTop (𝓝 tip) := by
    apply p091_l28.congr'
    filter_upwards [eventually_gt_atTop n] with k greater
    simp [others,Function.update_of_ne greater.ne']
  have rest : insert tip (range others) = ({term n} : Set ↥ReciprocalSpace)ᶜ := by
    ext x
    constructor
    · rintro (rfl | ⟨k,rfl⟩) equal
      · exact tipDifferent n (Eq.symm equal)
      · have bad := termDistinct (show others k = term n from equal)
        by_cases same : k = n <;> simp [same,Function.update_of_ne] at bad
    · rintro outside
      rcases x.property with zero | ⟨k,equal⟩
      · exact .inl (Subtype.ext zero)
      have same : term k = x := Subtype.ext equal
      have ne : k ≠ n := fun equality => outside (same.symm.trans (congrArg term equality))
      exact .inr ⟨k,by simp [others,Function.update_of_ne ne,same]⟩
  exact ⟨isClosed_singleton,isClosed_compl_iff.1
    (rest ▸ limit.isCompact_insert_range.isClosed)⟩
abbrev PositiveReciprocalClopen := p091_l31

theorem problem_5_2_101_a : PreconnectedSpace ℝ ∧ ¬ IsPreconnected ReciprocalSpace := by
  refine ⟨inferInstance,fun connected => ?_⟩
  exact tipDifferent 0 (Subtype.ext (smallReciprocals.isTotallyDisconnected _
    Subset.rfl connected (term 0).property tip.property))
abbrev ConnectednessNotHereditary := problem_5_2_101_a

theorem problem_5_2_101_b : Disconnected ℚ ∧ IsPreconnected ({0} : Set ℚ) :=
  ⟨problem_5_2_2,isPreconnected_singleton⟩
abbrev DisconnectednessNotHereditary := problem_5_2_101_b

theorem problem_5_2_101_c : LocallyConnectedSpace ℝ ∧ ¬ LocallyConnectedSpace ↥ReciprocalSpace := by
  refine ⟨inferInstance,fun localBasis => example_5_2_6.2 ?_⟩
  rw [← example_5_2_6.1]; exact isOpen_connectedComponent
abbrev LocalConnectednessNotHereditary := problem_5_2_101_c
theorem p091_l49 : @LocallyConnectedSpace ↥ReciprocalSpace ⊥ ∧
    Continuous[⊥,inferInstance] (@id ↥ReciprocalSpace) ∧ Function.Bijective (@id ↥ReciprocalSpace) ∧
    ¬ LocallyConnectedSpace ↥ReciprocalSpace :=
  ⟨@p091_l45 _ ⊥ (discreteTopology_bot _),problem_4_2_2_a _,Function.bijective_id,
    problem_5_2_101_c.2⟩
abbrev ContinuousBijectionMayLoseLocalConnectedness := p091_l49

theorem problem_5_2_110_c : Infinite (ConnectedComponents ↥ReciprocalSpace) := by
  letI := smallDisconnected
  apply Infinite.of_injective (fun n => ConnectedComponents.mk (term n))
  intro n m equal
  have member := ConnectedComponents.coe_eq_coe'.1 equal
  rw [connectedComponent_eq_singleton] at member
  exact termDistinct member
abbrev InfinitelyManyReciprocalComponents := problem_5_2_110_c

theorem problem_5_2_110_a (n : ℕ) (positive : 0 < n) :
    ∃ U : Fin n → Set ↥ReciprocalSpace, (∀ i, IsClopen (U i)) ∧ (∀ i, (U i).Nonempty) ∧
    Pairwise (Function.onFun Disjoint U) ∧ ⋃ i, U i = univ := by
  letI := problem_5_2_110_c
  exact ConnectedComponents.exists_fun_isClopen_of_infinite _ n positive
abbrev EveryPositiveFinitePartitionSize := problem_5_2_110_a

theorem problem_5_2_110_b (U : ℕ → Set ↥ReciprocalSpace) (opened : ∀ i, IsOpen (U i))
    (inhabited : ∀ i, (U i).Nonempty) (apart : Pairwise (Function.onFun Disjoint U)) :
    ⋃ i, U i ≠ univ := by
  have compact : IsCompact ReciprocalSpace := reciprocalLimit.isCompact_insert_range
  letI := isCompact_iff_compactSpace.1 compact
  intro cover
  obtain ⟨indices,finiteCover⟩ := isCompact_univ.elim_finite_subcover U opened cover.ge
  obtain ⟨n,missing⟩ := Infinite.exists_notMem_finset indices
  obtain ⟨x,member⟩ := inhabited n
  obtain ⟨m,selected,also⟩ := mem_iUnion₂.1 (finiteCover (mem_univ x))
  exact disjoint_left.1 (apart (show n ≠ m from fun equal => missing (equal.symm ▸ selected)))
    member also
abbrev NoInfiniteOpenReciprocalPartition := problem_5_2_110_b

theorem p092_l33 [T35Space X] [PreconnectedSpace X] [Nontrivial X] :
    Cardinal.continuum ≤ Cardinal.mk X := by
  by_contra! small
  letI := CompletelyRegularSpace.totallySeparatedSpace_of_cardinalMk_lt_continuum small
  exact (not_subsingleton X) subsingleton_of_preconnected_totallyDisconnected
abbrev ConnectedTychonoffAtLeastContinuum := @p092_l33

theorem example_5_2_7 [Countable X] [PreconnectedSpace X] [Nontrivial X] : ¬ T35Space X := by
  intro separated
  exact (not_subsingleton X) subsingleton_of_preconnected_totallyDisconnected
abbrev CountableConnectedNotTychonoff := @example_5_2_7
theorem p092_l26 [Countable X] [PreconnectedSpace X] [Nontrivial X] : ¬ T3Space X := by
  intro separated
  letI : LindelofSpace X := ⟨(countable_univ : (univ : Set X).Countable).isLindelof⟩
  letI : T4Space X := inferInstance
  exact example_5_2_7 (X := X) inferInstance
abbrev CountableConnectedNotRegularHausdorff := @p092_l26
theorem p092_l29 [Finite X] [PreconnectedSpace X] [Nontrivial X] : ¬ T1Space X := by
  intro separated
  obtain ⟨x,y,different⟩ := exists_pair_ne X
  exact (problem_5_2_9_a x).inter_open_nonempty _ (isOpen_discrete {x}) (singleton_nonempty _)
    |>.elim fun _ pair => pair.2 pair.1
abbrev FiniteConnectedNotClosedPoint := @p092_l29

theorem p092_l30 [Countable X] [PreconnectedSpace X] (map : X → ℝ)
    (regular : Continuous map) (x y : X) : map x = map y :=
  (countable_range map).isTotallyDisconnected _ Subset.rfl (isPreconnected_range regular)
    (mem_range_self x) (mem_range_self y)
abbrev CountableConnectedRealMapsConstant := @p092_l30
theorem p092_l31 [Countable X] [PreconnectedSpace X] (base : X) :
    ∃ generator : C(X,ℝ), generator ≠ 0 ∧ ∀ f : C(X,ℝ), ∃ c : ℝ, f = c • generator := by
  refine ⟨1,fun zero => ?_,fun f => ⟨f base,?_⟩⟩
  · have contradiction := DFunLike.congr_fun zero base
    simpa using contradiction
  · ext x; simpa using p092_l30 f f.continuous x base
abbrev ConstantsGiveOneDimensionalSpace := @p092_l31

theorem problem_5_2_111_a [T0Space X] (basis : ZeroDimensional X) : TotallyDisconnectedSpace X := by
  letI := totallySeparatedSpace_of_t0_of_basis_clopen
    (TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds
      (fun _ both => both.2) (clopenLocalTest.1 basis))
  infer_instance
abbrev KolmogorovClopenBasisTotallyDisconnected := @problem_5_2_111_a
theorem problem_5_2_111_b [T2Space X] [ExtremallyDisconnected X] : TotallyDisconnectedSpace X :=
  inferInstance
abbrev ExtremalHausdorffTotallyDisconnected := @problem_5_2_111_b

private theorem connectedObstruction [PreconnectedSpace X] [Nontrivial X] :
    ¬ TotallyDisconnectedSpace X :=
  fun _ => (not_subsingleton X) subsingleton_of_preconnected_totallyDisconnected

theorem problem_5_2_111_c : @ZeroDimensional Bool ⊤ ∧ ¬ @TotallyDisconnectedSpace Bool ⊤ := by
  letI : TopologicalSpace Bool := ⊤
  letI : PreconnectedSpace Bool := preconnectedSpace_iff_clopen.2 fun U both =>
    (TopologicalSpace.isOpen_top_iff U).1 both.2
  exact ⟨problem_2_6_104_b _,connectedObstruction⟩
abbrev IndiscreteClopenBasisCounterexample := problem_5_2_111_c

theorem problem_5_2_111_d : @T1Space ℕ .cofinite ∧ @ExtremallyDisconnected ℕ .cofinite ∧
    ¬ @TotallyDisconnectedSpace ℕ .cofinite := by
  letI : TopologicalSpace ℕ := .cofinite
  letI : PreconnectedSpace ℕ := by
    apply preconnectedSpace_iff_clopen.2
    intro U both
    by_contra split
    obtain ⟨nonempty,proper⟩ := not_or.mp split
    obtain ⟨x,inside,outside⟩ := p067_l26_meet both.2 both.compl.2
      (nonempty_iff_ne_empty.2 nonempty) (nonempty_compl.2 proper)
    exact outside inside
  exact ⟨p067_l08 _,problem_2_5_106_b _,connectedObstruction⟩
abbrev CofiniteExtremalCounterexample := problem_5_2_111_d

end Wilansky.TopologyForAnalysis.Chapter05
