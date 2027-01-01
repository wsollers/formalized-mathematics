import Wilansky.TopologyForAnalysis.Chapter10.Families
import Wilansky.TopologyForAnalysis.Chapter08.Boundedness
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Topology.Algebra.Monoid

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter10
open Set Topology Filter TopologicalSpace Chapter03 Chapter04 Chapter05 Chapter07 Chapter08
open scoped Function
variable {X ι : Type*} [TopologicalSpace X] {family : ι → Set X}

theorem p212_l12 [CompletelyRegularSpace X] (opened : ∀ i, IsOpen (family i))
    {points : ι → X} (hits : ∀ i, points i ∈ family i) :
    ∃ bump : ι → C(X,ℝ), (∀ i, bump i (points i) = 1) ∧
      (∀ i, Function.support (bump i) ⊆ family i) ∧ ∀ i x, bump i x ∈ Icc (0 : ℝ) 1 := by
  choose test zero one bounds using fun i => p081_l10.mp inferInstance (points i) _
    (opened i).isClosed_compl (not_not.mpr (hits i))
  refine ⟨fun i => ⟨fun x => 1 - test i x,continuous_const.sub (test i).continuous⟩,?_,?_,?_⟩
  · intro i
    change 1 - test i (points i) = 1
    rw [show test i (points i) = 0 from zero i rfl,sub_zero]
  · intro i x active
    exact Classical.byContradiction fun missing => active (sub_eq_zero.mpr (one i missing).symm)
  · intro i x
    exact ⟨sub_nonneg.mpr (bounds i x).2,sub_le_self _ (bounds i x).1⟩
abbrev CompletelyRegularLocalizedBumps := @p212_l12

theorem p212_l14 [CompletelyRegularSpace X] (finite : LocallyFinite family)
    (opened : ∀ i, IsOpen (family i)) (apart : Pairwise (Disjoint on family))
    {points : ι → X} (hits : ∀ i, points i ∈ family i) (values : ι → ℝ) :
    ∃ extension : C(X,ℝ), ∀ i, extension (points i) = values i := by
  classical
  obtain ⟨bump,peak,supported,_⟩ := p212_l12 opened hits
  let term := fun i x => values i * bump i x
  have restricted : LocallyFinite (fun i => Function.support (term i)) :=
    finite.subset fun i x nonzero => supported i fun zero => nonzero (mul_eq_zero_of_right _ zero)
  refine ⟨⟨_,continuous_finsum (f := term)
    (fun i => continuous_const.mul (bump i).continuous) restricted⟩,fun i => ?_⟩
  have support : Function.support (fun j => term j (points i)) ⊆ (↑({i} : Finset ι) : Set ι) := by
    intro j active
    have hit := supported j (show bump j (points i) ≠ 0 from
      fun zero => active (mul_eq_zero_of_right _ zero))
    exact Finset.mem_singleton.mpr (Classical.byContradiction fun different =>
      disjoint_left.mp (apart different) hit (hits i))
  change (∑ᶠ j, term j (points i)) = _
  rw [finsum_eq_finsetSum_of_support_subset _ support, Finset.sum_singleton]
  simp [term,peak]
abbrev InterpolateOnDisjointOpenFamily := @p212_l14

theorem theorem_10_2_4 [CompletelyRegularSpace X] {U : ℕ → Set X}
    (finite : LocallyFinite U) (opened : ∀ i, IsOpen (U i)) (apart : Pairwise (Disjoint on U))
    {points : ℕ → X} (hits : ∀ i, points i ∈ U i) :
    CEmbedded (Subtype.val : range points → X) := by
  intro test
  obtain ⟨extension,agrees⟩ := p212_l14 finite opened apart hits
    (fun n => test ⟨points n,mem_range_self n⟩)
  refine ⟨extension,funext ?_⟩
  rintro ⟨_,n,rfl⟩
  exact agrees n
abbrev LocallyFiniteRepresentativesCEmbedded := @theorem_10_2_4

theorem theorem_10_2_4_star [CompletelyRegularSpace X] {U : ℕ → Set X}
    (finite : LocallyFinite U) (opened : ∀ i, IsOpen (U i)) (apart : Pairwise (Disjoint on U))
    {points : ℕ → X} (hits : ∀ i, points i ∈ U i) :
    CStarEmbedded (Subtype.val : range points → X) :=
  example_8_5_2_a (theorem_10_2_4 finite opened apart hits)
abbrev LocallyFiniteRepresentativesCStarEmbedded := @theorem_10_2_4_star

theorem p213_l05 (opened : ∀ i, IsOpen (family i)) (apart : Pairwise (Disjoint on family))
    {points : ι → X} (hits : ∀ i, points i ∈ family i) : IsDiscrete (range points) := by
  apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
  rintro _ ⟨i,rfl⟩
  refine ⟨_,opened i,Subset.antisymm ?_ (singleton_subset_iff.mpr ⟨hits i,mem_range_self i⟩)⟩
  rintro _ ⟨hit,j,rfl⟩
  exact congrArg points (Classical.byContradiction fun different =>
    disjoint_left.mp (apart different) (hits j) hit)
abbrev OpenDisjointRepresentativesDiscrete := @p213_l05

theorem p213_l13_singletons : CountablyCompactSpace X ↔
    ∀ S : Set X, LocallyFinite (fun x : S => ({x.val} : Set X)) → S.Finite := by
  simp only [theorem_7_1_2_iii,p210_l26,example_10_2_2,Set.Infinite]
  refine forall_congr' fun S => ⟨fun accumulates none => ?_, fun finite infinite => ?_⟩
  · by_contra infinite
    obtain ⟨x,hit⟩ := accumulates infinite
    exact none x hit
  · by_contra missing
    exact infinite (finite fun x hit => missing ⟨x,hit⟩)
abbrev CountablyCompactBySingletonFamilies := @p213_l13_singletons

def finiteFamilyTest (condition : Set X → Prop) :=
  ∀ collection : Set (Set X), (∀ U ∈ collection, condition U) →
    LocallyFinite (Subtype.val : collection → Set X) →
    collection.PairwiseDisjoint id → collection.Finite

theorem theorem_10_2_5_a : CountablyCompactSpace X ↔ finiteFamilyTest (fun _ : Set X => True) := by
  constructor
  · intro compact collection _ finite apart
    by_contra infinite
    let nonempty := collection \ {∅}
    have many : nonempty.Infinite := Set.Infinite.sdiff infinite (finite_singleton _)
    choose point hit using fun U : nonempty => nonempty_iff_ne_empty.mpr
      (show U.val ≠ ∅ from U.property.2)
    have distinct : Function.Injective point := by
      intro U V same
      exact Subtype.ext (Classical.byContradiction fun different =>
        disjoint_left.mp (apart U.property.1 V.property.1 different) (hit U) (same.symm ▸ hit V))
    haveI := many.to_subtype
    have localized := finite.comp_injective (g := fun U : nonempty =>
      (⟨U.val,U.property.1⟩ : collection))
      (fun _ _ equal => Subtype.ext (congrArg (fun V : collection => V.val) equal))
    have singles : LocallyFinite (fun U : nonempty => ({point U} : Set X)) :=
      localized.subset fun U => singleton_subset_iff.mpr (hit U)
    obtain ⟨x,accumulates⟩ := theorem_7_1_2_iii.mp compact _ (infinite_range_of_injective distinct)
    obtain ⟨N,near,few⟩ := singles x
    apply accumulates N near
    apply (few.image point).subset
    rintro _ ⟨inside,U,rfl⟩
    exact ⟨U,⟨_,rfl,inside⟩,rfl⟩
  · intro test
    apply p213_l13_singletons.mpr
    intro S finite
    let singles := fun x : S => ({x.val} : Set X)
    have few := test (range singles) (fun _ _ => trivial) finite.on_range (by
      rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ different
      exact disjoint_singleton.mpr (fun same => different (congrArg singleton same)))
    rw [← example_10_2_2_union S, ← sUnion_range]
    exact few.sUnion (by rintro _ ⟨x,rfl⟩; exact finite_singleton _)
abbrev CountableCompactnessByDisjointLocallyFiniteFamilies := @theorem_10_2_5_a

theorem p213_l13_closed [T1Space X] : CountablyCompactSpace X ↔ finiteFamilyTest (@IsClosed X _) := by
  refine ⟨fun compact collection _ => theorem_10_2_5_a.mp compact collection
    (fun _ _ => trivial),fun test => p213_l13_singletons.mpr ?_⟩
  intro S finite
  have few := test (range fun x : S => ({x.val} : Set X))
    (by rintro _ ⟨x,rfl⟩; exact isClosed_singleton) finite.on_range (by
      rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ different
      exact disjoint_singleton.mpr (fun same => different (congrArg singleton same)))
  rw [← example_10_2_2_union S, ← sUnion_range]
  exact few.sUnion (by rintro _ ⟨x,rfl⟩; exact finite_singleton _)
abbrev CountablyCompactByClosedDisjointFamilies := @p213_l13_closed

theorem p212_l45 (failure : ¬ Pseudocompact X) : ∃ f : C(X,ℝ), ∀ r : ℝ, ∃ x, r < f x := by
  by_contra! bounded
  apply failure
  intro f
  obtain ⟨above,upper⟩ := bounded f
  obtain ⟨below,lower⟩ := bounded (⟨fun x => -f x,f.continuous.neg⟩ : C(X,ℝ))
  exact ⟨⟨above,by rintro _ ⟨x,rfl⟩; exact upper x⟩,
    ⟨-below,by
      rintro _ ⟨x,rfl⟩
      have bound : -f x ≤ below := lower x
      linarith⟩⟩
abbrev UnboundedAboveWitness := @p212_l45

theorem problem_10_2_110 (failure : ¬ Pseudocompact X) :
    ∃ U : ℕ → Set X, (∀ i, IsOpen (U i)) ∧ (∀ i, (U i).Nonempty) ∧
      IndexedDiscreteFamily U ∧ Pairwise (Disjoint on U) := by
  obtain ⟨f,large⟩ := p212_l45 failure
  choose next above using large
  let points : ℕ → X := Nat.rec (next 1) (fun _ x => next (f x + 1))
  let center := fun n => f (points n)
  have step (n : ℕ) : center n + 1 < center (n+1) := above _
  have increasing := strictMono_nat_of_lt_succ fun n => (lt_add_one _).trans (step n)
  let U := fun n => f ⁻¹' Ioo (center n - 1/4) (center n + 1/4)
  have discrete : IndexedDiscreteFamily U := by
    intro x
    refine ⟨f ⁻¹' Ioo (f x - 1/4) (f x + 1/4),
      (isOpen_Ioo.preimage f.continuous).mem_nhds (by
        change f x ∈ Ioo _ _; constructor <;> linarith),?_⟩
    rintro i ⟨y,⟨yl,yu⟩,⟨ya,yb⟩⟩ j ⟨z,⟨zl,zu⟩,⟨za,zb⟩⟩
    rcases lt_trichotomy i j with earlier | same | earlier
    · linarith [step i,increasing.monotone (Nat.succ_le_of_lt earlier)]
    · exact same
    · linarith [step j,increasing.monotone (Nat.succ_le_of_lt earlier)]
  refine ⟨U,fun _ => isOpen_Ioo.preimage f.continuous,fun n => ⟨points n,?_⟩,
    discrete, discreteApart discrete⟩
  change center n ∈ Ioo _ _
  constructor <;> linarith
abbrev UnboundedTestGivesDiscreteOpenSequence := @problem_10_2_110

theorem p213_l15 (test : finiteFamilyTest (@IsOpen X _)) : Pseudocompact X := by
  by_contra failure
  obtain ⟨U,opened,nonempty,discrete,apart⟩ := problem_10_2_110 failure
  have distinct : Function.Injective U := by
    intro i j same
    obtain ⟨x,hit⟩ := nonempty i
    exact Classical.byContradiction fun different =>
      disjoint_left.mp (apart different) hit (same ▸ hit)
  apply infinite_range_of_injective distinct
  refine test (range U) (by rintro _ ⟨i,rfl⟩; exact opened i) (discreteFinite discrete).on_range ?_
  rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ different
  exact apart (fun same => different (congrArg U same))
abbrev OpenFamilyTestImpliesPseudocompactness := @p213_l15

theorem finiteOpenSequence [CompletelyRegularSpace X] (bounded : Pseudocompact X)
    {U : ℕ → Set X} (finite : LocallyFinite U) (opened : ∀ n, IsOpen (U n))
    (inhabited : ∀ n, (U n).Nonempty) : False := by
  choose points hits using inhabited
  obtain ⟨bump,peak,supported,bounds⟩ := p212_l12 opened hits
  let term := fun (n : ℕ) x => (n : ℝ) * bump n x
  have restricted : LocallyFinite (fun n => Function.support (term n)) :=
    finite.subset fun i x nonzero => supported i fun zero => nonzero (mul_eq_zero_of_right _ zero)
  let extension : C(X,ℝ) := ⟨_,continuous_finsum (f := term)
    (fun n => continuous_const.mul (bump n).continuous) restricted⟩
  obtain ⟨bound,upper⟩ := (bounded extension).1
  obtain ⟨n,large⟩ := exists_nat_gt bound
  have lower : term n (points n) ≤ extension (points n) := single_le_finsum n
    (restricted.point_finite _) (fun j => mul_nonneg (Nat.cast_nonneg _) (bounds j _).1)
  exact large.not_ge (by simpa [term,peak] using lower.trans (upper (mem_range_self _)))

theorem theorem_10_2_5_b [CompletelyRegularSpace X] :
    Pseudocompact X ↔ finiteFamilyTest (@IsOpen X _) := by
  refine ⟨fun bounded collection opened finite _ => ?_,p213_l15⟩
  by_contra infinite
  have many := Set.Infinite.sdiff infinite (finite_singleton (∅ : Set X))
  let select := Set.Infinite.natEmbedding _ many
  let sample := fun n => (⟨(select n).val,(select n).property.1⟩ : collection)
  have distinct : Function.Injective sample :=
    fun _ _ same => select.injective (Subtype.ext (congrArg (fun V : collection => V.val) same))
  exact finiteOpenSequence bounded (finite.comp_injective distinct)
    (fun n => opened _ (sample n).property)
    (fun n => nonempty_iff_ne_empty.mpr (select n).property.2)
abbrev PseudocompactnessByDisjointLocallyFiniteOpens := @theorem_10_2_5_b

-- `[T1Space X]` added because of Errata Wilansky-043.
theorem p212_l33_corrected [NormalSpace X] [T1Space X] :
    finiteFamilyTest (fun _ : Set X => True) ↔ finiteFamilyTest (@IsOpen X _) :=
  theorem_10_2_5_a.symm.trans (problem_8_5_103_corrected.symm.trans theorem_10_2_5_b)
abbrev NormalTOneFamilyTestsEquivalent := @p212_l33_corrected

end Wilansky.TopologyForAnalysis.Chapter10
