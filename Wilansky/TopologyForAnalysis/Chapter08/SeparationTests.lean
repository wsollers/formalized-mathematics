import Wilansky.TopologyForAnalysis.Chapter08.FiniteTests
import Wilansky.TopologyForAnalysis.Chapter07.ThinCubes

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter08
open Set Topology TopologicalSpace Chapter04 Chapter05 Chapter07

private def initialSegments : TopologicalSpace ℕ where
  IsOpen U := ∀ m n : ℕ, m ≤ n → n ∈ U → m ∈ U
  isOpen_univ _ _ _ _ := trivial
  isOpen_inter _ _ left right m n le hit := ⟨left m n le hit.1,right m n le hit.2⟩
  isOpen_sUnion family opened m n le hit := by
    obtain ⟨U,member,inside⟩ := mem_sUnion.mp hit
    exact mem_sUnion.mpr ⟨U,member,opened U member m n le inside⟩

theorem problem_8_5_103_counterexample :
    letI : TopologicalSpace ℕ := initialSegments
    NormalSpace ℕ ∧ Pseudocompact ℕ ∧ ¬ CountablyCompactSpace ℕ := by
  letI : TopologicalSpace ℕ := initialSegments
  refine ⟨⟨?_⟩,?_,?_⟩
  · intro A B left right apart
    have upper {U : Set ℕ} (closed : IsClosed U) {i j : ℕ} (hit : i ∈ U)
        (later : i ≤ j) : j ∈ U := by
      by_contra missing
      exact closed.isOpen_compl i j later missing hit
    rcases A.eq_empty_or_nonempty with empty | ⟨i,hit⟩
    · exact ⟨∅,univ,isOpen_empty,isOpen_univ,empty.le,subset_univ _,by simp⟩
    refine ⟨univ,∅,isOpen_univ,isOpen_empty,subset_univ _,?_,by simp⟩
    intro j member
    exact (disjoint_left.mp apart (upper left hit (le_max_left i j))
      (upper right member (le_max_right i j))).elim
  · intro f
    have constant (n : ℕ) : f 0 = f n :=
      ((specializes_iff_forall_open.mpr (show ∀ U : Set ℕ, IsOpen U → n ∈ U → 0 ∈ U from
        fun _ opened => opened 0 n (Nat.zero_le n))).map f.continuous).eq
    exact ⟨⟨f 0,by rintro _ ⟨n,rfl⟩; exact (constant n).ge⟩,
      ⟨f 0,by rintro _ ⟨n,rfl⟩; exact (constant n).le⟩⟩
  · intro countable
    haveI : CompactSpace ℕ := problem_5_4_2
    obtain ⟨indices,cover⟩ := isCompact_univ.elim_finite_subcover (fun n : ℕ => Iio n)
      (fun _ _ _ le member => lt_of_le_of_lt le member)
      (fun n _ => mem_iUnion.mpr ⟨n+1,Nat.lt_succ_self n⟩)
    obtain ⟨n,selected,later⟩ := mem_iUnion₂.mp (cover (mem_univ (indices.sup id)))
    exact not_lt_of_ge (Finset.le_sup (f := id) selected) later
abbrev NormalPseudocompactSpaceWithoutCountableCompactness := problem_8_5_103_counterexample

private def partition : TopologicalSpace (Bool × Bool) := induced Prod.fst inferInstance

theorem problem_8_5_201_counterexample :
    letI : TopologicalSpace (Bool × Bool) := partition
    NormalSpace (Bool × Bool) ∧ AbsoluteRetract.{0,0} (Bool × Bool) ∧ IsClosed endpoints ∧
      ∃ f : C(endpoints,Bool × Bool), ¬ ∃ F : C(unitInterval,Bool × Bool), F ∘ Subtype.val = f := by
  letI : TopologicalSpace (Bool × Bool) := partition
  have finite : endpoints.Finite := (finite_singleton _).insert _
  haveI := finite.to_subtype
  let code : C(endpoints,Bool × Bool) :=
    ⟨fun x => (decide (x.val = 0),false),continuous_of_discreteTopology⟩
  refine ⟨⟨?_⟩,?_,finite.isClosed,code,?_⟩
  · intro A B left right apart
    have opened {U : Set (Bool × Bool)} (closed : IsClosed U) : IsOpen U := by
      obtain ⟨V,_,rfl⟩ := isClosed_induced_iff.mp closed
      exact ⟨V,isOpen_discrete _,rfl⟩
    exact ⟨A,B,opened left,opened right,Subset.rfl,Subset.rfl,apart⟩
  · intro Y top separated e closed
    haveI := closed.isEmbedding.t1Space
    have same : (false,false) = (false,true) := by
      apply Specializes.eq
      apply specializes_iff_forall_open.mpr
      rintro _ ⟨U,_,rfl⟩ member
      exact member
    exact (Bool.false_ne_true (congrArg Prod.snd same)).elim
  · rintro ⟨F,agrees⟩
    let left : endpoints := ⟨0,Or.inl rfl⟩
    let right : endpoints := ⟨1,Or.inr rfl⟩
    have projection : Continuous (Prod.fst : Bool × Bool → Bool) := continuous_induced_dom
    have connected : PreconnectedSpace unitInterval := inferInstance
    have same := connected.constant
      (projection.comp F.continuous) (x := left.val) (y := right.val)
    have equality : (code left).1 = (code right).1 := by
      rw [← show F left.val = code left from congrFun agrees left,
        ← show F right.val = code right from congrFun agrees right]
      exact same
    simp [code,left,right] at equality
abbrev NonTOneNormalTargetVacuouslyRetractsButFailsExtension := problem_8_5_201_counterexample

theorem p181_l21 : Realcompact BinaryCube ∧ ¬ Realcompact ↥(thin false) := by
  obtain ⟨_,countable,noncompact⟩ := p144_l09_converses.2
  exact ⟨p180_l53,fun real => noncompact (problem_8_6_1_countable real)⟩
abbrev RealcompactnessNotHereditary := p181_l21

theorem problem_8_6_112_note :
    ¬ NormalSpace (enlargedCube × sparsePoint) ∧
      ∀ A : Set (enlargedCube × sparsePoint), IsClosed A → Pseudobounded A → Pseudocompact A := by
  obtain ⟨_,_,countable,failure⟩ := p154_l10_regular
  exact ⟨failure,(problem_8_6_113 problem_7_1_114).mpr countable⟩
abbrev ClosedPseudoboundedTestDoesNotForceNormality := problem_8_6_112_note

theorem p180_l44_corrected {X : Type*} [TopologicalSpace X] :
    (Upsilon X).Nonempty ↔ Nonempty X := by
  constructor
  · rintro ⟨z,_⟩
    obtain ⟨_,_,x,rfl⟩ := mem_closure_iff.mp (etaDense z) univ isOpen_univ (mem_univ _)
    exact ⟨x⟩
  · rintro ⟨x⟩
    exact ⟨_,p180_l43 (mem_range_self x)⟩
abbrev RealcompactificationInhabitedExactlyForInhabitedSource := @p180_l44_corrected

theorem p180_l44_counterexample : ¬ (Upsilon Empty).Nonempty :=
  fun inhabited => (p180_l44_corrected.mp inhabited).elim Empty.elim
abbrev EmptySpaceHasEmptyRealcompactification := p180_l44_counterexample

theorem problem_8_6_109_counterexample :
    ¬ Realcompact ↥(⋂ _ : Empty, (∅ : Set ↥(thin false))) := by
  rw [iInter_of_empty]
  intro real
  let h := Homeomorph.Set.univ (↥(thin false))
  exact p181_l21.2 (lemma_8_6_3 real ⟨h.symm,h.symm.continuous⟩
    ⟨h,h.continuous⟩ h.apply_symm_apply)
abbrev EmptyIntersectionCanRecoverNonrealcompactAmbient := problem_8_6_109_counterexample

end Wilansky.TopologyForAnalysis.Chapter08
