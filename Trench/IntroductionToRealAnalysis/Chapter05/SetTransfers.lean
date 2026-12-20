import Trench.IntroductionToRealAnalysis.Chapter05.Profiles
import Trench.IntroductionToRealAnalysis.Chapter01.LimitExamples
import Mathlib.Topology.Algebra.Module.Cardinality

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter05
open Set Filter Topology Metric
variable {n : ℕ} {S : Set (E n)} {x : E n}

abbrev transfer_5_1_1_3_7_a := @Chapter01.exercise_1_3_7_a

abbrev transfer_5_1_1_3_7_b := @Chapter01.exercise_1_3_7_b

abbrev transfer_5_1_1_3_8_a := @isOpen_iInter_of_finite

theorem transfer_5_1_1_3_8_b (n : ℕ) [NeZero n] :
    ∃ U : ℕ → Set (E n), (∀ k, IsOpen (U k)) ∧ ¬IsOpen (⋂ k, U k) := by
  let U (k : ℕ) := ball (0 : E n) (1/((k:ℝ)+1))
  refine ⟨U,fun _ => isOpen_ball,?_⟩
  have e : (⋂ k, U k) = {0} := by
    ext y; rw [mem_iInter,mem_singleton_iff]
    constructor
    · intro h; by_contra ne
      obtain ⟨k,hk⟩ := exists_nat_one_div_lt (dist_pos.mpr ne)
      exact hk.not_ge (mem_ball.mp (h k)).le
    · rintro rfl k; exact mem_ball_self (by positivity)
  rw [e]; exact not_isOpen_singleton _

abbrev transfer_5_1_1_3_9_a := @isClosed_iUnion_of_finite

theorem transfer_5_1_1_3_9_b (n : ℕ) [NeZero n] :
    ∃ U : ℕ → Set (E n), (∀ k, IsClosed (U k)) ∧ ¬IsClosed (⋃ k, U k) := by
  obtain ⟨U,h,b⟩ := transfer_5_1_1_3_8_b n
  refine ⟨fun k => (U k)ᶜ,fun k => (h k).isClosed_compl,fun c => b ?_⟩
  simpa [compl_iUnion] using c.isOpen_compl

theorem transfer_5_1_1_3_10_a {T : Set (E n)} (h : S ∈ 𝓝 x) (e : S ⊆ T) :
    T ∈ 𝓝 x := mem_of_superset h e

theorem transfer_5_1_1_3_10_b {ι : Type*} [Finite ι] {U : ι → Set (E n)}
    (h : ∀ i, U i ∈ 𝓝 x) : (⋂ i, U i) ∈ 𝓝 x := Filter.iInter_mem.mpr h

theorem transfer_5_1_1_3_12 (h : x ∈ derivedSet S) : x ∈ interior S ∨ x ∈ frontier S := by
  have a := derivedSet_subset_closure S h
  rw [closure_eq_interior_union_frontier] at a
  exact a

def isolatedLocus (S : Set (E n)) := S \ derivedSet S

theorem transfer_5_1_1_3_13 [NeZero n] : isolatedLocus S ⊆ frontier Sᶜ := by
  rw [frontier_compl]
  intro x hx
  refine ⟨subset_closure hx.1,fun h => hx.2 (accPt_iff_frequently_nhdsNE.mpr ?_)⟩
  have t : ∀ᶠ y in 𝓝[≠] x, y ∈ S := mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp h)
  exact t.frequently

theorem transfer_5_1_1_3_14_a : frontier S ⊆ derivedSet S ∪ isolatedLocus S := by
  intro x hx
  have h := frontier_subset_closure hx
  rw [closure_eq_self_union_derivedSet] at h
  simp only [mem_union,isolatedLocus,Set.mem_sdiff] at *
  tauto

theorem transfer_5_1_1_3_14_b : IsClosed S ↔ S = closure S :=
  closure_eq_iff_isClosed.symm.trans eq_comm

private theorem discreteTrace (n : ℕ) [NeZero n] :
    ∃ S : Set (E n), isolatedLocus S = S ∧ ¬IsClosed S := by
  let i : Fin n := ⟨0,Nat.pos_of_ne_zero (NeZero.ne n)⟩
  let g : ℝ → E n := fun t => EuclideanSpace.single i t
  have l (t : ℝ) : g t i = t := by simp [g]
  have c : Continuous g := by
    rw [continuous_piLp]; intro j; by_cases h : j = i
    · subst j; simp [l]; exact continuous_id
    · simp [g,EuclideanSpace.single_apply,h,Ne.symm h]; exact continuous_const
  let S := g '' Chapter01.reciprocals
  have p : g ⁻¹' S = Chapter01.reciprocals := by
    ext t; constructor
    · rintro ⟨s,hs,e⟩
      have := congrArg (fun z : E n => z i) e
      rwa [← show s = t by simpa only [l] using this]
    · exact fun h => mem_image_of_mem _ h
  refine ⟨S,Subset.antisymm sdiff_subset ?_,fun q =>
    Chapter01.reciprocalNotClosed (p ▸ q.preimage c)⟩
  rintro _ ⟨t,ht,rfl⟩
  refine ⟨mem_image_of_mem _ ht,fun a => ?_⟩
  have u : t ∈ Chapter01.isolated Chapter01.reciprocals := by
    rw [Chapter01.exercise_1_3_11_d.2.2.2.1]; exact ht
  apply u.2
  apply accPt_iff_nhds.mpr
  intro U hU
  have k : (fun y : E n => y i) ⁻¹' U ∈ 𝓝 (g t) :=
    (coord i).continuousAt.preimage_mem_nhds (by simpa only [l] using hU)
  obtain ⟨y,⟨hy,s,hs,rfl⟩,ne⟩ := accPt_iff_nhds.mp a _ k
  exact ⟨s,⟨by simpa only [mem_preimage,l] using hy,hs⟩,fun e => ne (congrArg g e)⟩

theorem transfer_5_1_1_3_15 (n : ℕ) [NeZero n] :
    (∀ S : Set (E n), derivedSet S = ∅ → isolatedLocus S = S) ∧
    ∃ S : Set (E n), isolatedLocus S = S ∧ derivedSet S ≠ ∅ := by
  obtain ⟨S,e,h⟩ := discreteTrace n
  refine ⟨fun T t => by simp [isolatedLocus,t],S,e,fun q => h ?_⟩
  rw [transfer_5_1_1_3_14_b,closure_eq_self_union_derivedSet,q,union_empty]

abbrev transfer_5_1_1_3_19_a := @isClosed_frontier

abbrev transfer_5_1_1_3_19_b := @isOpen_interior

theorem transfer_5_1_1_3_19_c : IsOpen (interior Sᶜ) := isOpen_interior

abbrev transfer_5_1_1_3_19_d := @isClosed_derivedSet

abbrev transfer_5_1_1_3_19_e := @closure_closure

theorem transfer_5_1_1_3_20_a (n : ℕ) [NeZero n] :
    ∃ S : Set (E n), ¬IsClosed (isolatedLocus S) := by
  obtain ⟨S,e,h⟩ := discreteTrace n; exact ⟨S,by rwa [e]⟩

theorem transfer_5_1_1_3_20_b (n : ℕ) :
    IsOpen (∅ : Set (E n)) ∧ ¬∃ x ∈ (∅ : Set (E n)), ∃ y ∈ (∅ : Set (E n)), x ≠ y := by simp

private theorem boundaryEverywhere (n : ℕ) [NeZero n] :
    ∃ S : Set (E n), closure S = univ ∧ interior S = ∅ ∧ interior Sᶜ = ∅ ∧ frontier S = univ := by
  obtain ⟨S,q,d⟩ := TopologicalSpace.exists_countable_dense (E n)
  have h := interior_eq_empty_iff_dense_compl.mpr (q.dense_compl ℝ)
  refine ⟨S,d.closure_eq,h,by simpa using interior_eq_empty_iff_dense_compl.mpr (show Dense Sᶜᶜ by simpa using d),?_⟩
  simp [frontier,d.closure_eq,h]

theorem transfer_5_1_1_3_20_c (n : ℕ) [NeZero n] :
    ∃ S : Set (E n), frontier (S ∪ Sᶜ) ≠ frontier S ∪ frontier Sᶜ := by
  obtain ⟨S,_,_,_,h⟩ := boundaryEverywhere n; exact ⟨S,by simp [frontier_compl,h,Set.empty_ne_univ]⟩

theorem transfer_5_1_1_3_20_d (n : ℕ) [NeZero n] :
    ∃ S : Set (E n), frontier (S ∩ Sᶜ) ≠ frontier S ∩ frontier Sᶜ := by
  obtain ⟨S,_,_,_,h⟩ := boundaryEverywhere n; exact ⟨S,by simp [frontier_compl,h,Set.empty_ne_univ]⟩

theorem transfer_5_1_1_3_20_f (n : ℕ) [NeZero n] :
    ∃ S : Set (E n), frontier (frontier S) ≠ frontier S := by
  obtain ⟨S,_,_,_,h⟩ := boundaryEverywhere n; exact ⟨S,by simp [h,Set.empty_ne_univ]⟩

theorem transfer_5_1_1_3_20_g (n : ℕ) [NeZero n] :
    ∃ S : Set (E n), frontier (closure S) ≠ frontier S := by
  obtain ⟨S,e,_,_,h⟩ := boundaryEverywhere n; exact ⟨S,by simp [e,h,Set.empty_ne_univ]⟩

theorem transfer_5_1_1_3_20_h (n : ℕ) [NeZero n] :
    ∃ S : Set (E n), interior (S ∪ Sᶜ) ≠ interior S ∪ interior Sᶜ := by
  obtain ⟨S,_,e,f,_⟩ := boundaryEverywhere n; exact ⟨S,by simp [e,f]⟩

abbrev transfer_5_1_1_3_21 := @theorem_5_1_18

abbrev ComplementsOfEuclideanIntersections := @transfer_5_1_1_3_7_a -- 309:4-5
abbrev ComplementsOfEuclideanUnions := @transfer_5_1_1_3_7_b -- 309:4-5
abbrev FiniteIntersectionsOfOpenSets := @transfer_5_1_1_3_8_a -- 309:4-5
abbrev ShrinkingBallsLoseOpenness := @transfer_5_1_1_3_8_b -- 309:4-5
abbrev FiniteUnionsOfClosedSets := @transfer_5_1_1_3_9_a -- 309:4-5
abbrev ExpandingComplementsLoseClosedness := @transfer_5_1_1_3_9_b -- 309:4-5
abbrev EnlargeAnyNeighborhood := @transfer_5_1_1_3_10_a -- 309:4-5
abbrev IntersectFinitelyManyNeighborhoods := @transfer_5_1_1_3_10_b -- 309:4-5
abbrev AccumulationInsideOrOnFrontier := @transfer_5_1_1_3_12 -- 309:4-5
abbrev IsolatedPointsBorderTheComplement := @transfer_5_1_1_3_13 -- 309:4-5
abbrev FrontierPointsEitherAccumulateOrAreIsolated := @transfer_5_1_1_3_14_a -- 309:4-5
abbrev ClosedExactlyWhenClosureFixed := @transfer_5_1_1_3_14_b -- 309:4-5
abbrev AllIsolatedDoesNotExcludeExternalLimits := @transfer_5_1_1_3_15 -- 309:4-5
abbrev ClosedEuclideanFrontier := @transfer_5_1_1_3_19_a -- 309:4-5
abbrev OpenEuclideanInterior := @transfer_5_1_1_3_19_b -- 309:4-5
abbrev OpenEuclideanExterior := @transfer_5_1_1_3_19_c -- 309:4-5
abbrev EuclideanLimitLocusIsClosed := @transfer_5_1_1_3_19_d -- 309:4-5
abbrev ClosingTwice := @transfer_5_1_1_3_19_e -- 309:4-5
abbrev NonclosedEuclideanIsolatedLocus := @transfer_5_1_1_3_20_a -- 309:4-5
abbrev OpenWithoutTwoPoints := @transfer_5_1_1_3_20_b -- 309:4-5
abbrev UnionCanEraseBothFrontiers := @transfer_5_1_1_3_20_c -- 309:4-5
abbrev IntersectionCanEraseBothFrontiers := @transfer_5_1_1_3_20_d -- 309:4-5
abbrev FrontierIsNotIdempotent := @transfer_5_1_1_3_20_f -- 309:4-5
abbrev ClosureCanEraseTheFrontier := @transfer_5_1_1_3_20_g -- 309:4-5
abbrev UnionCanCreateInterior := @transfer_5_1_1_3_20_h -- 309:4-5
abbrev CoversCharacterizeClosedBoundedSets := @transfer_5_1_1_3_21 -- 309:4-5

end Trench.IntroductionToRealAnalysis.Chapter05
