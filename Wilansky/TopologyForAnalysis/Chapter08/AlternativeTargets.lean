import Wilansky.TopologyForAnalysis.Chapter08.Boundedness
import Mathlib.Topology.Instances.EReal.Lemmas

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter08
open Set Topology
variable {X K : Type*} [TopologicalSpace X] [T35Space X] [TopologicalSpace K]

theorem problem_8_6_202_two [CompactSpace K] [T2Space K] (j : ℝ → K)
    (embedding : IsEmbedding j) (z : Beta X) :
    z ∈ Upsilon X ↔ ∀ f : C(X,ℝ),
      extendCompact (⟨j ∘ f,embedding.continuous.comp f.continuous⟩ : C(X,K)) z ∈ range j := by
  let D := insert z (range eta)
  have inside : range (eta (X := X)) ⊆ D := subset_insert _ _
  let test (f : C(X,ℝ)) : C(X,K) := ⟨j ∘ f,embedding.continuous.comp f.continuous⟩
  let extend (f : C(X,ℝ)) := extendCompact (test f)
  constructor
  · intro finite f
    obtain ⟨F,agrees⟩ := (p180_l36 z f).mpr (finite f)
    have equality : extend f ∘ (Subtype.val : D → Beta X) = j ∘ F :=
      (liftDense inside etaDense).equalizer ((extend f).continuous.comp continuous_subtype_val)
        (embedding.continuous.comp F.continuous)
        (funext fun x => (extendCompact_eta (test f) x).trans (congrArg j (congrFun agrees x).symm))
    exact ⟨F ⟨z,mem_insert _ _⟩,(congrFun equality ⟨z,mem_insert _ _⟩).symm⟩
  · intro allTests f
    apply (p180_l36 z f).mp
    let restricted : C(↥D,K) := ⟨fun t => extend f t.val,
      (extend f).continuous.comp continuous_subtype_val⟩
    have finite (t : D) : restricted t ∈ range j := by
      rcases t with ⟨t,hit⟩
      rcases hit with rfl | ⟨x,rfl⟩
      · exact allTests f
      · exact ⟨f x,(extendCompact_eta (test f) x).symm⟩
    obtain ⟨F,agrees⟩ := liftThrough embedding restricted finite
    exact ⟨F,funext fun x => embedding.injective
      ((agrees ⟨eta x,inside (mem_range_self x)⟩).trans (extendCompact_eta (test f) x))⟩
abbrev CompactRealTargetIndependentFiniteLocus := @problem_8_6_202_two

theorem problem_8_6_202_extended (z : Beta X) :
    z ∈ Upsilon X ↔ ∀ f : C(X,ℝ),
      extendCompact (⟨fun x => ↑(f x),EReal.isEmbedding_coe.continuous.comp f.continuous⟩ :
        C(X,EReal)) z ∈ range ((↑) : ℝ → EReal) :=
  problem_8_6_202_two _ EReal.isEmbedding_coe z
abbrev TwoEndpointRealCompactificationSameFiniteLocus := @problem_8_6_202_extended

theorem problem_8_6_202_half (z : Beta X) :
    z ∈ Upsilon X ↔ ∀ F : C(Beta X,ℝ), (∀ y, F y ∈ Icc (0 : ℝ) 1) →
      (∀ x, F (eta x) ∈ Ico (0 : ℝ) 1) → F z ∈ Ico (0 : ℝ) 1 := by
  constructor
  · intro finite F bounds original
    refine ⟨(bounds z).1,lt_of_le_of_ne (bounds z).2 ?_⟩
    intro equal
    let gap : C(↥(Upsilon X),ℝ) :=
      ⟨fun y => F y.val - 1,(F.continuous.comp continuous_subtype_val).sub continuous_const⟩
    obtain ⟨x,zero⟩ := problem_8_5_9 upsilonEmbedding upsilonDense upsilonExtends
      (F := gap) (y := ⟨z,finite⟩) (sub_eq_zero.mpr equal)
    exact (original x).2.ne (sub_eq_zero.mp zero)
  · intro tests
    by_contra outside
    obtain ⟨F,zero,nowhere⟩ := remainderZero outside
    let G : C(Beta X,ℝ) := ⟨fun y => max 0 (1 - |F y|),
      continuous_const.max (continuous_const.sub F.continuous.abs)⟩
    have bounds (y : Beta X) : G y ∈ Icc (0 : ℝ) 1 :=
      ⟨le_max_left ..,max_le zero_le_one (sub_le_self _ (abs_nonneg _))⟩
    have original (x : X) : G (eta x) ∈ Ico (0 : ℝ) 1 :=
      ⟨(bounds _).1,max_lt zero_lt_one (sub_lt_self _ (abs_pos.mpr (nowhere x)))⟩
    have value : G z = 1 := by change max 0 (1 - |F z|) = 1; simp [zero]
    exact (tests G bounds original).2.ne value
abbrev HalfOpenIntervalTestsSameFiniteLocus := @problem_8_6_202_half

end Wilansky.TopologyForAnalysis.Chapter08
