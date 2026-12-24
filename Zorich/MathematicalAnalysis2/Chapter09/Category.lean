import Zorich.MathematicalAnalysis2.Chapter09.NestedBalls

namespace Zorich.MathematicalAnalysis2.Chapter09
noncomputable section
open Set Filter Topology Metric

variable {X : Type*} [MetricSpace X]

-- PDF 45:6–9. Failure of density on every open ball.
def p045_l06 (E : Set X) : Prop := ∀ x r, 0 < r → ¬ ball x r ⊆ closure E

theorem p045_l07 (E : Set X) : p045_l06 E ↔
    ∀ x r, 0 < r → ∃ y s, 0 < s ∧ ball y s ⊆ ball x r ∧ Disjoint (ball y s) E := by
  constructor
  · intro nowhere x r positive
    obtain ⟨y,inside,outside⟩ := Set.not_subset.mp (nowhere x r positive)
    have openPart : IsOpen (ball x r ∩ (closure E)ᶜ) :=
      (p022_l29 x r).inter isClosed_closure.isOpen_compl
    obtain ⟨s,small,within⟩ :=
      Metric.isOpen_iff.mp openPart y (show y ∈ ball x r ∩ (closure E)ᶜ from ⟨inside,outside⟩)
    exact ⟨y,s,small,within.trans inter_subset_left,Set.disjoint_left.mpr
      (fun _ near member => (within near).2 (subset_closure member))⟩
  intro smaller x r positive dense
  obtain ⟨y,s,small,inside,disjoint⟩ := smaller x r positive
  have adherent := dense (inside (mem_ball_self small))
  obtain ⟨z,member,near⟩ := Metric.mem_closure_iff.mp adherent s small
  exact Set.disjoint_left.mp disjoint (mem_ball.mpr (by rwa [dist_comm])) member

def p045_l10 (E : Set X) : Prop :=
  ∃ F : ℕ → Set X, (∀ n, p045_l06 (F n)) ∧ E = ⋃ n, F n

def p045_l12 (E : Set X) : Prop := ¬ p045_l10 E

-- PDF 45:13. The empty space is admitted by Definition 1 of §9.1.
theorem exercise_9_5_2_a_obstruction :
    CompleteSpace (∅ : Set ℝ) ∧ ¬ p045_l12 (univ : Set (∅ : Set ℝ)) := by
  refine ⟨isClosed_empty.isComplete.completeSpace_coe,fun second => second ?_⟩
  exact ⟨fun _ => univ,fun _ x => x.property.elim,by ext x; exact x.property.elim⟩

namespace CategoryProof

structure PositiveBall (X : Type*) [MetricSpace X] where
  center : X
  radius : ℝ
  positive : 0 < radius

def PositiveBall.closed (B : PositiveBall X) := closedBall B.center B.radius

lemma refineBall {E : Set X} (nowhere : p045_l06 E) (n : ℕ) (B : PositiveBall X) :
    ∃ C : PositiveBall X, C.closed ⊆ B.closed ∧ Disjoint C.closed E ∧
      C.radius ≤ 1 / ((n : ℝ)+1) := by
  obtain ⟨y,s,small,inside,avoids⟩ := (p045_l07 E).mp nowhere B.center B.radius B.positive
  let C : PositiveBall X :=
    ⟨y,min (s / 2) (1 / ((n : ℝ)+1)),lt_min (half_pos small) (by positivity)⟩
  have smaller : C.closed ⊆ ball y s :=
    closedBall_subset_ball ((min_le_left _ _).trans_lt (half_lt_self small))
  exact ⟨C,smaller.trans (inside.trans ball_subset_closedBall),avoids.mono_left smaller,
    min_le_right _ _⟩

-- A starting point supplies the first ball. Each step avoids the
-- next proposed nowhere dense piece and makes the radius tend to zero.
theorem outside (complete : CompleteSpace X) (a : X) (F : ℕ → Set X)
    (nowhere : ∀ n, p045_l06 (F n)) : ∃ x, ∀ n, x ∉ F n := by
  choose refineSet step using fun n => refineBall (nowhere n) n
  let chain : ℕ → PositiveBall X := Nat.rec ⟨a,1,zero_lt_one⟩ refineSet
  let B := fun n => chain (n+1)
  have nested : Antitone (fun n => (B n).closed) :=
    antitone_nat_of_succ_le (fun n => (step (n+1) (B n)).1)
  have shrinking : Tendsto (fun n => (B n).radius) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat
      (fun n => (B n).positive.le) (fun n => (step n (chain n)).2.2)
  obtain ⟨x,inside,_⟩ := (exercise_9_5_1_a X).mp complete
    (fun n => (B n).center) _ (fun n => (B n).positive) shrinking nested
  exact ⟨x,fun n => Set.disjoint_left.mp (step n (chain n)).2.1 (inside n)⟩

end CategoryProof

theorem exercise_9_5_2_a_corrected (complete : CompleteSpace X) (inhabited : Nonempty X) :
    p045_l12 (univ : Set X) := by
  rintro ⟨F,nowhere,cover⟩
  obtain ⟨x,outside⟩ := CategoryProof.outside complete inhabited.some F nowhere
  have belongs : x ∈ ⋃ n, F n := cover ▸ mem_univ x
  obtain ⟨n,member⟩ := mem_iUnion.mp belongs
  exact outside n member

-- Applied to a closed cover, part (a) gives the relative ball
-- needed to obtain a uniform derivative bound in part (b).
theorem p045_l13 (complete : CompleteSpace X) (inhabited : Nonempty X)
    (F : ℕ → Set X) (closed : ∀ n, IsClosed (F n)) (cover : ∀ x, ∃ n, x ∈ F n) :
    ∃ n x r, 0 < r ∧ ball x r ⊆ F n := by
  by_contra missing
  apply exercise_9_5_2_a_corrected complete inhabited
  refine ⟨F,fun n x r positive dense => ?_,?_⟩
  · rw [(closed n).closure_eq] at dense
    exact missing ⟨n,x,r,positive,dense⟩
  exact (eq_univ_of_forall (fun x => mem_iUnion.mpr (cover x))).symm

abbrev NowhereDenseInBalls := @p045_l06
abbrev SmallerBallAvoidingSet := @p045_l07
abbrev FirstCategory := @p045_l10
abbrev SecondCategory := @p045_l12
abbrev EmptySpaceFirstCategory := @exercise_9_5_2_a_obstruction
abbrev CompleteSpaceSecondCategory := @exercise_9_5_2_a_corrected
abbrev ClosedCoverContainsBall := @p045_l13

end
end Zorich.MathematicalAnalysis2.Chapter09
