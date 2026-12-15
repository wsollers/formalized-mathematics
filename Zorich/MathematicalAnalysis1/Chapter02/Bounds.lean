import Zorich.MathematicalAnalysis1.Chapter02.FieldLaws

namespace Zorich.MathematicalAnalysis1.Chapter02
noncomputable section
open Set
variable (X : Set ℝ) (a b : ℝ)

-- 65:9-12 definition OneSidedBounds | The two bound sets and their nonemptiness predicates.
abbrev definition_2_1_2 := (upperBounds X, lowerBounds X, BddAbove X, BddBelow X)

-- 65:13-13 definition BothBounds | Two-sided boundedness.
abbrev definition_2_1_3 := BddAbove X ∧ BddBelow X

-- 65:14-29 definition ExtremeElements | Largest and smallest members.
abbrev definition_2_1_4 := (IsGreatest X a, IsLeast X a)

-- 65:30-31 claim UniqueExtrema | Both extrema are unique when attained.
theorem p065_l30 : (IsGreatest X a → IsGreatest X b → a = b) ∧
    (IsLeast X a → IsLeast X b → a = b) :=
  ⟨fun h k => h.unique k, fun h k => h.unique k⟩

-- 65:32-35 example HalfOpenExtrema | Bounded unit intervals may lack a greatest or a least member.
theorem p065_l34 :
    definition_2_1_3 (Ico (0 : ℝ) 1) ∧ IsLeast (Ico (0 : ℝ) 1) 0 ∧
    (¬ ∃ x, IsGreatest (Ico (0 : ℝ) 1) x) ∧ definition_2_1_3 (Ioc (0 : ℝ) 1) ∧
    ¬ ∃ x, IsLeast (Ioc (0 : ℝ) 1) x := by
  refine ⟨⟨⟨1, fun _ hx => hx.2.le⟩, ⟨0, fun _ hx => hx.1⟩⟩, isLeast_Ico zero_lt_one,
    ?_, ⟨⟨1, fun _ hx => hx.2⟩, ⟨0, fun _ hx => hx.1.le⟩⟩, ?_⟩
  · rintro ⟨x,h⟩
    exact h.1.2.ne (h.isLUB.unique (isLUB_Ico zero_lt_one))
  · rintro ⟨x,h⟩
    exact h.1.1.ne' (h.isGLB.unique (isGLB_Ioc zero_lt_one))

-- 65:36-38 definition ExactUpperBound | Least member of the upper bounds.
abbrev definition_2_1_5 := IsLUB X a

-- 65:40-66:5 claim ApproachingSupremum | Separate the bound clause from approximation from below.
theorem p065_l40_corrected : IsLUB X a ↔ a ∈ upperBounds X ∧ ∀ b < a, ∃ x ∈ X, b < x := by
  constructor
  · intro h
    refine ⟨h.1, fun b hb => ?_⟩
    obtain ⟨x,hx,hb',_⟩ := h.exists_between hb
    exact ⟨x,hx,hb'⟩
  · rintro ⟨h,k⟩
    refine ⟨h, fun {b} hb => le_of_not_gt fun e => ?_⟩
    obtain ⟨x,hx,hx'⟩ := k b e
    exact hx'.not_ge (hb hx)

-- 66:6-18 definition ExactLowerBound | Greatest member of the lower bounds.
abbrev definition_2_1_6 := IsGLB X a

-- 66:8-18 claim ApproachingInfimum | Separate the bound clause from approximation from above.
theorem p066_l09_corrected : IsGLB X a ↔ a ∈ lowerBounds X ∧ ∀ b > a, ∃ x ∈ X, x < b := by
  constructor
  · intro h
    refine ⟨h.1, fun b hb => ?_⟩
    obtain ⟨x,hx,_,hb'⟩ := h.exists_between hb
    exact ⟨x,hx,hb'⟩
  · rintro ⟨h,k⟩
    refine ⟨h, fun {b} hb => le_of_not_gt fun e => ?_⟩
    obtain ⟨x,hx,hx'⟩ := k b e
    exact hx'.not_ge (hb hx)

-- 65:40-66:16 counterexample EmptyBoundScope | Both nested displays hold vacuously on the empty set, which has neither real bound extremum.
theorem p065_l40_obstruction :
    (∀ x ∈ (∅ : Set ℝ), x ≤ a ∧ ∀ b < a, ∃ y ∈ (∅ : Set ℝ), b < y) ∧
    (∀ x ∈ (∅ : Set ℝ), a ≤ x ∧ ∀ b > a, ∃ y ∈ (∅ : Set ℝ), y < b) ∧
    ¬ IsLUB ∅ a ∧ ¬ IsGLB ∅ a := by
  refine ⟨by simp, by simp, fun h => ?_, fun h => ?_⟩
  · simpa using ((p065_l40_corrected _ _).mp h).2 (a-1) (by linarith)
  · simpa using ((p066_l09_corrected _ _).mp h).2 (a+1) (by linarith)

-- 66:19-29 claim BoundsAsExtrema | Supremum and infimum as extrema of the two bound sets.
theorem p066_l19 : (IsLUB X a ↔ IsLeast (upperBounds X) a) ∧
    (IsGLB X a ↔ IsGreatest (lowerBounds X) a) := ⟨Iff.rfl, Iff.rfl⟩

-- 66:33-42 lemma SupremumPrinciple | Separate a nonempty set from its inhabited upper bounds.
theorem lemma_2_1_sup (hx : X.Nonempty) (hb : BddAbove X) : ∃! a, IsLUB X a := by
  obtain ⟨c,h,k⟩ := completeness_2_1 X (upperBounds X) hx hb fun _ h _ k => k h
  have hc : IsLUB X c := ⟨h,k⟩
  exact ⟨c,hc,fun _ h => h.unique hc⟩

-- 66:43-47 lemma InfimumPrinciple | Separate lower bounds from a nonempty set.
theorem lemma_2_1_inf (hx : X.Nonempty) (hb : BddBelow X) : ∃! a, IsGLB X a := by
  obtain ⟨c,h,k⟩ := completeness_2_1 (lowerBounds X) X hb hx fun _ h _ k => h k
  have hc : IsGLB X c := ⟨k,h⟩
  exact ⟨c,hc,fun _ h => h.unique hc⟩

-- 66:48-67:5 example UnitSupremum | Clip the midpoint at zero to obtain a witness even for negative test bounds.
theorem p066_l48 : IsLUB (Ico (0 : ℝ) 1) 1 ∧
    ∀ q : ℝ, q < 1 → q < (q+1)/2 ∧ (q+1)/2 < 1 := by
  refine ⟨(p065_l40_corrected _ _).mpr ⟨fun _ hx => hx.2.le, fun q hq => ?_⟩, ?_⟩
  · exact ⟨max 0 ((q+1)/2), ⟨le_max_left _ _, max_lt zero_lt_one (by linarith)⟩,
      lt_of_lt_of_le (by linarith) (le_max_right _ _)⟩
  · intro q hq
    constructor <;> linarith

-- 67:6-8 example AttainedInfimum | Minimum implies infimum; the half-open unit interval starts at zero.
theorem p067_l06 : (IsLeast X a → IsGLB X a) ∧ IsGLB (Ico (0 : ℝ) 1) 0 :=
  ⟨IsLeast.isGLB, (isLeast_Ico zero_lt_one).isGLB⟩

abbrev OneSidedBounds := @definition_2_1_2
abbrev BothBounds := @definition_2_1_3
abbrev ExtremeElements := @definition_2_1_4
abbrev UniqueExtrema := @p065_l30
abbrev HalfOpenExtrema := @p065_l34
abbrev ExactUpperBound := @definition_2_1_5
abbrev ApproachingSupremum := @p065_l40_corrected
abbrev ExactLowerBound := @definition_2_1_6
abbrev ApproachingInfimum := @p066_l09_corrected
abbrev EmptyBoundScope := @p065_l40_obstruction
abbrev BoundsAsExtrema := @p066_l19
abbrev SupremumPrinciple := @lemma_2_1_sup
abbrev InfimumPrinciple := @lemma_2_1_inf
abbrev UnitSupremum := @p066_l48
abbrev AttainedInfimum := @p067_l06

end
end Zorich.MathematicalAnalysis1.Chapter02
