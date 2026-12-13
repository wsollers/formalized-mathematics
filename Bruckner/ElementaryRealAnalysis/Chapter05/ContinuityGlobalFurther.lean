import Bruckner.ElementaryRealAnalysis.Chapter05.ContinuityGlobal
import Bruckner.ElementaryRealAnalysis.Chapter05.IntermediateValues
import Mathlib.Topology.Order.LeftRight

/-! §5.4.4. Exercises 5.4.29–32. The domain of the outside function in a
composition is only the image of the domain of the inside function. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter05

open Set Filter
open scoped Topology

theorem exercise_5_4_29 {A : Set ℝ} {f g : ℝ → ℝ} {x : ℝ} (_hx : x ∈ A)
    (hf : ContinuousWithinAt f A x) (hg : ContinuousWithinAt g (f '' A) (f x)) :
    ContinuousWithinAt (g ∘ f) A x := by
  exact hg.comp hf (mapsTo_image _ _)

abbrev CompositionContinuousRelativeToImage := @exercise_5_4_29

theorem exercise_5_4_29_application {A : Set ℝ} {f : ℝ → ℝ} {x : ℝ} (hx : x ∈ A)
    (hf : ContinuousWithinAt f A x) : ContinuousWithinAt (fun y => |f y|) A x := by
  have ha := continuousOn_univ.mp exercise_5_4_22
  exact exercise_5_4_29 (g := fun y => |y|) hx hf ha.continuousAt.continuousWithinAt

abbrev AbsoluteValueContinuousByRelativeComposition := @exercise_5_4_29_application

abbrev exercise_5_4_30_left (f : ℝ → ℝ) (x : ℝ) : Prop :=
  Tendsto f (𝓝[<] x) (𝓝 (f x))

abbrev LeftContinuityByLimit := exercise_5_4_30_left

abbrev exercise_5_4_30_right (f : ℝ → ℝ) (x : ℝ) : Prop :=
  Tendsto f (𝓝[>] x) (𝓝 (f x))

abbrev RightContinuityByLimit := exercise_5_4_30_right

theorem exercise_5_4_30 {A : Set ℝ} {x : ℝ} (hA : A ∈ 𝓝 x) (f : ℝ → ℝ) :
    ContinuousWithinAt f A x ↔ LeftContinuityByLimit f x ∧ RightContinuityByLimit f x := by
  rw [continuousWithinAt_iff_continuousAt hA]
  exact continuousAt_iff_continuous_left'_right'

abbrev TwoOneSidedContinuitiesCharacterizeContinuity := @exercise_5_4_30

theorem exercise_5_4_31 (f : ℝ → ℝ) :
    ContinuousOn f (Set.univ : Set ℝ) ↔ ∀ K : Set ℝ, IsClosed K → IsClosed (f ⁻¹' K) := by
  rw [continuousOn_univ, continuous_iff_isClosed]

abbrev ContinuityOnRealsByClosedPreimages := exercise_5_4_31

theorem exercise_5_4_31_relative {A : Set ℝ} (_hA : A.Nonempty) (f : ℝ → ℝ) :
    ContinuousOn f A ↔ ∀ K : Set ℝ, IsClosed K → IsClosed (A.restrict f ⁻¹' K) := by
  rw [continuousOn_iff_continuous_restrict, continuous_iff_isClosed]

abbrev ContinuityByRelativelyClosedPreimages := @exercise_5_4_31_relative

private theorem ivpBetweenArguments {a b x y t : ℝ} {f : ℝ → ℝ}
    (hf : IntermediateValueOn f (Ioo a b)) (hx : x ∈ Ioo a b) (hy : y ∈ Ioo a b)
    (ht : t ∈ uIoo (f x) (f y)) : ∃ z ∈ uIoo x y, f z = t := by
  rcases lt_trichotomy x y with h | h | h
  · rw [uIoo_of_lt h]
    exact hf x hx y hy h t ht
  · subst y
    rw [uIoo_self] at ht
    exact False.elim ht
  · rw [uIoo_of_gt h]
    rw [uIoo_comm] at ht
    exact hf y hy x hx h t ht

/-- If both levels at distance `ε / 2` from `f x` had finite fibers,
one neighborhood of `x` could avoid them both. Intermediate values then
prevent every point in that neighborhood from leaving the error band. -/
theorem exercise_5_4_32 {a b x : ℝ} {f : ℝ → ℝ} (hx : x ∈ Ioo a b)
    (hf : IntermediateValueOn f (Ioo a b)) (hd : ¬ ContinuousWithinAt f (Ioo a b) x) :
    ∃ t : ℝ, {z ∈ Ioo a b | f z = t}.Infinite := by
  by_contra hn
  have fin : ∀ t : ℝ, {z ∈ Ioo a b | f z = t}.Finite :=
    fun t => Set.not_infinite.mp fun hi => hn ⟨t, hi⟩
  apply hd
  apply (definition_5_32 hx f).mpr
  intro ε hε
  let L := f x - ε / 2
  let H := f x + ε / 2
  have hl : L < f x := sub_lt_self _ (half_pos hε)
  have hh : f x < H := lt_add_of_pos_right _ (half_pos hε)
  let F := {z ∈ Ioo a b | f z = L} ∪ {z ∈ Ioo a b | f z = H}
  have hF : F.Finite := (fin L).union (fin H)
  have hoff : x ∈ Fᶜ := by
    rintro (h | h)
    · exact hl.ne' h.2
    · exact hh.ne h.2
  obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp hF.isClosed.isOpen_compl x hoff
  refine ⟨δ, hδ, ?_⟩
  intro y hy hxy
  have avoid : ∀ t ∈ uIoo (f x) (f y), t ≠ L ∧ t ≠ H := by
    intro t ht
    obtain ⟨z, hz, hzt⟩ := ivpBetweenArguments hf hx hy ht
    have hzI : z ∈ Ioo a b := uIoo_subset_Ioo (Ioo_subset_Icc_self hx) (Ioo_subset_Icc_self hy) hz
    have hxb : x ∈ Ioo (x - δ) (x + δ) := ⟨sub_lt_self _ hδ, lt_add_of_pos_right _ hδ⟩
    have hyb : y ∈ Ioo (x - δ) (x + δ) := by
      rw [← Real.ball_eq_Ioo, Metric.mem_ball, Real.dist_eq]
      exact hxy
    have hzb : z ∈ Metric.ball x δ := by
      rw [Real.ball_eq_Ioo]
      exact uIoo_subset_Ioo (Ioo_subset_Icc_self hxb) (Ioo_subset_Icc_self hyb) hz
    exact ⟨fun he => hsub hzb (Or.inl ⟨hzI, hzt.trans he⟩),
      fun he => hsub hzb (Or.inr ⟨hzI, hzt.trans he⟩)⟩
  apply abs_lt.mpr
  constructor
  · by_contra! h
    have hyl : f y < L := by unfold L; linarith
    exact (avoid L (mem_uIoo_of_gt hyl hl)).1 rfl
  · by_contra! h
    have hhy : H < f y := by unfold H; linarith
    exact (avoid H (mem_uIoo_of_lt hh hhy)).2 rfl

abbrev DiscontinuousIntermediateValueMapHasInfiniteFiber := @exercise_5_4_32

end Bruckner.ElementaryRealAnalysis.Chapter05
