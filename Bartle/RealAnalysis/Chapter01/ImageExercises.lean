import Bartle.RealAnalysis.Chapter01.Maps

/-! §1.1, Exercises 8–13. -/

namespace Bartle.RealAnalysis.Chapter01

open Set

noncomputable abbrev reciprocalSquare (x : ℝ) := 1 / x^2

theorem exercise_1_1_8_a :
    Icc (1 : ℝ) 2 ⊆ {x | x ≠ 0} ∧ reciprocalSquare '' Icc 1 2 = Icc (1/4) 1 := by
  refine ⟨fun x hx => ne_of_gt (lt_of_lt_of_le zero_lt_one hx.1), ?_⟩
  ext y
  constructor
  · rintro ⟨x,⟨h,k⟩,rfl⟩
    have hp : 0 < x^2 := by nlinarith
    exact ⟨(le_div_iff₀ hp).mpr (by nlinarith), (div_le_iff₀ hp).mpr (by nlinarith)⟩
  · rintro ⟨h,k⟩
    have hy : 0 < y := by linarith
    have hlo : 1 ≤ 1/y := (le_div_iff₀ hy).mpr (by linarith)
    have hhi : 1/y ≤ 4 := (div_le_iff₀ hy).mpr (by linarith)
    have he := Real.sq_sqrt (show 0 ≤ 1/y by linarith)
    have := Real.sqrt_nonneg (1/y)
    refine ⟨√(1/y), ⟨by nlinarith,by nlinarith⟩, ?_⟩
    rw [reciprocalSquare, he, one_div_one_div]

theorem exercise_1_1_8_b :
    {x | x ≠ 0} ∩ reciprocalSquare ⁻¹' Icc 1 4 =
      Icc (-1) (-1/2) ∪ Icc (1/2) 1 := by
  ext x
  change (x ≠ 0 ∧ 1 ≤ 1/x^2 ∧ 1/x^2 ≤ 4) ↔
    (-1 ≤ x ∧ x ≤ -1/2) ∨ (1/2 ≤ x ∧ x ≤ 1)
  constructor
  · rintro ⟨hx,h,k⟩
    have hp := sq_pos_of_ne_zero hx
    have hlo := (le_div_iff₀ hp).mp h
    have hhi := (div_le_iff₀ hp).mp k
    have hb := (square_bounds (x := x) (r := 1) (by norm_num)).mp (by linarith)
    by_cases l : x ≤ -1/2
    · exact Or.inl ⟨hb.1,l⟩
    right
    refine ⟨?_,hb.2⟩
    by_contra! h'
    nlinarith [mul_pos (show 0 < x+1/2 by linarith) (show 0 < 1/2-x by linarith)]
  · intro h
    have hx : x ≠ 0 := by rcases h with h|h <;> linarith
    have hp := sq_pos_of_ne_zero hx
    refine ⟨hx,(le_div_iff₀ hp).mpr ?_,(div_le_iff₀ hp).mpr ?_⟩ <;>
      rcases h with ⟨h,k⟩|⟨h,k⟩ <;> nlinarith

noncomputable abbrev shift (x : ℝ) := x+2

theorem hint_1_1_9_a : shift '' Icc 0 1 = Icc 2 3 ∧ square '' Icc 2 3 = Icc 4 9 := by
  constructor
  · ext y
    constructor
    · rintro ⟨x,⟨hx,k⟩,rfl⟩
      exact ⟨by unfold shift; linarith, by unfold shift; linarith⟩
    · rintro ⟨h,k⟩
      exact ⟨y-2,⟨by linarith, by linarith⟩, by unfold shift; ring⟩
  · ext y
    constructor
    · rintro ⟨x,⟨hx,k⟩,rfl⟩
      exact ⟨by unfold square; nlinarith, by unfold square; nlinarith⟩
    · rintro ⟨h,k⟩
      have he := Real.sq_sqrt (show 0 ≤ y by linarith)
      have := Real.sqrt_nonneg y
      exact ⟨√y,⟨by nlinarith, by nlinarith⟩,he⟩

theorem exercise_1_1_9_a : (square ∘ shift) '' Icc 0 1 = Icc 4 9 := by
  rw [image_comp, hint_1_1_9_a.1, hint_1_1_9_a.2]

theorem exercise_1_1_9_b : (square ∘ shift) ⁻¹' Icc 0 4 = Icc (-4) 0 := by
  rw [theorem_1_1_14, example_1_1_8_a_preimage.1]
  ext x
  change (-2 ≤ x+2 ∧ x+2 ≤ 2) ↔ -4 ≤ x ∧ x ≤ 0
  constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith

private theorem segment_images :
    square '' Icc (-1) 0 = Icc 0 1 ∧ square '' Icc 0 1 = Icc 0 1 := by
  have e : square '' Icc 0 1 = Icc 0 1 := by simpa using square_segment 1 (by norm_num)
  refine ⟨Eq.trans ?_ e,e⟩
  ext y
  constructor <;> rintro ⟨x,⟨h,k⟩,rfl⟩ <;>
    exact ⟨-x,⟨by linarith,by linarith⟩, by simp [square]⟩

theorem exercise_1_1_10 :
    let E := Icc (-1 : ℝ) 0
    let F := Icc (0 : ℝ) 1
    E ∩ F = {0} ∧ square '' (E ∩ F) = {0} ∧
    square '' E = Icc 0 1 ∧ square '' F = Icc 0 1 ∧
    square '' (E ∩ F) ⊂ square '' E ∩ square '' F := by
  intro E F
  have e : E ∩ F = {0} := by
    ext x
    exact ⟨fun h => le_antisymm h.1.2 h.2.1, by rintro (rfl : x = 0); norm_num [E,F]⟩
  have h : square '' (E ∩ F) = {0} := by rw [e]; simp [square]
  refine ⟨e,h,segment_images.1,segment_images.2,?_⟩
  rw [h, show square '' E = _ from segment_images.1, show square '' F = _ from segment_images.2,
    inter_self]
  exact ssubset_iff_exists.mpr ⟨by simp,1, by norm_num,by norm_num⟩

private theorem delete_origin (E : Set ℝ) :
    square '' (E \ {0}) = (square '' E) \ {0} := by
  ext y
  constructor
  · rintro ⟨x,⟨h,hx⟩,rfl⟩
    exact ⟨⟨x,h,rfl⟩,pow_ne_zero 2 (show x ≠ 0 from hx)⟩
  · rintro ⟨⟨x,h,rfl⟩,he⟩
    exact ⟨x,⟨h,by rintro (rfl : x = 0); exact he (by simp [square])⟩,rfl⟩

theorem exercise_1_1_10_deleted :
    let E := Icc (-1 : ℝ) 0 \ {0}
    let F := Icc (0 : ℝ) 1 \ {0}
    E ∩ F = ∅ ∧ square '' (E ∩ F) = ∅ ∧ square '' E = Ioc 0 1 ∧ square '' F = Ioc 0 1 ∧
    square '' (E ∩ F) ⊂ square '' E ∩ square '' F := by
  intro E F
  have e : E ∩ F = ∅ := eq_empty_iff_forall_notMem.mpr fun _ h =>
    h.1.2 (le_antisymm h.1.1.2 h.2.1.1)
  have d : Icc (0 : ℝ) 1 \ {0} = Ioc 0 1 := by
    ext x
    simp only [mem_sdiff,mem_singleton_iff,mem_Icc,mem_Ioc]
    exact ⟨fun h => ⟨lt_of_le_of_ne h.1.1 (Ne.symm h.2),h.1.2⟩,
      fun h => ⟨⟨h.1.le,h.2⟩,h.1.ne'⟩⟩
  rw [e,image_empty]
  unfold E F
  rw [delete_origin,delete_origin,segment_images.1,segment_images.2,d,inter_self]
  exact ⟨rfl,rfl,rfl,rfl,ssubset_iff_exists.mpr ⟨empty_subset _,1,by norm_num,by simp⟩⟩

theorem exercise_1_1_11 :
    let E := Icc (-1 : ℝ) 0
    let F := Icc (0 : ℝ) 1
    E \ F = Ico (-1) 0 ∧ square '' E \ square '' F = ∅ ∧
    ¬square '' (E \ F) ⊆ square '' E \ square '' F := by
  intro E F
  have d : E \ F = Ico (-1) 0 := by
    ext x
    simp only [E,F,mem_sdiff,mem_Icc,mem_Ico]
    constructor
    · rintro ⟨⟨h,k⟩,hn⟩
      exact ⟨h,lt_of_not_ge fun h' => hn ⟨h',by linarith⟩⟩
    · rintro ⟨h,k⟩
      exact ⟨⟨h,k.le⟩,fun h' => k.not_ge h'.1⟩
  have he : square '' E \ square '' F = ∅ := by simp [E,F,segment_images.1,segment_images.2]
  refine ⟨d,he,?_⟩
  rw [d,he]
  exact fun h => h (show square (-1) ∈ square '' Ico (-1) 0 from ⟨-1,by norm_num,rfl⟩)

variable {A B : Type*} (f : A → B)

theorem exercise_1_1_12 (E F : Set A) :
    f '' (E ∪ F) = f '' E ∪ f '' F ∧ f '' (E ∩ F) ⊆ f '' E ∩ f '' F :=
  ⟨image_union ..,image_inter_subset ..⟩

theorem exercise_1_1_13 (G H : Set B) :
    f ⁻¹' (G ∪ H) = f ⁻¹' G ∪ f ⁻¹' H ∧ f ⁻¹' (G ∩ H) = f ⁻¹' G ∩ f ⁻¹' H :=
  ⟨rfl,example_1_1_8_b f G H⟩

abbrev ReciprocalSquareImage := @exercise_1_1_8_a
abbrev ReciprocalSquarePreimage := @exercise_1_1_8_b
abbrev ShiftThenSquare := @hint_1_1_9_a
abbrev ShiftedSquareImage := @exercise_1_1_9_a
abbrev ShiftedSquarePreimage := @exercise_1_1_9_b
abbrev StrictImageIntersection := @exercise_1_1_10
abbrev DeleteSharedEndpoint := @exercise_1_1_10_deleted
abbrev DifferenceFailure := @exercise_1_1_11
abbrev ForwardSetLaws := @exercise_1_1_12
abbrev BackwardSetLaws := @exercise_1_1_13

end Bartle.RealAnalysis.Chapter01
