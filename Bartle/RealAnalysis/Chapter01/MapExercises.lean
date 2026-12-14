import Bartle.RealAnalysis.Chapter01.Maps
import Mathlib.Logic.Equiv.Set
import Mathlib.Tactic.Positivity

/-! §1.1, Exercises 14–22. -/

namespace Bartle.RealAnalysis.Chapter01

open Set Function

theorem exercise_1_1_14 :
    BijOn (fun x : ℝ => x / √(x^2+1)) univ (Ioo (-1) 1) := by
  let f := fun x : ℝ => x / √(x^2+1)
  let g := fun y : ℝ => y / √(1-y^2)
  have h : InvOn g f univ (Ioo (-1) 1) := by
    constructor
    · intro x _
      have hx : 0 < x^2+1 := by positivity
      have eq : 1 - (f x)^2 = 1/(x^2+1) := by
        unfold f
        rw [div_pow, Real.sq_sqrt hx.le]
        field_simp
        <;> ring
      change f x / √(1 - (f x)^2) = x
      rw [eq, Real.sqrt_div zero_le_one, Real.sqrt_one]
      unfold f
      field_simp
    · intro y hy
      have hy' : 0 < 1-y^2 := by
        nlinarith [mul_pos (sub_pos.mpr hy.2) (show 0 < y+1 by linarith [hy.1])]
      have eq : (g y)^2+1 = 1/(1-y^2) := by
        unfold g
        rw [div_pow,Real.sq_sqrt hy'.le]
        field_simp
        <;> ring
      change g y / √((g y)^2+1) = y
      rw [eq, Real.sqrt_div zero_le_one, Real.sqrt_one]
      unfold g
      field_simp
  refine h.bijOn ?_ (fun _ _ => mem_univ _)
  intro x _
  have hs : 0 < √(x^2+1) := by positivity
  have he := Real.sq_sqrt (show 0 ≤ x^2+1 by positivity)
  refine ⟨(lt_div_iff₀ hs).mpr ?_,(div_lt_iff₀ hs).mpr ?_⟩
  · by_contra! hn
    nlinarith [mul_nonneg (show 0 ≤ -x-√(x^2+1) by linarith) (show 0 ≤ -x+√(x^2+1) by linarith)]
  · by_contra! hn
    nlinarith [mul_nonneg (show 0 ≤ x-√(x^2+1) by linarith) (show 0 ≤ x+√(x^2+1) by linarith)]

theorem exercise_1_1_15 (a b : ℝ) (hab : a < b) :
    BijOn (fun x => (x-a)/(b-a)) (Ioo a b) (Ioo 0 1) := by
  have d := sub_pos.mpr hab
  refine ⟨fun x hx => ⟨div_pos (sub_pos.mpr hx.1) d, (div_lt_iff₀ d).mpr (by linarith [hx.2])⟩,
    ?_, ?_⟩
  · intro x _ y _ e
    have he : x-a = y-a := by
      calc
        x-a = (x-a)/(b-a)*(b-a) := (div_mul_cancel₀ _ d.ne').symm
        _ = (y-a)/(b-a)*(b-a) := congrArg (· * (b-a)) e
        _ = y-a := div_mul_cancel₀ _ d.ne'
    linarith
  · intro y hy
    refine ⟨a+y*(b-a), ⟨by linarith [mul_pos hy.1 d],
      by linarith [mul_pos (sub_pos.mpr hy.2) d]⟩, ?_⟩
    exact (div_eq_iff d.ne').mpr (by ring)

theorem exercise_1_1_16 : ∃ f g : ℝ → ℝ, f ≠ g ∧ f ∘ g = g ∘ f := by
  refine ⟨fun x => x+1, fun x => x+2, fun h => ?_, ?_⟩
  · have := congrFun h 0
    norm_num at this
  · funext x; simp only [comp_apply]; ring

variable {A B C : Type*} (f : A → B)

theorem exercise_1_1_17_a (E : Set A) :
    (Injective f → f ⁻¹' (f '' E) = E) ∧
    ¬Injective square ∧ square ⁻¹' (square '' Icc 0 2) ≠ Icc 0 2 :=
  ⟨preimage_image_eq E,p022_l41.1,example_1_1_8_a_preimage.2⟩

theorem exercise_1_1_17_b (H : Set B) :
    (Surjective f → f '' (f ⁻¹' H) = H) ∧
    ¬Surjective square ∧ square '' (square ⁻¹' Icc (-1) 1) ≠ Icc (-1) 1 :=
  ⟨image_preimage_eq H,fun h => example_1_1_8_a_targets.2.2 (image_preimage_eq _ h),
    example_1_1_8_a_targets.2.2⟩

theorem exercise_1_1_18_a (h : Injective f) :
    (∀ x, (Equiv.ofInjective f h).symm (rangeFactorization f x) = x) ∧
    (∀ y, f ((Equiv.ofInjective f h).symm y) = y.val) :=
  ⟨Equiv.ofInjective_symm_apply h, Equiv.apply_ofInjective_symm h⟩

theorem exercise_1_1_18_b (h : Bijective f) : Bijective (Equiv.ofBijective f h).symm :=
  (Equiv.ofBijective f h).symm.bijective

theorem exercise_1_1_19 (g : B → C) (hf : Bijective f) (hg : Bijective g) :
    Bijective (g ∘ f) := hg.comp hf

theorem exercise_1_1_20_a (g : B → C) (h : Injective (g ∘ f)) : Injective f :=
  fun _ _ e => h (congrArg g e)

theorem exercise_1_1_20_b (g : B → C) (h : Surjective (g ∘ f)) : Surjective g := by
  intro c
  obtain ⟨a,ha⟩ := h c
  exact ⟨f a,ha⟩

theorem exercise_1_1_21 (g : B → C) (H : Set C) :
    (g ∘ f) ⁻¹' H = f ⁻¹' (g ⁻¹' H) := theorem_1_1_14 f g H

theorem exercise_1_1_22 (g : B → A) (h : LeftInverse g f) (k : RightInverse g f) :
    ∃ hf : Bijective f, g = (Equiv.ofBijective f hf).symm := by
  let hf : Bijective f := ⟨h.injective,k.surjective⟩
  refine ⟨hf,funext fun b => hf.1 ?_⟩
  exact (k b).trans ((Equiv.ofBijective f hf).apply_symm_apply b).symm

abbrev CompressLine := @exercise_1_1_14
abbrev AffineNormalization := @exercise_1_1_15
abbrev CommutingTranslations := @exercise_1_1_16
abbrev InjectiveRoundTrip := @exercise_1_1_17_a
abbrev SurjectiveRoundTrip := @exercise_1_1_17_b
abbrev InverseOnRange := @exercise_1_1_18_a
abbrev InverseBijection := @exercise_1_1_18_b
abbrev BijectionComposition := @exercise_1_1_19
abbrev InnerInjection := @exercise_1_1_20_a
abbrev OuterSurjection := @exercise_1_1_20_b
abbrev CompositePullback := @exercise_1_1_21
abbrev UniqueTwoSidedInverse := @exercise_1_1_22

end Bartle.RealAnalysis.Chapter01
