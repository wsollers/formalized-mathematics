import Bartle.RealAnalysis.Chapter02.Bounds
import Bartle.RealAnalysis.Chapter02.Order

/-! §2.4. Transport bounds through translation, scaling and independent addition. -/
namespace Bartle.RealAnalysis.Chapter02
noncomputable section
open Set

theorem example_2_4_1_a (S : Set ℝ) (h : S.Nonempty) (b : BddAbove S) (a : ℝ) :
    IsLUB ((fun x => a+x) '' S) (a+sSup S) := by
  constructor
  · rintro _ ⟨x,hx,rfl⟩
    exact add_le_add le_rfl (le_csSup b hx)
  · intro v hv
    have k : sSup S ≤ v-a := csSup_le h fun x hx => by
      have t : a+x ≤ v := hv ⟨x,hx,rfl⟩
      linarith
    linarith

theorem example_2_4_1_b (A B : Set ℝ) (ha : A.Nonempty) (hb : B.Nonempty)
    (h : ∀ a ∈ A, ∀ b ∈ B, a ≤ b) :
    BddAbove A ∧ BddBelow B ∧ sSup A ≤ sInf B := by
  obtain ⟨a,had⟩ := ha
  obtain ⟨b,hbd⟩ := hb
  exact ⟨⟨b,fun _ hx => h _ hx b hbd⟩,⟨a,fun _ hy => h a had _ hy⟩,
    le_csInf ⟨b,hbd⟩ fun y hy => csSup_le ⟨a,had⟩ fun x hx => h x hx y hy⟩

abbrev p051_l34 {X : Type*} (f : X → ℝ) := definition_2_3_1_c (range f)

theorem p051_l35 {X : Type*} (f : X → ℝ) :
    (BddAbove (range f) ↔ ∃ b, ∀ x, f x ≤ b) ∧
    (BddBelow (range f) ↔ ∃ b, ∀ x, b ≤ f x) := by
  constructor <;> constructor
  · exact fun ⟨b,h⟩ => ⟨b,fun x => h (mem_range_self x)⟩
  · rintro ⟨b,h⟩; exact ⟨b,by rintro _ ⟨x,rfl⟩; exact h x⟩
  · exact fun ⟨b,h⟩ => ⟨b,fun x => h (mem_range_self x)⟩
  · rintro ⟨b,h⟩; exact ⟨b,by rintro _ ⟨x,rfl⟩; exact h x⟩

theorem p051_l39 {X : Type*} (f : X → ℝ) : p051_l34 f ↔ ∃ b, ∀ x, |f x| ≤ b := by
  unfold p051_l34 definition_2_3_1_c
  rw [(p051_l35 f).1,(p051_l35 f).2]
  constructor
  · rintro ⟨⟨u,hu⟩,⟨l,hl⟩⟩
    exact ⟨max u (-l),fun x => abs_le.mpr ⟨by linarith [hl x,le_max_right u (-l)],
      (hu x).trans (le_max_left _ _)⟩⟩
  · rintro ⟨b,h⟩
    exact ⟨⟨b,fun x => (abs_le.mp (h x)).2⟩,⟨-b,fun x => (abs_le.mp (h x)).1⟩⟩

theorem example_2_4_2_a {X : Type*} [Nonempty X] (f g : X → ℝ)
    (_hf : p051_l34 f) (hg : p051_l34 g) (h : ∀ x, f x ≤ g x) :
    sSup (range f) ≤ sSup (range g) := by
  apply csSup_le (range_nonempty f)
  rintro _ ⟨x,rfl⟩
  exact (h x).trans (le_csSup hg.1 (mem_range_self x))

theorem example_2_4_2_b :
    let D := Icc (0 : ℝ) 1
    (∀ x ∈ D, x^2 ≤ id x) ∧ IsGreatest ((fun x => x^2) '' D) 1 ∧
    IsLeast (id '' D) 0 ∧ IsGreatest (id '' D) 1 ∧ ¬ (∀ x ∈ D, ∀ y ∈ D, x^2 ≤ id y) := by
  simp only [image_id,id_eq]
  refine ⟨?_,⟨⟨1,by simp,by norm_num⟩,?_⟩,isLeast_Icc zero_le_one,isGreatest_Icc zero_le_one,?_⟩
  · rintro x ⟨hx,hx'⟩; nlinarith
  · rintro _ ⟨x,⟨hx,hx'⟩,rfl⟩; nlinarith
  · intro h
    have t := h 1 (by simp) 0 (by simp)
    norm_num at t

theorem p051_l52 (c : ℝ) (hc : 0 ≤ c) :
    let f := fun _ : Unit => (0 : ℝ)
    let g := fun _ : Unit => c
    p051_l34 f ∧ p051_l34 g ∧ (∀ x, f x ≤ g x) ∧ sSup (range f) = 0 ∧ sInf (range g) = c := by
  simp [p051_l34,definition_2_3_1_c,hc]

theorem example_2_4_2_c {X : Type*} [Nonempty X] (f g : X → ℝ) (h : ∀ x y, f x ≤ g y) :
    sSup (range f) ≤ sInf (range g) := by
  refine (example_2_4_1_b _ _ (range_nonempty f) (range_nonempty g) ?_).2.2
  rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
  exact h x y

theorem hint_2_4_4_a (S : Set ℝ) (a v : ℝ) (ha : 0 < a)
    (h : v ∈ upperBounds ((fun x => a*x) '' S)) : v/a ∈ upperBounds S :=
  fun x hx => (le_div_iff₀ ha).mpr ((mul_comm x a).trans_le (h ⟨x,hx,rfl⟩))

theorem exercise_2_4_4_a (S : Set ℝ) (h : S.Nonempty) (b : definition_2_3_1_c S)
    (a : ℝ) (ha : 0 < a) :
    IsGLB ((fun x => a*x) '' S) (a*sInf S) ∧ IsLUB ((fun x => a*x) '' S) (a*sSup S) := by
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · rintro _ ⟨x,hx,rfl⟩; exact mul_le_mul_of_nonneg_left (csInf_le b.2 hx) ha.le
  · intro v hv
    rw [mul_comm,← div_le_iff₀ ha]
    exact le_csInf h fun x hx => (div_le_iff₀ ha).mpr (by rw [mul_comm]; exact hv ⟨x,hx,rfl⟩)
  · rintro _ ⟨x,hx,rfl⟩; exact mul_le_mul_of_nonneg_left (le_csSup b.1 hx) ha.le
  · intro v hv
    rw [mul_comm,← le_div_iff₀ ha]
    exact csSup_le h fun _ hx => hint_2_4_4_a S a v ha hv hx

theorem exercise_2_4_4_b (S : Set ℝ) (h : S.Nonempty) (b : definition_2_3_1_c S)
    (a : ℝ) (ha : a < 0) :
    IsGLB ((fun x => a*x) '' S) (a*sSup S) ∧ IsLUB ((fun x => a*x) '' S) (a*sInf S) := by
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · rintro _ ⟨x,hx,rfl⟩; exact mul_le_mul_of_nonpos_left (le_csSup b.1 hx) ha.le
  · intro v hv
    rw [mul_comm,← le_div_iff_of_neg ha]
    exact csSup_le h fun x hx => (le_div_iff_of_neg ha).mpr (by rw [mul_comm]; exact hv ⟨x,hx,rfl⟩)
  · rintro _ ⟨x,hx,rfl⟩; exact mul_le_mul_of_nonpos_left (csInf_le b.2 hx) ha.le
  · intro v hv
    rw [mul_comm,← div_le_iff_of_neg ha]
    exact le_csInf h fun x hx => (div_le_iff_of_neg ha).mpr (by rw [mul_comm]; exact hv ⟨x,hx,rfl⟩)

theorem exercise_2_4_5 {X : Type*} [Nonempty X] (f : X → ℝ) (b : p051_l34 f) (a : ℝ) :
    IsLUB (range fun x => a+f x) (a+sSup (range f)) ∧
    IsGLB (range fun x => a+f x) (a+sInf (range f)) := by
  refine ⟨by simpa [image_range,Function.comp_def] using
    example_2_4_1_a _ (range_nonempty f) b.1 a,⟨?_,?_⟩⟩
  · rintro _ ⟨x,rfl⟩; exact add_le_add le_rfl (csInf_le b.2 (mem_range_self x))
  · intro v hv
    have k : v-a ≤ sInf (range f) := by
      apply le_csInf (range_nonempty f)
      rintro _ ⟨x,rfl⟩
      linarith [show v ≤ a+f x from hv (mem_range_self x)]
    linarith

theorem hint_2_4_5 {X : Type*} [Nonempty X] (f : X → ℝ) (b : p051_l34 f)
    (a w : ℝ) (h : w < a+sSup (range f)) : ∃ x, w-a < f x ∧ w < a+f x := by
  obtain ⟨_,⟨x,rfl⟩,hx⟩ := (lt_isLUB_iff (exercise_2_4_5 f b a).1).mp h
  exact ⟨x,by linarith,hx⟩

theorem exercise_2_4_6 (A B : Set ℝ) (ha : A.Nonempty) (hb : B.Nonempty)
    (ba : definition_2_3_1_c A) (bb : definition_2_3_1_c B) :
    IsLUB (image2 (· + ·) A B) (sSup A+sSup B) ∧
    IsGLB (image2 (· + ·) A B) (sInf A+sInf B) := by
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · rintro _ ⟨a,h,b,k,rfl⟩; exact add_le_add (le_csSup ba.1 h) (le_csSup bb.1 k)
  · intro v hv
    have l : sSup A ≤ v-sSup B := csSup_le ha fun a h => by
      have u : sSup B ≤ v-a := csSup_le hb fun b k => by
        linarith [show a+b ≤ v from hv ⟨a,h,b,k,rfl⟩]
      linarith
    linarith
  · rintro _ ⟨a,h,b,k,rfl⟩; exact add_le_add (csInf_le ba.2 h) (csInf_le bb.2 k)
  · intro v hv
    have l : v-sInf B ≤ sInf A := le_csInf ha fun a h => by
      have u : v-a ≤ sInf B := le_csInf hb fun b k => by
        linarith [show v ≤ a+b from hv ⟨a,h,b,k,rfl⟩]
      linarith
    linarith

abbrev TranslateSupremum := @example_2_4_1_a
abbrev SeparatedSets := @example_2_4_1_b
abbrev BoundedFunction := @p051_l34
abbrev RangeBounds := @p051_l35
abbrev AbsoluteRangeBound := @p051_l39
abbrev PointwiseSupremum := @example_2_4_2_a
abbrev SquareVersusIdentity := @example_2_4_2_b
abbrev ConstantComparisons := @p051_l52
abbrev CrossedFunctionBounds := @example_2_4_2_c
abbrev RescaleUpperBound := @hint_2_4_4_a
abbrev PositiveScaling := @exercise_2_4_4_a
abbrev NegativeScaling := @exercise_2_4_4_b
abbrev TranslateRange := @exercise_2_4_5
abbrev TranslateWitness := @hint_2_4_5
abbrev IndependentSums := @exercise_2_4_6

end

end Bartle.RealAnalysis.Chapter02
