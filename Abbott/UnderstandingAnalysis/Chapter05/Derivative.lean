import Abbott.UnderstandingAnalysis.Chapter04.Images
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Darboux
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

namespace Abbott.UnderstandingAnalysis.Chapter05
open Set Filter Metric
open scoped Topology

variable {f g D G : ℝ → ℝ} {a b c d e L : ℝ} {A B : Set ℝ}

theorem theorem_P156L012 : HasDerivAt f d c ↔ Tendsto (fun x => (f x-f c)/(x-c)) (𝓝[≠] c) (𝓝 d) := by
  simp only [hasDerivAt_iff_tendsto_slope,funext (slope_def_field f c)]
abbrev SecantLimit := @theorem_P156L012

theorem definition_5_2_1 : HasDerivWithinAt f d A c ↔ Tendsto (fun x => (f x-f c)/(x-c)) (𝓝[A \ {c}] c) (𝓝 d) := by
  simp only [hasDerivWithinAt_iff_tendsto_slope,funext (slope_def_field f c)]
abbrev IntervalDerivative := @definition_5_2_1

theorem example_5_2_2_i (n : ℕ) (c : ℝ) : HasDerivAt (fun x : ℝ => x^n) (n*c^(n-1)) c := hasDerivAt_pow n c
abbrev PowerRule := @example_5_2_2_i

theorem example_5_2_2_ii : Continuous (abs : ℝ → ℝ) ∧ ¬ DifferentiableAt ℝ (abs : ℝ → ℝ) 0 :=
  ⟨continuous_id.abs,not_differentiableAt_abs_zero⟩
abbrev AbsoluteCorner := @example_5_2_2_ii

theorem theorem_5_2_3 (h : DifferentiableWithinAt ℝ f A c) : ContinuousWithinAt f A c := h.continuousWithinAt
abbrev DerivativeImpliesContinuity := @theorem_5_2_3

theorem theorem_5_2_4_i (h : HasDerivWithinAt f d A c) (k : HasDerivWithinAt g e A c) :
    HasDerivWithinAt (f+g) (d+e) A c := h.add k
abbrev SumRule := @theorem_5_2_4_i

theorem theorem_5_2_4_ii (r : ℝ) (h : HasDerivWithinAt f d A c) :
    HasDerivWithinAt (fun x => r*f x) (r*d) A c := h.const_mul r
abbrev ScalarRule := @theorem_5_2_4_ii

theorem theorem_5_2_4_iii (h : HasDerivWithinAt f d A c) (k : HasDerivWithinAt g e A c) :
    HasDerivWithinAt (f*g) (d*g c+f c*e) A c := h.mul k
abbrev ProductRule := @theorem_5_2_4_iii

theorem theorem_5_2_4_iv (h : HasDerivWithinAt f d A c) (k : HasDerivWithinAt g e A c) (n : g c ≠ 0) :
    HasDerivWithinAt (f/g) ((d*g c-f c*e)/g c^2) A c := h.div k n
abbrev DivisionRule := @theorem_5_2_4_iv

theorem theorem_5_2_5 (h : HasDerivWithinAt f d A c) (k : HasDerivWithinAt g e B (f c)) (m : MapsTo f A B) :
    HasDerivWithinAt (g ∘ f) (e*d) A c := k.comp c h m
abbrev ChainRule := @theorem_5_2_5

theorem theorem_5_2_6 (h : IsExtrOn f (Ioo a b) c) (hc : c ∈ Ioo a b) (hd : HasDerivAt f d c) : d = 0 :=
  (h.isLocalExtr (isOpen_Ioo.mem_nhds hc)).hasDerivAt_eq_zero hd
abbrev InteriorExtremum := @theorem_5_2_6

theorem theorem_5_2_7 (h : a ≤ b) (hf : ∀ x ∈ Icc a b, HasDerivWithinAt f (D x) (Icc a b) x)
    (ht : L ∈ Ioo (D a) (D b) ∪ Ioo (D b) (D a)) : L ∈ D '' Ioo a b :=
  ht.elim (fun k => exists_hasDerivWithinAt_eq_of_gt_of_lt h hf k.1 k.2)
    (fun k => exists_hasDerivWithinAt_eq_of_lt_of_gt h hf k.2 k.1)
abbrev Darboux := @theorem_5_2_7

theorem exercise_5_2_1_i (h : HasDerivWithinAt f d A c) (k : HasDerivWithinAt g e A c) :
    HasDerivWithinAt (f+g) (d+e) A c := by
  rw [definition_5_2_1] at *
  exact (h.add k).congr fun x => by simp only [Pi.add_apply]; ring
abbrev DifferentiateSum := @exercise_5_2_1_i

theorem exercise_5_2_1_ii (r : ℝ) (h : HasDerivWithinAt f d A c) :
    HasDerivWithinAt (fun x => r*f x) (r*d) A c := by
  rw [definition_5_2_1] at *
  exact ((tendsto_const_nhds (x := r)).mul h).congr fun x => by ring
abbrev DifferentiateMultiple := @exercise_5_2_1_ii

theorem exercise_5_2_2_a : ¬ DifferentiableAt ℝ (abs : ℝ → ℝ) 0 ∧ DifferentiableAt ℝ (fun x : ℝ => |x| * |x|) 0 := by
  simp only [← sq,sq_abs]
  exact ⟨example_5_2_2_ii.2,(hasDerivAt_pow 2 (0:ℝ)).differentiableAt⟩
abbrev ProductOfCorners := @exercise_5_2_2_a

theorem exercise_5_2_2_b : ¬ DifferentiableAt ℝ (abs : ℝ → ℝ) 0 ∧ DifferentiableAt ℝ (fun _ : ℝ => (0:ℝ)) 0 ∧
    DifferentiableAt ℝ (fun x : ℝ => |x| * 0) 0 :=
  ⟨example_5_2_2_ii.2,differentiableAt_const _,by simp⟩
abbrev ZeroFactor := @exercise_5_2_2_b

theorem exercise_5_2_2_c (h : DifferentiableAt ℝ (f+g) 0) (k : DifferentiableAt ℝ g 0) :
    DifferentiableAt ℝ f 0 := by simpa using h.sub k
abbrev SumCancellation := @exercise_5_2_2_c

theorem exercise_5_2_3_a (h : c ≠ 0) : HasDerivAt (fun x : ℝ => 1/x) (-1/c^2) c := by
  simpa [div_eq_mul_inv] using hasDerivAt_inv h
abbrev ReciprocalRule := @exercise_5_2_3_a

theorem exercise_5_2_3_b (h : HasDerivWithinAt f d A c) (k : HasDerivWithinAt g e A c) (n : g c ≠ 0) :
    HasDerivWithinAt (f/g) ((d*g c-f c*e)/g c^2) A c := by
  convert! h.mul ((exercise_5_2_3_a n).comp_hasDerivWithinAt c k) using 1
  · ext x; simp [div_eq_mul_inv]
  · dsimp; field_simp; ring
abbrev DivisionByComposition := @exercise_5_2_3_b

theorem exercise_5_2_3_c (x : ℝ) (hx : g x ≠ 0) (hc : g c ≠ 0) :
    slope (f/g) c x = (slope f c x*g c-f c*slope g c x)/(g x*g c) := by
  simp only [slope_def_field,Pi.div_apply]
  by_cases e : x=c
  · simp [e]
  field_simp; ring
abbrev DivisionDifference := @exercise_5_2_3_c

theorem exercise_5_2_4_a : HasDerivWithinAt f d A c ↔ ∃ l : ℝ → ℝ, ContinuousWithinAt l A c ∧ l c = d ∧
    ∀ x ∈ A, f x-f c = l x*(x-c) := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  constructor
  · intro h
    let l := fun x => if x=c then d else slope f c x
    have hl : l c = d := if_pos rfl
    refine ⟨l,?_,hl,fun x _ => ?_⟩
    · rw [← continuousWithinAt_sdiff_self,ContinuousWithinAt,hl]
      refine h.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx using (if_neg (show x ≠ c from hx.2)).symm
    · by_cases e : x=c
      · simp [e]
      simp [l,e,slope_def_field,div_mul_cancel₀ _ (sub_ne_zero.mpr e)]
  · rintro ⟨l,h,rfl,hl⟩
    rw [← continuousWithinAt_sdiff_self] at h
    refine h.tendsto.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [slope_def_field,hl x hx.1,mul_div_cancel_right₀ _ (sub_ne_zero.mpr hx.2)]
abbrev ContinuousFactor := @exercise_5_2_4_a

theorem exercise_5_2_4_b (h : HasDerivWithinAt f d A c) (k : HasDerivWithinAt g e B (f c)) (m : MapsTo f A B) :
    HasDerivWithinAt (g ∘ f) (e*d) A c := by
  obtain ⟨u,hu,rfl,eu⟩ := exercise_5_2_4_a.mp h
  obtain ⟨v,hv,rfl,ev⟩ := exercise_5_2_4_a.mp k
  refine exercise_5_2_4_a.mpr ⟨_,(hv.comp h.continuousWithinAt m).mul hu,rfl,fun x hx => ?_⟩
  simp only [Function.comp_apply,Pi.mul_apply,ev _ (m hx),eu x hx,mul_assoc]
abbrev ChainByFactors := @exercise_5_2_4_b

theorem exercise_5_2_6_a : HasDerivAt f d c ↔ Tendsto (fun h => (f (c+h)-f c)/h) (𝓝[≠] 0) (𝓝 d) := by
  simp only [hasDerivAt_iff_tendsto_slope_zero,smul_eq_mul,div_eq_inv_mul]
abbrev ShiftedQuotient := @exercise_5_2_6_a

theorem exercise_5_2_6_b (h : HasDerivAt f d c) :
    Tendsto (fun t => (f (c+t)-f (c-t))/(2*t)) (𝓝[≠] 0) (𝓝 d) := by
  have u := exercise_5_2_6_a.mp h
  have v := u.comp (show Tendsto (fun t : ℝ => -t) (𝓝[≠] 0) (𝓝[≠] 0) by
    simpa [Pi.neg_def] using (HasDerivAt.tendsto_nhdsNE ((hasDerivAt_id (0:ℝ)).neg) (by norm_num)))
  have w := (u.add v).div_const 2
  rw [show (d+d)/2=d by ring] at w
  exact w.congr fun t => by simp only [Function.comp_apply,sub_eq_add_neg]; ring
abbrev SymmetricQuotient := @exercise_5_2_6_b

end Abbott.UnderstandingAnalysis.Chapter05
