import Rudin.PrinciplesOfMathematicalAnalysis.Chapter06.Approximation
import Rudin.PrinciplesOfMathematicalAnalysis.Chapter06.ImproperParts

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter06
open Filter Topology Set
noncomputable section
variable {a b c x y z m M ε : ℝ} {f g α β : ℝ → ℝ}
  {P Q : List ℝ} {W V : ℝ → ℝ → ℝ}

open Real
variable {F A B : ℝ → ℝ}

theorem helper_integrate_sum (h : a ≤ b) (C : ContinuousOn f (Icc a b))
    (K : ContinuousOn g (Icc a b)) (L : ContinuousOn F (Icc a b))
    (D : ∀ t ∈ Ioo a b, HasDerivAt F (f t + g t) t) :
    RiemannIntegral f a b + RiemannIntegral g a b = F b - F a := by
  have J := theorem_6_12 (theorem_6_8 h (monotone_id.monotoneOn _) C)
    (theorem_6_8 h (monotone_id.monotoneOn _) K)
  exact J.2.symm.trans (theorem_6_21 J.1 L D)
noncomputable abbrev IntegrateSumByPrimitive := @helper_integrate_sum

theorem helper_strict_cos (h : a < b) (C : ContinuousOn F (Icc a b))
    (K : ContinuousOn B (Icc a b)) (p : ∀ t ∈ Icc a b, 0 < B t)
    (D : ∀ t ∈ Ioo a b, ∃ d : ℝ, d ≠ 0 ∧ HasDerivAt F d t) :
    |RiemannIntegral (fun t => cos (F t)*B t) a b| < RiemannIntegral B a b := by
  let u := fun t => cos (F t)*B t
  have U : ContinuousOn u (Icc a b) := (continuous_cos.comp_continuousOn C).mul K
  have I := theorem_6_8 h.le (monotone_id.monotoneOn _) U
  have J := helper_sub_integral (theorem_6_8 h.le (monotone_id.monotoneOn _) K)
    (theorem_6_13_abs I).1
  have N (t) (ht : t ∈ Icc a b) : 0 ≤ B t - |u t| := by
    unfold u
    rw [abs_mul,abs_of_pos (p t ht)]
    exact sub_nonneg.mpr (mul_le_of_le_one_left (p t ht).le (abs_cos_le_one _))
  apply lt_of_le_of_lt (theorem_6_13_abs I).2
  apply sub_pos.mp
  change 0 < RSIntegral B id a b - RSIntegral (fun t => |u t|) id a b
  rw [← J.2]
  refine (helper_integral_nonneg J.1 N).lt_of_ne ?_
  intro E
  have Z := exercise_6_2 h (K.sub U.abs) N E.symm
  have S (t) (ht : t ∈ Ioo a b) : sin (F t) = 0 := by
    have q := Ioo_subset_Icc_self ht
    have e := Z t q
    change B t - |cos (F t)*B t| = 0 at e
    rw [abs_mul,abs_of_pos (p t q)] at e
    have r : |cos (F t)| = 1 := mul_right_cancel₀ (p t q).ne'
      ((sub_eq_zero.mp e).symm.trans (one_mul _).symm)
    nlinarith [sin_sq_add_cos_sq (F t),sq_abs (cos (F t))]
  obtain ⟨t,ht⟩ := exists_between h
  obtain ⟨d,hd,T⟩ := D t ht
  have Y : HasDerivAt (fun x => sin (F x)) 0 t :=
    (hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq
      (eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) S)
  have e := T.sin.unique Y
  have r := (mul_eq_zero.mp e).resolve_right hd
  simpa [S t ht,r] using sin_sq_add_cos_sq (F t)
noncomputable abbrev StrictOscillatoryComparison := @helper_strict_cos

theorem helper_phase_estimate (h : a < b) (C : ContinuousOn F (Icc a b))
    (L : ContinuousOn A (Icc a b)) (K : ContinuousOn B (Icc a b))
    (p : ∀ t ∈ Icc a b, 0 < B t) (q : ∀ t ∈ Icc a b, 0 < A t)
    (D : ∀ t ∈ Ioo a b, HasDerivAt F (1/A t) t)
    (E : ∀ t ∈ Ioo a b, HasDerivAt A (-B t) t) :
    |RiemannIntegral (fun t => sin (F t)) a b| < 2*A a ∧
    RiemannIntegral (fun t => sin (F t)) a b +
      RiemannIntegral (fun t => cos (F t)*B t) a b =
      cos (F a)*A a - cos (F b)*A b := by
  have R := helper_strict_cos h C K p (fun t ht =>
    ⟨_,one_div_ne_zero (q t (Ioo_subset_Icc_self ht)).ne',D t ht⟩)
  have U := continuous_cos.comp_continuousOn C
  have T := helper_integrate_sum h.le (continuous_sin.comp_continuousOn C) (U.mul K)
    (U.mul L).neg (fun t ht => by
      have n := (q t (Ioo_subset_Icc_self ht)).ne'
      convert! (((D t ht).cos.mul (E t ht)).neg) using 1
      simp only [Pi.mul_apply,Function.comp_apply]; field_simp; ring)
  rw [theorem_6_21 (theorem_6_8 h.le (monotone_id.monotoneOn _) K) L.neg (fun t ht => by
    simpa using (E t ht).neg)] at R
  have N (t) (ht : t ∈ Icc a b) : |cos (F t)*A t| ≤ A t := by
    rw [abs_mul,abs_of_pos (q t ht)]
    exact mul_le_of_le_one_left (q t ht).le (abs_cos_le_one _)
  simp only [Pi.neg_apply,Pi.mul_apply,Function.comp_apply] at T R
  obtain ⟨i,j⟩ := abs_le.mp (N a (left_mem_Icc.mpr h.le))
  obtain ⟨k,l⟩ := abs_le.mp (N b (right_mem_Icc.mpr h.le))
  obtain ⟨r,s⟩ := abs_lt.mp R
  change RiemannIntegral (fun t => sin (F t)) a b + RiemannIntegral (fun t => cos (F t)*B t) a b = _ at T
  constructor
  · rw [abs_lt]; constructor <;> linarith
  linarith
noncomputable abbrev SineIntegralWithDecreasingReciprocalFrequency := @helper_phase_estimate

theorem helper_phase_error (h : a ≤ b) (C : ContinuousOn F (Icc a b))
    (L : ContinuousOn A (Icc a b)) (K : ContinuousOn B (Icc a b))
    (U : ContinuousOn f (Icc a b)) (p : ∀ t ∈ Icc a b, 0 ≤ B t)
    (q : ∀ t ∈ Icc a b, 0 ≤ A t)
    (D : ∀ t ∈ Ioo a b, HasDerivAt (fun s => sin (F s)*A s)
      (cos (F t)*f t + -(sin (F t)*B t)) t)
    (E : ∀ t ∈ Ioo a b, HasDerivAt A (-B t) t) :
    |RiemannIntegral (fun t => cos (F t)*f t) a b| ≤ 2*A a := by
  have S := continuous_sin.comp_continuousOn C
  have T := helper_integrate_sum (F := fun t => sin (F t)*A t)
    (f := fun t => cos (F t)*f t) (g := fun t => -(sin (F t)*B t))
    h ((continuous_cos.comp_continuousOn C).mul U) (S.mul K).neg (S.mul L) D
  have N (t v : ℝ) (hv : 0 ≤ v) : |sin (F t)*v| ≤ v := by
    rw [abs_mul,abs_of_nonneg hv]
    exact mul_le_of_le_one_left hv (abs_sin_le_one _)
  have J := theorem_6_13_abs (theorem_6_8 (f := fun t => -(sin (F t)*B t))
    h (monotone_id.monotoneOn _) (S.mul K).neg)
  have I := theorem_6_8 h (monotone_id.monotoneOn _) K
  have R : |RiemannIntegral (fun t => -(sin (F t)*B t)) a b| ≤ -A b - -A a :=
    J.2.trans ((theorem_6_12_b J.1 I (fun t ht => by
      rw [abs_neg]; exact N t _ (p t ht))).trans_eq
        (theorem_6_21 I L.neg (fun t ht => by simpa using (E t ht).neg)))
  obtain ⟨i,j⟩ := abs_le.mp (N a _ (q a (left_mem_Icc.mpr h)))
  obtain ⟨k,l⟩ := abs_le.mp (N b _ (q b (right_mem_Icc.mpr h)))
  obtain ⟨r,s⟩ := abs_le.mp R
  rw [abs_le]; constructor <;> linarith
noncomputable abbrev SecondIntegrationOscillatoryError := @helper_phase_error

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter06
