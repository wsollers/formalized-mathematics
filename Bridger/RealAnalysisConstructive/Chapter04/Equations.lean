import Bridger.RealAnalysisConstructive.Chapter04.Exercises

namespace Bridger.RealAnalysisConstructive.Chapter04
noncomputable section
open Set Filter
open scoped Topology

variable {f : ℝ → ℝ} {a b x : ℝ} {S : Set ℝ}

def LocalUC (f : ℝ → ℝ) := ∀ a b, UC f (Icc a b)
def PositiveUC (f : ℝ → ℝ) := ∀ a b, 0 < a → UC f (Icc a b)

lemma continuousLocal (h : LocalUC f) : Continuous f := by
  apply continuous_iff_continuousAt.mpr
  intro x
  exact (p156_l04.mp (h (x-1) (x+1))).continuousOn.continuousAt
    (Icc_mem_nhds (by linarith) (by linarith))

lemma compactUC (h : Continuous f) : LocalUC f := fun _ _ =>
  p156_l04.mpr (isCompact_Icc.uniformContinuousOn_of_continuous h.continuousOn)

theorem exercise_4_1_12_a (h : LocalUC f) (w : ∀ x y, f (x+y) = f x+f y) :
    ∀ x, f x = f 1*x := by
  let F : ℝ →+ ℝ := {
    toFun := f
    map_add' := w
    map_zero' := by have := w 0 0; rw [zero_add] at this; linarith }
  intro x
  have t : f (x • (1:ℝ)) = x • f 1 := map_real_smul F (continuousLocal h) x 1
  simpa [smul_eq_mul,mul_comm] using t

theorem exercise_4_1_12_a_hint {c : ℝ} (w : ∀ x, f x = c*x) : c = f 1 := by
  simpa using (w 1).symm

theorem exercise_4_1_12_b : (LocalUC f ∧ 0 < f 1 ∧ ∀ x y, f (x+y) = f x*f y) ↔
    ∃ A : ℝ, 0 < A ∧ ∀ x : ℝ, f x = A^x := by
  constructor
  · rintro ⟨h,p,w⟩
    have k (x) : 0 < f x := by
      have u := w x (1-x)
      rw [show x+(1-x) = 1 by ring] at u
      have v := w (x/2) (x/2)
      rw [add_halves] at v
      have t : f x ≠ 0 := fun z => by rw [z,zero_mul] at u; exact p.ne' u
      exact lt_of_le_of_ne (by nlinarith [sq_nonneg (f (x/2))]) t.symm
    have l : Continuous (fun x => Real.log (f x)) :=
      (continuousLocal h).log (fun x => (k x).ne')
    have r := exercise_4_1_12_a (compactUC l) (fun x y => by
      rw [w,Real.log_mul (k _).ne' (k _).ne'])
    refine ⟨_,p,fun x => ?_⟩
    rw [Real.rpow_def_of_pos p,← r x,Real.exp_log (k _)]
  · rintro ⟨A,p,w⟩
    rw [show f = fun x : ℝ => A^x from funext w]
    exact ⟨proposition_4_1_8_1 p,Real.rpow_pos_of_pos p _,fun _ _ => Real.rpow_add p _ _⟩

theorem exercise_4_1_12_c_hint (h : PositiveUC f) : LocalUC (fun x => f (Real.exp x)) := by
  intro a b
  apply proposition_4_1_12_corrected (h _ (Real.exp b) (Real.exp_pos a))
    (compactUC Real.continuous_exp a b)
  exact fun _ i => ⟨Real.exp_le_exp.mpr i.1,Real.exp_le_exp.mpr i.2⟩

theorem exercise_4_1_12_c (h : PositiveUC f) (s : ∃ t > 0, f t ≠ 0)
    (w : ∀ x > 0, ∀ y > 0, f (x*y) = f x+f y) :
    ∃ A : ℝ, 0 < A ∧ A ≠ 1 ∧ ∀ x > 0, f x = Real.logb A x := by
  have k := exercise_4_1_12_a (exercise_4_1_12_c_hint h)
    (fun x y => by rw [Real.exp_add,w _ (Real.exp_pos _) _ (Real.exp_pos _)])
  have v (x : ℝ) (p : 0 < x) : f x = f (Real.exp 1)*Real.log x := by
    simpa [Real.exp_log p] using k (Real.log x)
  obtain ⟨t,p,q⟩ := s
  have z : f (Real.exp 1) ≠ 0 := fun u => q (by rw [v t p,u,zero_mul])
  refine ⟨Real.exp (f (Real.exp 1))⁻¹,Real.exp_pos _,?_,fun x i => ?_⟩
  · intro h
    exact inv_ne_zero z (Real.exp_injective (h.trans Real.exp_zero.symm))
  · rw [v x i,Real.logb,Real.log_exp,div_inv_eq_mul,mul_comm]

theorem exercise_4_1_12_d (h : PositiveUC f) (s : ∃ t > 0, f t ≠ 0)
    (w : ∀ x > 0, ∀ y > 0, f (x*y) = f x*f y) :
    ∃ α : ℝ, ∀ x > 0, f x = x^α := by
  obtain ⟨t,p,q⟩ := s
  have u := w (Real.exp 1) (Real.exp_pos _) (t/Real.exp 1) (by positivity)
  rw [mul_div_cancel₀ _ (Real.exp_pos _).ne'] at u
  have z : f (Real.exp 1) ≠ 0 := fun r => q (by rw [u,r,zero_mul])
  have v := w (Real.exp (1/2)) (Real.exp_pos _) (Real.exp (1/2)) (Real.exp_pos _)
  rw [← Real.exp_add,add_halves] at v
  have r : 0 < f (Real.exp 1) :=
    lt_of_le_of_ne (by nlinarith [sq_nonneg (f (Real.exp (1/2)))]) z.symm
  obtain ⟨A,l,k⟩ := (exercise_4_1_12_b (f := fun x => f (Real.exp x))).mp
    ⟨exercise_4_1_12_c_hint h,r,fun x y => by
      rw [Real.exp_add,w _ (Real.exp_pos _) _ (Real.exp_pos _)]⟩
  refine ⟨Real.log A,fun x i => ?_⟩
  have m := k (Real.log x)
  rw [Real.exp_log i,Real.rpow_def_of_pos l,mul_comm] at m
  rwa [Real.rpow_def_of_pos i]

abbrev exercise_4_1_13 (f : ℝ → ℝ) (S : Set ℝ) (x : ℝ) := ContinuousWithinAt f S x

theorem exercise_4_1_13_a :
    ContinuousWithinAt f S x ↔ Tendsto f (𝓝[S \ {x}] x) (𝓝 (f x)) := by
  rw [Metric.continuousWithinAt_iff,Metric.tendsto_nhdsWithin_nhds]
  constructor
  · intro h e p
    obtain ⟨d,q,k⟩ := h e p
    exact ⟨d,q,fun _ i t => k i.1 t⟩
  · intro h e p
    obtain ⟨d,q,k⟩ := h e p
    refine ⟨d,q,fun y i t => ?_⟩
    by_cases m : y = x
    · simpa [m] using p
    · exact k ⟨i,m⟩ t

theorem exercise_4_1_13_b (h : UC f S) : ContinuousOn f S := (p156_l04.mp h).continuousOn
theorem exercise_4_1_13_c_inv :
    ContinuousOn (fun x : ℝ => 1/x) (Ioc 0 1) ∧ ¬ UC (fun x => 1/x) (Ioc 0 1) :=
  ⟨continuousOn_const.div continuousOn_id (fun _ i => i.1.ne'),(p160_l41 one_pos).2.2⟩
theorem exercise_4_1_13_c_sq : Continuous (fun x : ℝ => x^2) ∧
    LocalUC (fun x => x^2) ∧ ¬ UC (fun x => x^2) univ :=
  ⟨continuous_id.pow 2,squareUC,example_4_1_10⟩

abbrev AdditiveSolutions := @exercise_4_1_12_a
abbrev AdditiveCoefficient := @exercise_4_1_12_a_hint
abbrev ExponentialSolutions := @exercise_4_1_12_b
abbrev LogChangeOfVariable := @exercise_4_1_12_c_hint
abbrev LogarithmicSolutions := @exercise_4_1_12_c
abbrev PowerSolutions := @exercise_4_1_12_d
abbrev PointContinuity := @exercise_4_1_13
abbrev DeletedLimit := @exercise_4_1_13_a
abbrev UniformImpliesPointwise := @exercise_4_1_13_b
abbrev ReciprocalPointwise := @exercise_4_1_13_c_inv
abbrev SquarePointwise := @exercise_4_1_13_c_sq
end
end Bridger.RealAnalysisConstructive.Chapter04
