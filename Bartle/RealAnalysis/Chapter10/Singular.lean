import Bartle.RealAnalysis.Chapter10.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

namespace Bartle.RealAnalysis.Chapter10
noncomputable section
open Chapter05 Chapter06 Chapter07 Set Filter Topology Real
open scoped Classical
variable {a b c x α : ℝ} {f F : ℝ → ℝ}

theorem interiorFTC (l : a < b) (C : ContinuousOn F (Icc a b))
    (D : ∀ x ∈ Ioo a b, HasDerivAt F (f x) x) : HasG f a b (F b-F a) := by
  apply theorem_10_1_9 l (show ({a,b} : Set ℝ).Countable by simp) C
  intro x i n; simp at n
  exact (D x ⟨lt_of_le_of_ne i.1 (Ne.symm n.1),lt_of_le_of_ne i.2 n.2⟩).hasDerivWithinAt

theorem example_10_1_10_a (h : 0 < b) : HasG (fun x => 1/√x) 0 b (2*√b) := by
  simpa using interiorFTC (F := fun t => 2*√t) (f := fun t => 1/√t) h (by fun_prop) (by
    intro t i; convert! (hasDerivAt_sqrt i.1.ne').const_mul 2 using 1 <;> ring_nf <;> simp)

theorem example_10_1_10_b (h : 0 < b) (p : 0 < α) :
    HasG (fun x => if x = 0 then 0 else x^(α-1)) 0 b (b^α/α) := by
  have A : ContinuousOn (fun x : ℝ => x^α/α) (Icc 0 b) :=
    (continuous_id'.rpow_const (fun _ => Or.inr p.le)).continuousOn.div_const _
  simpa [zero_rpow p.ne'] using interiorFTC (f := fun x => if x = 0 then 0 else x^(α-1)) h A
    (by intro t i; rw [if_neg i.1.ne']; convert! (hasDerivAt_rpow_const (p := α) (.inl i.1.ne')).div_const α using 1; field_simp)

theorem hint_10_1_13 : Continuous (fun x => x*log x-x) ∧ ∀ x : ℝ, x ≠ 0 →
    HasDerivAt (fun y => y*log y-y) (log x) x := by
  refine ⟨continuous_mul_log.sub continuous_id',fun x h => ?_⟩
  convert! ((hasDerivAt_id' x).mul (hasDerivAt_log h)).sub (hasDerivAt_id' x) using 1; field_simp; ring

theorem exercise_10_1_13 (l : a < b) : HasG (fun x => log |x|) a b (b*log |b|-b-(a*log |a|-a)) := by
  simp only [log_abs]; exact theorem_10_1_9 l (countable_singleton 0) hint_10_1_13.1.continuousOn
    (fun x _ n => (hint_10_1_13.2 x n).hasDerivWithinAt)

theorem example_10_1_10_c (h : 0 < b) : HasG log 0 b (b*log b-b) := by simpa using exercise_10_1_13 h

theorem example_10_1_10_d : HasG (fun x => 1/√(1-x^2)) (-1) 1 π := by
  convert! interiorFTC (F := arcsin) (f := fun x => 1/√(1-x^2)) (by norm_num : (-1:ℝ) < 1)
    continuous_arcsin.continuousOn (fun _ i => hasDerivAt_arcsin i.1.ne' i.2.ne) using 1
  rw [arcsin_one,arcsin_neg,arcsin_one]; ring

theorem sqrtChange {g H : ℝ → ℝ} (h : 0 < b) (C : ContinuousOn H (Icc 0 (√b)))
    (D : ∀ x ∈ Ioo 0 (√b), HasDerivAt H (g x) x) :
    HasG (fun t => g (√t)*(1/(2*√t))) 0 b (H (√b)-H 0) := by
  have m : MapsTo sqrt (Icc 0 b) (Icc 0 (√b)) := fun t i => ⟨sqrt_nonneg _,sqrt_le_sqrt i.2⟩
  have T : ((Icc 0 b ∩ sqrt ⁻¹' {0,√b}) ∪ {0}).Countable := by
    apply (show ({0,b} : Set ℝ).Countable by simp).mono
    rintro x (⟨i,j⟩|rfl)
    · simp only [mem_preimage,mem_insert_iff,mem_singleton_iff] at j ⊢
      rcases j with j|j
      · left; nlinarith [sq_sqrt i.1]
      · right; nlinarith [sq_sqrt i.1,sq_sqrt h.le, congrArg (fun y : ℝ => y^2) j]
    simp
  simpa using (theorem_10_1_12 h C continuous_sqrt.continuousOn m (f := g)
    (v := fun t => 1/(2*√t)) (fun x i n => (D x (by simp at n; exact
      ⟨lt_of_le_of_ne i.1 (Ne.symm n.1),lt_of_le_of_ne i.2 n.2⟩)).hasDerivWithinAt)
    (fun x _ n => (hasDerivAt_sqrt n).hasDerivWithinAt) T).2.1

theorem example_10_1_13_a : HasG (fun t => cos (√t)/√t) 0 4 (2*sin 2) := by
  have T := sqrtChange (b := 4) (g := fun x => 2*cos x) (H := fun x => 2*sin x) (by norm_num)
    (by fun_prop) (fun x _ => (hasDerivAt_sin x).const_mul _)
  rw [show √(4:ℝ) = 2 by rw [Real.sqrt_eq_iff_mul_self_eq] <;> norm_num,sin_zero,mul_zero,sub_zero] at T
  exact T.congr fun t _ => by ring_nf <;> simp

theorem example_10_1_13_b : HasG (fun t => 1/√(t-t^2)) 0 1 π := by
  have T := sqrtChange zero_lt_one (g := fun x => 2*(1/√(1-x^2))) (H := fun x => 2*arcsin x)
    (by fun_prop) (fun x i => (hasDerivAt_arcsin (by linarith [i.1] : x ≠ -1)
      (by simpa using i.2.ne)).const_mul _)
  rw [sqrt_one,arcsin_one,arcsin_zero,show 2*(π/2)-2*0 = π by ring] at T
  apply T.congr; intro t i; dsimp only; rw [sq_sqrt i.1,show t-t^2 = t*(1-t) by ring,sqrt_mul i.1]
  simp only [div_eq_mul_inv,mul_inv_rev]; ring

theorem exercise_10_1_7_a : HasG (fun x => (x+1)/√x) 0 1 (8/3) := by
  convert! interiorFTC (F := fun x => 2/3*x*√x+2*√x) (f := fun x => (x+1)/√x)
    zero_lt_one (by fun_prop) (by
      intro x i; have p := sqrt_pos.mpr i.1; have A := hasDerivAt_sqrt i.1.ne'
      convert! (((hasDerivAt_id' x).const_mul (2/3)).mul A).add (A.const_mul 2) using 1
      field_simp [i.1.ne', p.ne']; nlinarith [sq_sqrt i.1.le]) using 1
  norm_num

theorem exercise_10_1_7_b : HasG (fun x => x/√(1-x)) 0 1 (4/3) := by
  convert! interiorFTC (F := fun x => 2/3*(1-x)*√(1-x)-2*√(1-x)) (f := fun x => x/√(1-x))
    zero_lt_one (by fun_prop) (by
      intro x i; have p := sub_pos.mpr i.2; have q := sqrt_pos.mpr p
      have A := (hasDerivAt_id' x).const_sub 1; have B := A.sqrt p.ne'
      convert! ((A.const_mul (2/3)).mul B).sub (B.const_mul 2) using 1
      field_simp; nlinarith [sq_sqrt p.le]) using 1
  norm_num

theorem rootLog : ContinuousOn (fun x => √x*log x) (Icc 0 1) := by
  apply ((continuous_mul_log.comp continuous_sqrt).const_mul 2).continuousOn.congr
  intro x i; simp [log_sqrt i.1]; ring

theorem exercise_10_1_7_c : HasG (fun x => √x*log x) 0 1 (-4/9) := by
  let F (x : ℝ) := (2/3)*x*(√x*log x-(2/3)*√x)
  have C : ContinuousOn F (Icc 0 1) := (continuousOn_id.const_mul _).mul
    (rootLog.sub (continuous_sqrt.continuousOn.const_mul _))
  convert! interiorFTC (f := fun x => √x*log x) zero_lt_one C (by
    intro x i; have p := sqrt_pos.mpr i.1; have A := hasDerivAt_sqrt i.1.ne'
    convert! ((hasDerivAt_id' x).const_mul (2/3)).mul ((A.mul (hasDerivAt_log i.1.ne')).sub
      (A.const_mul (2/3))) using 1
    simp only [Pi.sub_apply,Pi.mul_apply,Function.comp_apply]
    field_simp [i.1.ne', p.ne']; rw [sq_sqrt i.1.le]; ring) using 1
  norm_num [F]

theorem exercise_10_1_7_d : HasG (fun x => log x/√x) 0 1 (-4) := by
  have C := (rootLog.sub (continuous_sqrt.continuousOn.const_mul 2)).const_mul 2
  convert! interiorFTC (f := fun x => log x/√x) zero_lt_one C (by
    intro x i; have p := sqrt_pos.mpr i.1; have A := hasDerivAt_sqrt i.1.ne'
    convert! ((A.mul (hasDerivAt_log i.1.ne')).sub (A.const_mul 2)).const_mul 2 using 1
    field_simp [i.1.ne', p.ne']; nlinarith [sq_sqrt i.1.le]) using 1
  norm_num

theorem exercise_10_1_7_e : HasG (fun x => √((1+x)/(1-x))) 0 1 (1+π/2) := by
  convert! interiorFTC (F := fun x => -(√(1-x^2))+arcsin x) (f := fun x => √((1+x)/(1-x)))
    zero_lt_one (by fun_prop) (by
      intro x i; have p : 0 < 1-x^2 := by nlinarith [i.1,i.2]
      have q := sqrt_pos.mpr p; have w : 0 < 1+x := by linarith [i.1]
      convert! ((((hasDerivAt_pow 2 x).const_sub 1).sqrt p.ne').neg).add
        (hasDerivAt_arcsin (by linarith : x ≠ -1) i.2.ne) using 1
      rw [show (1+x)/(1-x) = (1+x)^2/(1-x^2) by field_simp [(sub_pos.mpr i.2).ne',p.ne']; ring,sqrt_div (sq_nonneg _),sqrt_sq w.le]
      push_cast; field_simp; ring) using 1
  norm_num; ring

theorem exercise_10_1_7_f : HasG (fun x => 1/(√x*√(2-x))) 0 1 (π/2) := by
  convert! interiorFTC (F := fun x => arcsin (x-1)) (f := fun x => 1/(√x*√(2-x)))
    zero_lt_one (by fun_prop) (by
      intro x i; convert! (hasDerivAt_arcsin (by linarith [i.1] : x-1 ≠ -1)
        (by linarith [i.2])).comp x ((hasDerivAt_id' x).sub_const 1) using 1
      rw [← sqrt_mul i.1.le,show x*(2-x) = 1-(x-1)^2 by ring,mul_one]) using 1
  norm_num

theorem exercise_10_1_17_a : HasG (fun t => (2*t+1)*sign (t^2+t-2)) (-3) 3 6 := by
  let φ (t : ℝ) := t^2+t-2
  have T : ((Icc (-3) 3 ∩ φ ⁻¹' {0}) ∪ ∅).Countable := by
    apply (show ({-2,1} : Set ℝ).Countable by simp).mono
    simp only [union_empty,preimage,mem_singleton_iff]; rintro x ⟨_,e⟩
    have eq : (x+2)*(x-1) = 0 := by change x^2+x-2 = 0 at e; nlinarith
    simp only [mem_insert_iff,mem_singleton_iff]; rcases mul_eq_zero.mp eq with h|h <;> [left;right] <;> linarith
  have A := (theorem_10_1_12 (by norm_num : (-3:ℝ) < 3) continuous_abs.continuousOn
    (φ := φ) (f := sign) (v := fun t => 2*t+1) (by unfold φ; fun_prop)
    (show MapsTo φ (Icc (-3) 3) (Icc (-20) 20) from fun t i => by
      unfold φ; constructor <;> nlinarith [i.1,i.2])
    (fun x _ n => by
      have ne : x ≠ 0 := n
      rcases ne.lt_or_gt with k|k
      · simpa [Real.sign_of_neg k] using (hasDerivAt_abs_neg k).hasDerivWithinAt (s := Icc (-20) 20)
      · simpa [Real.sign_of_pos k] using (hasDerivAt_abs_pos k).hasDerivWithinAt (s := Icc (-20) 20))
    (fun t _ _ => by convert! (((hasDerivAt_pow 2 t).add (hasDerivAt_id' t)).sub_const 2).hasDerivWithinAt using 1; simp) T).2.1
  norm_num [φ] at A; exact A.congr fun _ _ => mul_comm _ _

theorem exercise_10_1_17_b : HasG (fun t => √t/(1+√t)) 0 4 (2*log 3) := by
  let F x := x^2-2*x+2*log (1+x)
  have T := sqrtChange (b := 4) (H := F) (g := fun x => 2*x^2/(1+x)) (by norm_num)
    (by unfold F; fun_prop (disch := intro x i; linarith [i.1])) (by
      intro x i; have z : 0 < 1+x := by linarith [i.1]
      convert! ((hasDerivAt_pow 2 x).sub ((hasDerivAt_id' x).const_mul 2)).add
        ((((hasDerivAt_id' x).const_add 1).log z.ne').const_mul 2) using 1
      push_cast; field_simp; ring)
  norm_num [F, show √(4:ℝ) = 2 by rw [Real.sqrt_eq_iff_mul_self_eq] <;> norm_num] at T
  apply T.congr; intro t i; rcases i.1.eq_or_lt with h|h
  · simp [← h]
  have p := sqrt_pos.mpr h; field_simp <;> ring

theorem exercise_10_1_17_c : HasG (fun t => 1/(t*√(t-1))) 1 5 (2*arctan 2) := by
  let φ (t : ℝ) := √(t-1)
  have T := (theorem_10_1_12 (by norm_num : (1:ℝ) < 5) (F := fun x => 2*arctan x)
    (f := fun x => 2*(1/(1+x^2))) (φ := φ) (v := fun t => 1/(2*√(t-1))) (U := {1}) (E := ∅)
    (by fun_prop) (by unfold φ; fun_prop) (show MapsTo φ (Icc 1 5) (Icc 0 2) from fun t i =>
      ⟨sqrt_nonneg _,sqrt_le_iff.mpr ⟨by norm_num,by linarith [i.2]⟩⟩)
    (fun x _ _ => by simpa [one_div] using ((hasDerivAt_arctan x).const_mul 2).hasDerivWithinAt (s := Icc 0 2))
    (fun t _ n => by simpa using (((hasDerivAt_id' t).sub_const 1).sqrt
      (sub_ne_zero.mpr n)).hasDerivWithinAt (s := Icc 1 5)) (by simp)).2.1
  norm_num [φ, show √(4:ℝ) = 2 by rw [Real.sqrt_eq_iff_mul_self_eq] <;> norm_num] at T; apply T.congr; intro t i; dsimp only; rw [sq_sqrt (sub_nonneg.mpr i.1),add_sub_cancel]
  simp only [div_eq_mul_inv,mul_inv_rev]; ring

theorem exercise_10_1_17_d : HasG (fun t => √(1-t^2)) 0 1 (π/4) := by
  let F x := x/2+sin (2*x)/4
  have T := (theorem_10_1_12 zero_lt_one (F := F) (f := fun x => (cos x)^2) (φ := arcsin)
    (v := fun t => 1/√(1-t^2)) (U := {1}) (E := ∅) (by unfold F; fun_prop) continuous_arcsin.continuousOn
    (show MapsTo arcsin (Icc 0 1) (Icc (-(π/2)) (π/2)) from fun _ _ => ⟨neg_pi_div_two_le_arcsin _,arcsin_le_pi_div_two _⟩)
    (fun x _ _ => by convert! (((hasDerivAt_id' x).div_const 2).add
      (((hasDerivAt_id' x).const_mul 2).sin.div_const 4)).hasDerivWithinAt using 1; rw [cos_two_mul]; ring)
    (fun t i n => (hasDerivAt_arcsin (by linarith [i.1]) n).hasDerivWithinAt) (by simp)).2.1
  rw [show F (arcsin 1)-F (arcsin 0) = π/4 by simp [F]; ring_nf; simp] at T
  apply T.congr; intro t _; dsimp only; rw [cos_arcsin]
  by_cases h : √(1-t^2) = 0
  · simp [h]
  field_simp

theorem hint_10_1_17_b_counterexample : GI (fun t => √t/(1+√t)) 0 4 ≠ 2*(2+log 3) := by
  rw [exercise_10_1_17_b.val (by norm_num)]; linarith

abbrev ReciprocalRootPrimitive := @example_10_1_10_a
abbrev PositiveExponentPrimitive := @example_10_1_10_b
abbrev EndpointLogIntegral := @example_10_1_10_c
abbrev TwoSidedArcsineIntegral := @example_10_1_10_d
abbrev CosineRootChange := @example_10_1_13_a
abbrev BetaHalfChange := @example_10_1_13_b
abbrev PlusOneRoot := @exercise_10_1_7_a
abbrev LinearOverReflectedRoot := @exercise_10_1_7_b
abbrev RootLogMoment := @exercise_10_1_7_c
abbrev InverseRootLogMoment := @exercise_10_1_7_d
abbrev RootOfOdds := @exercise_10_1_7_e
abbrev ShiftedSemicircleReciprocal := @exercise_10_1_7_f
abbrev AbsoluteArgumentLog := @exercise_10_1_13
abbrev SignQuadraticChange := @exercise_10_1_17_a
abbrev RootFractionChange := @exercise_10_1_17_b
abbrev RootArctangentChange := @exercise_10_1_17_c
abbrev ArcsineQuarterDisk := @exercise_10_1_17_d
abbrev ContinuousLogPrimitive := @hint_10_1_13

abbrev RootFractionHintObstruction := @hint_10_1_17_b_counterexample

end
end Bartle.RealAnalysis.Chapter10
