import Bridger.RealAnalysisConstructive.Chapter04.Catalogue
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

namespace Bridger.RealAnalysisConstructive.Chapter04
noncomputable section
open Set Chapter01 Filter
open scoped Topology

inductive SignAt (x : ℝ) : Type
  | negative (h : x < 0)
  | zero (h : x = 0)
  | positive (h : 0 < x)

def example_4_2_28 {x : ℝ} : SignAt x → ℝ
  | .negative _ => 0
  | .zero _ => 1/2
  | .positive _ => 1
def step (x : ℝ) : ℝ := if x < 0 then 0 else if x = 0 then 1/2 else 1
theorem p175_l24 {x : ℝ} (i : SignAt x) : example_4_2_28 i = step x := by
  cases i with
  | negative h => simp [step,h,example_4_2_28]
  | zero h => simp [step,h,example_4_2_28]
  | positive h => simp [step,h.not_gt,h.ne',example_4_2_28]

theorem p175_l35 {a b d : ℝ} (o : a < b) (i : (0:ℝ) ∈ Icc a b) (q : 0 < d) :
    ∃ x ∈ Icc a b, |x-0| < d ∧ |step x-step 0| = 1/2 := by
  rcases alternatives o 0 with t|t
  · let x := max a (-d/2)
    have k : x < 0 := max_lt t (by linarith)
    refine ⟨x,⟨le_max_left _ _,k.le.trans i.2⟩,?_,?_⟩
    · rw [sub_zero,abs_of_neg k]; linarith [show -d/2 ≤ x from le_max_right _ _]
    · norm_num [step,k]
  · let x := min b (d/2)
    have k : 0 < x := lt_min t (half_pos q)
    refine ⟨x,⟨i.1.trans k.le,min_le_left _ _⟩,?_,?_⟩
    · rw [sub_zero,abs_of_pos k]; exact (min_le_right _ _).trans_lt (half_lt_self q)
    · norm_num [step,k.not_gt,k.ne']

theorem p175_l38 {a b : ℝ} (o : a < b) (i : (0:ℝ) ∈ Icc a b) :
    ¬ ContinuousWithinAt step (Icc a b) 0 := by
  intro h
  obtain ⟨d,q,t⟩ := Metric.continuousWithinAt_iff.mp h (1/2) (by norm_num)
  obtain ⟨x,j,u,v⟩ := p175_l35 o i q
  have w := t j (by rwa [Real.dist_eq])
  rw [Real.dist_eq,v] at w; exact (lt_irrefl _ w)

theorem appendix_4_i_1 :
    ¬ ContinuousOn step (Icc (-1) 1) ∧ ¬ UC step (Icc (-1) 1) := by
  have h : ¬ ContinuousOn step (Icc (-1) 1) := fun k =>
    p175_l38 (by norm_num : (-1:ℝ) < 1) (by norm_num) (k _ (by norm_num))
  exact ⟨h,fun k => h (exercise_4_1_13_b k)⟩

theorem p175_l45 (P : ℕ → Bool) (h : SignAt (val (goldR P))) :
    goldbach ∨ ∃ m, alarm m = true := by
  apply p085_l18 P
  simp only [realEq,realLt,valZero]
  cases h <;> tauto

theorem p175_l39 (P : ℕ → Bool) (select : ∀ x ∈ Icc (-1:ℝ) 1, SignAt x) :
    goldbach ∨ ∃ m, alarm m = true :=
  p175_l45 P (select _ (remark_4_2_18 P).1)

inductive JumpBranch (x : ℝ) : Type
  | first (i : x ∈ Ico (-5:ℝ) (-4))
  | cosine (i : x ∈ Ico (-4:ℝ) (-1))
  | third (i : x ∈ Ico (-1:ℝ) 1)
  | fourth (i : x ∈ Ico 1 2)
  | bowl (i : x ∈ Ico 2 4)
  | last (i : x ∈ Icc 4 5)

def example_4_2_29 {x : ℝ} : JumpBranch x → ℝ
  | .first _ => 0
  | .cosine _ => Real.cos (Real.pi*x)
  | .third _ => x/3
  | .fourth _ => 0
  | .bowl _ => (x-3)^2/2+1/2
  | .last _ => 13/10

theorem p175_l49 (P : ℕ → Bool) (select : ∀ x ∈ Icc (-5:ℝ) 5, JumpBranch x) :
    val (goldR P) < 0 ∨ 0 ≤ val (goldR P) := by
  obtain ⟨l,u⟩ := (remark_4_2_18 P).1
  have t := select (1+val (goldR P)) ⟨by linarith,by linarith⟩
  cases t with
  | first i => exact .inl (by linarith [i.2])
  | cosine i => exact .inl (by linarith [i.2])
  | third i => exact .inl (by linarith [i.2])
  | fourth i => exact .inr (by linarith [i.1])
  | bowl i => exact .inr (by linarith [i.1])
  | last i => exact .inr (by linarith [i.1])

theorem appendix_4_i_2 (x : ℝ) : Nonempty (JumpBranch x) ↔
    x ∈ Ico (-5:ℝ) (-4) ∪ Ico (-4:ℝ) (-1) ∪ Ico (-1:ℝ) 1 ∪ Ico 1 2 ∪ Ico 2 4 ∪ Icc 4 5 := by
  simp only [mem_union]
  constructor
  · rintro ⟨i⟩; cases i <;> tauto
  · rintro (((((i|i)|i)|i)|i)|i)
    · exact ⟨.first i⟩
    · exact ⟨.cosine i⟩
    · exact ⟨.third i⟩
    · exact ⟨.fourth i⟩
    · exact ⟨.bowl i⟩
    · exact ⟨.last i⟩

theorem p176_l35 (x : ℝ) : Nonempty (JumpBranch x) ↔ x ∈ Icc (-5:ℝ) 5 := by
  rw [appendix_4_i_2]; simp only [mem_union,mem_Ico,mem_Icc]
  constructor
  · rintro (((((h|h)|h)|h)|h)|h) <;> constructor <;> linarith
  · rintro ⟨l,r⟩
    by_cases u : x < -4
    · exact .inl (.inl (.inl (.inl (.inl ⟨l,u⟩))))
    by_cases v : x < -1
    · exact .inl (.inl (.inl (.inl (.inr ⟨not_lt.mp u,v⟩))))
    by_cases w : x < 1
    · exact .inl (.inl (.inl (.inr ⟨not_lt.mp v,w⟩)))
    by_cases k : x < 2
    · exact .inl (.inl (.inr ⟨not_lt.mp w,k⟩))
    by_cases j : x < 4
    · exact .inl (.inr ⟨not_lt.mp k,j⟩)
    exact .inr ⟨not_lt.mp j,r⟩

theorem p176_l53 :
    example_4_2_29 (x := -2) (.cosine (by norm_num)) = 1 ∧
    example_4_2_29 (x := 3) (.bowl (by norm_num)) = 1/2 ∧
    example_4_2_29 (x := 4) (.last (by norm_num)) = 13/10 := by
  norm_num [example_4_2_29,show Real.pi*(-2) = -(2*Real.pi) by ring,Real.cos_two_pi]

theorem p177_l13 (a b : ℝ) :
    UC (fun x : ℝ => ∫ t in (0:ℝ)..x, Real.exp (-(t^2))) (Icc a b) := by
  have k : Continuous (fun t : ℝ => Real.exp (-(t^2))) := by fun_prop
  exact compactUC (intervalIntegral.continuous_primitive (fun u v =>
    k.intervalIntegrable u v) 0) a b

def ripple (x : ℝ) := x^2*Real.sin (1/x)

theorem p177_l14_counterexample :
    Differentiable ℝ ripple ∧ UC ripple (Icc 0 1) ∧ ¬ UC (deriv ripple) (Icc 0 1) := by
  have origin : HasDerivAt ripple 0 0 := by
    apply hasDerivAt_iff_tendsto_slope_zero.mpr
    apply Metric.tendsto_nhdsWithin_nhds.mpr
    intro e q
    refine ⟨e,q,fun x i t => ?_⟩
    have k : x ≠ 0 := i
    rw [Real.dist_eq,sub_zero] at t
    have eval : x⁻¹ * ripple x = x*Real.sin (1/x) := by
      unfold ripple; field_simp
    rw [Real.dist_eq,sub_zero,zero_add,show ripple 0 = 0 by simp [ripple],sub_zero,
      smul_eq_mul,eval,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)).trans_lt t
  have away {x : ℝ} (h : x ≠ 0) :
      HasDerivAt ripple (2*x*Real.sin (1/x)-Real.cos (1/x)) x := by
    have t := (hasDerivAt_pow 2 x).mul
      (((hasDerivAt_const x (1:ℝ)).fun_div (hasDerivAt_id' x) h).sin)
    convert t using 1 <;> norm_num [ripple] <;> field_simp <;> ring
  have r : Differentiable ℝ ripple := by
    intro x
    by_cases h : x = 0
    · subst x; exact origin.differentiableAt
    · exact (away h).differentiableAt
  refine ⟨r,compactUC r.continuous _ _,p157_l26 one_pos ?_⟩
  intro d q
  obtain ⟨_,⟨n,rfl⟩,_,s⟩ := phase one_pos q
  obtain ⟨i,t,w⟩ := s 0 le_rfl
  refine ⟨_,Ioo_subset_Icc_self i,0,⟨le_rfl,zero_le_one⟩,by rwa [sub_zero,abs_of_pos i.1],?_⟩
  rw [(away i.1.ne').deriv,origin.deriv,w,Real.sin_add_nat_mul_two_pi,Real.cos_add_nat_mul_two_pi]
  norm_num

theorem p177_l19_counterexample :
    (∀ n : ℕ, UC (fun x => x^n) (Icc 0 1)) ∧
    (∀ x ∈ Icc (0:ℝ) 1, Tendsto (fun n : ℕ => x^n) atTop (𝓝 (jump x))) ∧
    ¬ UC jump (Icc 0 1) := by
  refine ⟨fun n => compactUC (continuous_id.pow n) _ _,?_,exercise_4_2_5_b.2⟩
  intro x i
  rcases i.2.eq_or_lt with t|t
  · subst x; simpa [jump] using
      (show Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1) from tendsto_const_nhds)
  · rw [jump,if_pos t]; exact tendsto_pow_atTop_nhds_zero_of_lt_one i.1 t

theorem p177_l19_corrected {S : Set ℝ} {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ}
    (k : ∀ n, UC (f n) S) (w : ∀ e > 0, ∃ n, ∀ x ∈ S, |f n x-g x| ≤ e) : UC g S := by
  intro e p
  have q : 0 < e/3 := by linarith
  obtain ⟨n,a⟩ := w _ q
  obtain ⟨d,r,t⟩ := k n _ q
  refine ⟨_,r,fun x i y j u => ?_⟩
  have l := a x i
  rw [abs_sub_comm] at l
  linarith [abs_sub_le (g x) (f n x) (g y),abs_sub_le (f n x) (f n y) (g y),a y j,t x i y j u]

theorem p177_l14_corrected {f : ℝ → ℝ} {a b : ℝ} (h : Differentiable ℝ f)
    (w : ∀ e > 0, ∃ n : ℕ, ∀ x ∈ Icc a b,
      |(f (x+1/((n:ℝ)+1))-f x)*((n:ℝ)+1)-deriv f x| ≤ e) :
    UC (deriv f) (Icc a b) := by
  refine p177_l19_corrected
    (f := fun n x => (f (x+1/((n:ℝ)+1))-f x)*((n:ℝ)+1)) ?_ w
  intro n
  exact compactUC (((h.continuous.comp (continuous_id.add continuous_const)).sub
    h.continuous).mul continuous_const) a b

abbrev HeavisideWithSign := @example_4_2_28
abbrev StepGraph := @p175_l24
abbrev HalfJump := @p175_l35
abbrev DiscontinuityAtZero := @p175_l38
abbrev HeavisideExercise := @appendix_4_i_1
abbrev SignDecidesGoldbach := @p175_l45
abbrev TotalStepRequiresDecision := @p175_l39
abbrev JumpRequiresComparison := @p175_l49
abbrev SixPieceJump := @example_4_2_29
abbrev KnownJumpBranch := @appendix_4_i_2
abbrev ExternalJumpDomain := @p176_l35
abbrev JumpGraphValues := @p176_l53
abbrev GaussianPrimitive := @p177_l13
abbrev DiscontinuousDerivative := @p177_l14_counterexample
abbrev UniformDifferenceQuotients := @p177_l14_corrected
abbrev PointwiseLimitFailure := @p177_l19_counterexample
abbrev UniformApproximation := @p177_l19_corrected
end
end Bridger.RealAnalysisConstructive.Chapter04
