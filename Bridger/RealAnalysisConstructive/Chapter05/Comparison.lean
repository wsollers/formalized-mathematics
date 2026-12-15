import Bridger.RealAnalysisConstructive.Chapter05.Completion
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

namespace Bridger.RealAnalysisConstructive.Chapter05
noncomputable section
open Set Finset MeasureTheory Chapter04

variable {a b c : ℝ} {f g : ℝ → ℝ}

lemma contUC (h : ContinuousOn f (Icc a b)) : UC f (Icc a b) :=
  p156_l04.mpr (isCompact_Icc.uniformContinuousOn_of_continuous h)

lemma ucCont (h : UC f (Icc a b)) : ContinuousOn f (Icc a b) :=
  (p156_l04.mp h).continuousOn

lemma areaEq (o : a ≤ b) (h : ContinuousOn f (Icc a b)) :
    area f a b = ∫ x in a..b, f x := by
  have k {u v : ℝ} (t : u ≤ v) (i : Icc u v ⊆ Icc a b) :
      IntervalIntegrable f volume u v := (h.mono i).intervalIntegrable_of_Icc t
  apply summary_5_1_13 o (contUC h) (J := fun u v => ∫ x in u..v, f x)
  · intro u v L U t i s
    have r := intervalIntegral.integral_mono_on t (intervalIntegrable_const (c := L))
      (k t i) (fun x j => (s x j).1)
    have w := intervalIntegral.integral_mono_on t (k t i) (intervalIntegrable_const (c := U))
      (fun x j => (s x j).2)
    simpa only [Set.mem_Icc,intervalIntegral.integral_const,smul_eq_mul,mul_comm] using And.intro r w
  · intro u v x j i
    exact intervalIntegral.integral_add_adjacent_intervals
      (k j.1 ((Icc_subset_Icc le_rfl j.2).trans i))
      (k j.2 ((Icc_subset_Icc j.1 le_rfl).trans i))

lemma areaEqUnordered (h : ContinuousOn f (uIcc a b)) :
    area f a b = ∫ x in a..b, f x := by
  rcases le_total a b with o|o
  · rw [uIcc_of_le o] at h; exact areaEq o h
  · rw [Set.uIcc_comm,uIcc_of_le o] at h
    rw [areaFlip f b a,areaEq o h,intervalIntegral.integral_symm]
    simp

lemma areaCongr (o : a ≤ b) (h : ContinuousOn f (Icc a b)) (e : EqOn f g (Icc a b)) :
    area f a b = area g a b := by
  rw [areaEq o h,areaEq o (h.congr e.symm)]
  apply intervalIntegral.integral_congr; rwa [uIcc_of_le o]

lemma areaMono (o : a ≤ b) (h : ContinuousOn f (Icc a b)) (k : ContinuousOn g (Icc a b))
    (r : ∀ x ∈ Icc a b, f x ≤ g x) : area f a b ≤ area g a b := by
  rw [areaEq o h,areaEq o k]
  exact intervalIntegral.integral_mono_on o (h.intervalIntegrable_of_Icc o)
    (k.intervalIntegrable_of_Icc o) r

lemma areaAbs (o : a ≤ b) (h : ContinuousOn f (Icc a b)) :
    |area f a b| ≤ area (fun x => |f x|) a b := by
  rw [areaEq o h,areaEq o h.abs]
  exact intervalIntegral.abs_integral_le_integral_abs o

lemma areaScale (o : a ≤ b) (h : ContinuousOn f (Icc a b)) (r : ℝ) :
    area (fun x => r*f x) a b = r*area f a b := by
  rw [areaEq (f := fun x => r*f x) o (continuousOn_const.mul h),areaEq o h,intervalIntegral.integral_const_mul]

lemma areaSub (o : a ≤ b) (h : ContinuousOn f (Icc a b)) (k : ContinuousOn g (Icc a b)) :
    area (fun x => f x-g x) a b = area f a b-area g a b := by
  rw [areaEq (f := fun x => f x-g x) o (h.sub k),areaEq o h,areaEq o k,
    intervalIntegral.integral_sub (h.intervalIntegrable_of_Icc o) (k.intervalIntegrable_of_Icc o)]

lemma areaConst (a b c : ℝ) : area (fun _ => c) a b = c*(b-a) := by
  rw [areaEqUnordered continuousOn_const,intervalIntegral.integral_const,smul_eq_mul,mul_comm]

theorem exercise_5_1_4_uc (a b : ℝ) :
    UC (fun _ => 1) (Icc a b) ∧ UC (fun x => x) (Icc a b) ∧ UC (fun x => x^2) (Icc a b) :=
  ⟨constantUC _ _,contUC continuousOn_id,contUC (continuousOn_id.pow 2)⟩
abbrev ThreeUniformIntegrands := @exercise_5_1_4_uc

theorem exercise_5_1_4_one (a b : ℝ) : area (fun _ => 1) a b = b-a := by
  rw [areaConst,one_mul]
abbrev IntegralOne := @exercise_5_1_4_one

theorem exercise_5_1_4_id (a b : ℝ) : area (fun x => x) a b = (b^2-a^2)/2 :=
  (areaEqUnordered continuousOn_id).trans integral_id
abbrev IntegralIdentity := @exercise_5_1_4_id

theorem exercise_5_1_4_sq (a b : ℝ) : area (fun x => x^2) a b = (b^3-a^3)/3 := by
  rw [areaEqUnordered (f := fun x : ℝ => x^2) (by fun_prop),integral_pow]; norm_num
abbrev IntegralSquare := @exercise_5_1_4_sq

theorem exercise_5_1_4_hint (n : ℕ) :
    (∑ i ∈ range n, ((i:ℝ)+1)) = n*(n+1:ℝ)/2 ∧
    (∑ i ∈ range n, ((i:ℝ)+1)^2) = n*(n+1:ℝ)*(2*n+1)/6 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [sum_range_succ,sum_range_succ,ih.1,ih.2]
    push_cast; constructor <;> ring
abbrev ArithmeticSums := @exercise_5_1_4_hint

end
end Bridger.RealAnalysisConstructive.Chapter05
