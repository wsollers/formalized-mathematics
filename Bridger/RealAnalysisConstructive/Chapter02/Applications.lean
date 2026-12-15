import Bridger.RealAnalysisConstructive.Chapter02.Roots
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Complex.ExponentialBounds

namespace Bridger.RealAnalysisConstructive.Chapter02
noncomputable section
open Set Chapter01 MeasureTheory
open scoped Interval

variable {n : ℕ}
def arithmetic (a : Fin n → ℝ) := (∑ i, a i)/n
def geometric (a : Fin n → ℝ) := root n (∏ i, a i)
def harmonic (a : Fin n → ℝ) := (arithmetic (fun i => (a i)⁻¹))⁻¹

theorem exercise_2_2_7_c (a : Fin n → ℝ) : harmonic a = n/(∑ i, (a i)⁻¹) := by
  simp [harmonic,arithmetic,inv_div]

lemma amgm (p : 0 < n) (a : Fin n → ℝ) (h : ∀ i, 0 < a i) :
    geometric a ≤ arithmetic a := by
  have e : (∏ i, (a i) ^ (n⁻¹ : ℝ)) = geometric a := by
    apply rootBridge p (Finset.prod_nonneg (fun i _ => Real.rpow_nonneg (h i).le _))
    rw [← Finset.prod_pow]
    exact Finset.prod_congr rfl (fun i _ => Real.rpow_inv_natCast_pow (h i).le p.ne')
  rw [← e,arithmetic,div_eq_inv_mul,Finset.mul_sum]
  exact Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _ => (n⁻¹ : ℝ)) a
    (fun _ _ => by positivity) (by simp [p.ne']) (fun i _ => (h i).le)

theorem exercise_2_2_7 (p : 0 < n) (a : Fin n → ℝ) (h : ∀ i, 0 < a i) :
    geometric a ≤ arithmetic a ∧ harmonic a ≤ geometric a := by
  have q := amgm p (fun i => (a i)⁻¹) (fun i => inv_pos.mpr (h i))
  have v : 0 < ∏ i, a i := Finset.prod_pos (fun i _ => h i)
  change root n (∏ i, (a i)⁻¹) ≤ _ at q
  rw [Finset.prod_inv_distrib,root,Real.inv_rpow v.le] at q
  refine ⟨amgm p a h,?_⟩
  have t := inv_anti₀ (inv_pos.mpr (Real.rpow_pos_of_pos v _)) q
  rw [inv_inv] at t
  exact t

theorem p099_l24 {x y : ℝ} (a : 0 < x) (b : x ≤ y) :
    Real.log x = (∫ t in (1:ℝ)..x, t⁻¹) ∧
    Real.log y - Real.log x = (∫ t in x..y, t⁻¹) ∧
    (∀ t ∈ Icc x y, y⁻¹ ≤ t⁻¹ ∧ t⁻¹ ≤ x⁻¹) := by
  have p := a.trans_le b
  rw [integral_inv_of_pos one_pos a,div_one,integral_inv_of_pos a p,Real.log_div p.ne' a.ne']
  exact ⟨rfl,rfl,fun _ t => ⟨inv_anti₀ (a.trans_le t.1) t.2,inv_anti₀ a t.1⟩⟩

theorem exercise_2_2_11 {A B : ℝ} (a : 0 < A) (o : A ≤ B) :
    Bi Real.log A B B⁻¹ A⁻¹ ∧ Bi Real.exp (Real.log A) (Real.log B) A B := by
  have b := a.trans_le o
  have h : Bi Real.log A B B⁻¹ A⁻¹ := by
    apply of_bounds (inv_pos.mpr b) (inv_anti₀ a o)
    intro x y l t r
    have xp := a.trans_le l
    have yp := xp.trans_le t
    have h := p099_l24 xp t
    rw [h.2.1]
    have int : IntervalIntegrable (fun s : ℝ => s⁻¹) volume x y :=
      (continuousOn_inv₀.mono (show [[x,y]] ⊆ {0}ᶜ by
        rw [uIcc_of_le t]; exact fun s i => (xp.trans_le i.1).ne')).intervalIntegrable
    have low : (∫ _ in x..y, B⁻¹) ≤ ∫ s in x..y, s⁻¹ :=
      intervalIntegral.integral_mono_on t intervalIntegrable_const int
        (fun s i => (inv_anti₀ yp r).trans (h.2.2 s i).1)
    have high : (∫ s in x..y, s⁻¹) ≤ ∫ _ in x..y, A⁻¹ :=
      intervalIntegral.integral_mono_on t int intervalIntegrable_const
        (fun s i => (h.2.2 s i).2.trans (inv_anti₀ a l))
    simpa only [intervalIntegral.integral_const,smul_eq_mul,mul_comm] using And.intro low high
  have s : SectionOn Real.log Real.exp A B (Real.log A) (Real.log B) := by
    refine ⟨?_,fun _ _ => Real.log_exp _⟩
    intro z i
    exact ⟨by simpa [Real.exp_log a] using Real.exp_le_exp.mpr i.1,
      by simpa [Real.exp_log b] using Real.exp_le_exp.mpr i.2⟩
  exact ⟨h,by simpa using inverseBounds h s⟩

theorem exercise_2_2_12_a : Bi (fun x => x^2) 0.832 0.833 1.664 1.666 := by
  convert (exercise_2_1_2 (by norm_num : (0:ℝ) < 0.832) (by norm_num : (0.832:ℝ) ≤ 0.833)).1 using 1 <;>
    norm_num

def sumPairs : ℕ → ℚ
  | 0 => 0
  | n+1 => sumPairs n + 1/(2*(n+1:ℚ)-1) - 1/(2*(n+1:ℚ))

theorem p100_l03 (n : ℕ) : (panel 1 n).toProd = (sumPairs n,sumPairs n+1/(2*(n:ℚ)+1)) := by
  have h (k : ℕ) : partialAlt (reciprocalTerm 1) (2*k) = sumPairs k := by
    induction k with
    | zero => simp [partialAlt,sumPairs]
    | succ k ih =>
      rw [(p059_l24 _ _).2,(p059_l24 _ _).1,ih,sumPairs]
      unfold reciprocalTerm; push_cast; ring
  change (partialAlt (reciprocalTerm 1) (2*n),partialAlt (reciprocalTerm 1) (2*n+1)) = _
  rw [(p059_l24 _ _).1,h]
  simp [reciprocalTerm]

def targetBox := panel 1 10000
def midSquare := pt ((0.8325:ℚ)^2)

theorem exercise_2_2_12_b :
    brackets targetBox (Real.log 2) ∧ (0.832:ℝ)^2 ≤ targetBox.fst ∧
    (targetBox.snd:ℝ) ≤ (0.833:ℝ)^2 ∧ (0.8325:ℝ)^2 < targetBox.fst ∧
    (targetBox.snd:ℝ)-targetBox.fst < 1.664*(0.833-0.832)/4 := by
  have h := inside (A := logTwoR) (I := targetBox) ⟨10000,rfl⟩
  rw [p059_l63] at h
  have w : (targetBox.snd:ℝ)-targetBox.fst = 1/20001 := by
    have q : targetBox.snd-targetBox.fst = 1/20001 := by
      change width (panel 1 10000) = _
      rw [(exercise_1_4_2_b _).2]; norm_num
    simpa only [Rat.cast_sub, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using congrArg (fun x : ℚ => (x : ℝ)) q
  have x := Real.log_two_gt_d9
  have y := Real.log_two_lt_d9
  exact ⟨h,by linarith [h.2],by linarith [h.1],by linarith [h.2],by linarith⟩

theorem exercise_2_2_12_c :
    compareBoxes midSquare targetBox = .right ∧
    selectHalf 0.832 0.833 (compareBoxes midSquare targetBox) = (0.8325,0.833) ∧
    (0.833:ℝ)-0.8325 = (0.833-0.832)/2 ∧
    Real.log 2 ∈ Icc ((0.8325:ℝ)^2) ((0.833:ℝ)^2) ∧
    Real.sqrt (Real.log 2) ∈ Icc 0.8325 0.833 := by
  obtain ⟨⟨u,v⟩,_,w,t,_⟩ := exercise_2_2_12_b
  have e : midSquare.snd < targetBox.fst := by
    change (0.8325:ℚ)^2 < targetBox.fst
    apply Rat.cast_lt (K := ℝ) |>.mp
    norm_num at t ⊢; exact t
  have h : compareBoxes midSquare targetBox = .right := if_pos e
  have p := Real.sqrt_nonneg (Real.log 2)
  have q := Real.sq_sqrt (show 0 ≤ Real.log 2 by linarith [Real.log_two_gt_d9])
  refine ⟨h,by rw [h]; norm_num [selectHalf,mid],by norm_num,⟨t.le.trans u,v.trans w⟩,?_⟩
  constructor <;> nlinarith

abbrev ArithmeticMean := @arithmetic
abbrev GeometricMean := @geometric
abbrev HarmonicMean := @harmonic
abbrev HarmonicFormula := @exercise_2_2_7_c
abbrev ThreeMeans := @exercise_2_2_7
abbrev ReciprocalRectangles := @p099_l24
abbrev CalculusSlopes := @exercise_2_2_11
abbrev DecimalSquare := @exercise_2_2_12_a
abbrev DecimalLogBracket := @exercise_2_2_12_b
abbrev DecimalHalf := @exercise_2_2_12_c
abbrev HarmonicLoop := @p100_l03

end
end Bridger.RealAnalysisConstructive.Chapter02
