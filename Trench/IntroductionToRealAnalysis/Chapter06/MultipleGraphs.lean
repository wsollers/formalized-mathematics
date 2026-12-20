import Trench.IntroductionToRealAnalysis.Chapter06.ScalarGraphs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter06
open Set Filter Real Matrix
open scoped Topology
open Chapter05 (E ray)

def twoRoots (p : E 2 × E 1) : E 1 :=
  !₂[2*p.1 0^2*p.1 1^4-3*p.2 0*p.1 0*p.1 1^3+p.2 0^2*p.1 0^4*p.1 1^3]

theorem exercise_6_4_7_a :
    (∀ t : ℝ, twoRoots (!₂[1,1],!₂[t]) = 0 ↔ t = 1 ∨ t = 2) ∧
    graphFit twoRoots !₂[1,1] (!₂[1] : E 1) !![5,2] ∧ graphFit twoRoots !₂[1,1] (!₂[2] : E 1) !![-14,-2] := by
  have c : ContDiff ℝ 1 twoRoots := by
    rw [contDiff_piLp]; intro i; fin_cases i; simp [twoRoots]; fun_prop
  have r (t : ℝ) : rates twoRoots !₂[1,1] (!₂[t] : E 1)
      !![4-3*t+4*t^2,8-9*t+3*t^2] !![2*t-3] := by
    intro a b i
    have d := ray !₂[1,1] a; have e := ray (!₂[t] : E 1) b 0
    fin_cases i
    convert! (((((d 0).pow 2).const_mul 2).mul ((d 1).pow 4)).sub
      (((e.const_mul 3).mul (d 0)).mul ((d 1).pow 3))).add
      (((e.pow 2).mul ((d 0).pow 4)).mul ((d 1).pow 3)) using 1 <;>
      norm_num [Matrix.cons_val_two,Matrix.cons_val_three,Fin.ext_iff,Pi.add_def,Pi.mul_def,Pi.sub_def,Pi.pow_def,twoRoots,theorem_6_1_7_a,Fin.sum_univ_succ] <;> ring!
  have z (t : ℝ) : twoRoots (!₂[1,1],!₂[t]) = 0 ↔ t = 1 ∨ t = 2 := by
    rw [← sub_eq_zero (a := t) (b := 1),← sub_eq_zero (a := t) (b := 2),← mul_eq_zero]
    constructor
    · intro h; have q := congrArg (fun z : E 1 => z 0) h
      norm_num [Matrix.cons_val_two,Matrix.cons_val_three,Fin.ext_iff,Pi.add_def,Pi.mul_def,Pi.sub_def,Pi.pow_def,twoRoots] at q; linarith
    · intro h; ext i; fin_cases i; norm_num [Matrix.cons_val_two,Matrix.cons_val_three,Fin.ext_iff,Pi.add_def,Pi.mul_def,Pi.sub_def,Pi.pow_def,twoRoots]; linarith
  refine ⟨z,graphFit_of (c.contDiffAt) ((z 1).mpr (.inl rfl)) (r 1) ?_ ?_,
    graphFit_of (c.contDiffAt) ((z 2).mpr (.inr rfl)) (r 2) ?_ ?_⟩
  all_goals
    first
    | solve | norm_num [Matrix.cons_val_two,Matrix.cons_val_three,Fin.ext_iff,Pi.add_def,Pi.mul_def,Pi.sub_def,Pi.pow_def,det_fin_one]
    | ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.cons_val_three,Fin.ext_iff,Pi.add_def,Pi.mul_def,Pi.sub_def,Pi.pow_def,mul_apply,Fin.sum_univ_succ]

def periodicRoots (p : E 2 × E 1) : E 1 :=
  !₂[cos (p.2 0)*cos (p.1 0)+sin (p.2 0)*sin (p.1 1)]

theorem exercise_6_4_7_b :
    (∀ t : ℝ, periodicRoots (!₂[0,π],!₂[t]) = 0 ↔ ∃ k : ℤ, t = (2*k+1)*π/2) ∧
    ∀ t : ℝ, periodicRoots (!₂[0,π],!₂[t]) = 0 →
      graphFit periodicRoots !₂[0,π] (!₂[t] : E 1) !![0,-1] := by
  have z (t : ℝ) : periodicRoots (!₂[0,π],!₂[t]) = 0 ↔ cos t = 0 := by
    constructor
    · intro h; simpa [periodicRoots] using congrArg (fun z : E 1 => z 0) h
    · intro h; ext i; fin_cases i; simp [periodicRoots,h]
  refine ⟨fun t => (z t).trans Real.cos_eq_zero_iff,fun t h =>
    graphFit_of (A := !![0,-sin t]) (B := !![-sin t]) ?_ h ?_ ?_ ?_⟩
  · rw [contDiffAt_piLp]; intro i; fin_cases i; simp [periodicRoots]; fun_prop
  · intro a b i; fin_cases i
    have d := ray !₂[0,π] a; have e := ray (!₂[t] : E 1) b 0
    convert! (e.cos.mul (d 0).cos).add (e.sin.mul (d 1).sin) using 1 <;>
      norm_num [Matrix.cons_val_two,Matrix.cons_val_three,Fin.ext_iff,Pi.add_def,Pi.mul_def,Pi.sub_def,Pi.pow_def,periodicRoots,theorem_6_1_7_a,Fin.sum_univ_succ] <;> ring!
  · rcases Real.cos_eq_zero_iff_sin_eq.mp ((z t).mp h) with w|w <;> norm_num [Matrix.cons_val_two,Matrix.cons_val_three,Fin.ext_iff,Pi.add_def,Pi.mul_def,Pi.sub_def,Pi.pow_def,det_fin_one,w]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [mul_apply,Fin.sum_univ_succ]

def signPair (p : E 2 × E 2) : E 2 :=
  !₂[p.1 0*p.1 1*p.2 0-4*p.1 1*p.2 0+9*p.1 0*p.2 1,2*p.1 0*p.1 1-3*p.1 1^2+p.2 1^2]

theorem exercise_6_4_11 :
    (∀ u v : ℝ, signPair (!₂[1,1],!₂[u,v]) = 0 ↔ u = 3*v ∧ (v = 1 ∨ v = -1)) ∧
    ∀ s : ℝ, s = 1 ∨ s = -1 →
      graphFit signPair !₂[1,1] !₂[3*s,s] !![s,3*s;-s,2*s] := by
  have e (u v : ℝ) : signPair (!₂[1,1],!₂[u,v]) = 0 ↔ u = 3*v ∧ (v = 1 ∨ v = -1) := by
    constructor
    · intro h
      have x := congrArg (fun z : E 2 => z 0) h
      have y := congrArg (fun z : E 2 => z 1) h
      norm_num [Matrix.cons_val_two,Matrix.cons_val_three,Fin.ext_iff,Pi.add_def,Pi.mul_def,Pi.sub_def,Pi.pow_def,signPair] at x y
      refine ⟨by linarith,?_⟩
      exact (eq_or_eq_neg_of_sq_eq_sq _ _ (by nlinarith : v^2 = (1:ℝ)^2))
    · rintro ⟨rfl,rfl|rfl⟩ <;> ext i <;> fin_cases i <;> norm_num [Matrix.cons_val_two,Matrix.cons_val_three,Fin.ext_iff,Pi.add_def,Pi.mul_def,Pi.sub_def,Pi.pow_def,signPair]
  refine ⟨e,fun s hs => graphFit_of (A := !![12*s,-9*s;2,-4]) (B := !![-3,9;0,2*s])
    ?_ ((e _ _).mpr ⟨rfl,hs⟩) ?_ ?_ ?_⟩
  · rw [contDiffAt_piLp]; intro i; fin_cases i <;> simp [signPair] <;> fun_prop
  · intro a b i
    have d := ray !₂[1,1] a; have r := ray !₂[3*s,s] b
    fin_cases i
    · convert! ((((d 0).mul (d 1)).mul (r 0)).sub (((d 1).const_mul 4).mul (r 0))).add
        (((d 0).const_mul 9).mul (r 1)) using 1 <;>
        norm_num [Matrix.cons_val_two,Matrix.cons_val_three,Fin.ext_iff,Pi.add_def,Pi.mul_def,Pi.sub_def,Pi.pow_def,signPair,theorem_6_1_7_a,Fin.sum_univ_succ] <;> ring!
    · convert! ((((d 0).const_mul 2).mul (d 1)).sub (((d 1).pow 2).const_mul 3)).add
        ((r 1).pow 2) using 1 <;> norm_num [Matrix.cons_val_two,Matrix.cons_val_three,Fin.ext_iff,Pi.add_def,Pi.mul_def,Pi.sub_def,Pi.pow_def,signPair,theorem_6_1_7_a,Fin.sum_univ_succ] <;> ring!
  · rcases hs with rfl|rfl <;> norm_num [Matrix.cons_val_two,Matrix.cons_val_three,Fin.ext_iff,Pi.add_def,Pi.mul_def,Pi.sub_def,Pi.pow_def,det_fin_two]
  · rcases hs with rfl|rfl <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.cons_val_two,Matrix.cons_val_three,Fin.ext_iff,Pi.add_def,Pi.mul_def,Pi.sub_def,Pi.pow_def,mul_apply,Fin.sum_univ_succ]

abbrev TwoSimpleRealBranches := @exercise_6_4_7_a -- 442:3-8
abbrev AllOddQuarterTurns := @exercise_6_4_7_b -- 442:9-11
abbrev TwoOppositeImplicitMatrices := @exercise_6_4_11 -- 442:36-42

end Trench.IntroductionToRealAnalysis.Chapter06
