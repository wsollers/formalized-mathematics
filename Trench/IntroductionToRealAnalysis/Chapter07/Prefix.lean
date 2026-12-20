import Trench.IntroductionToRealAnalysis.Chapter07.Slabs
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter07
open Lebl.BasicAnalysis2.Chapter10 MeasureTheory Matrix Set Real
open scoped Matrix Classical

def running (n : ℕ) : Matrix (Fin (n+1)) (Fin (n+1)) ℝ :=
  Matrix.of fun i j => if j ≤ i then 1 else 0

theorem p523_l46 (n : ℕ) : (running n).det = 1 := by
  rw [Matrix.det_of_lowerTriangular]
  · simp [running]
  intro i j h
  have p : i < j := h
  simp [running,not_le_of_gt p]

theorem example_7_3_8 {n : ℕ} {a b : X (Fin (n+1))} (h : a ≤ b) :
    let S := {x : X (Fin (n+1)) | ∀ i, (∑ j, if j ≤ i then x j else 0) ∈ Icc (a i) (b i)}
    let f := fun x : X (Fin (n+1)) => exp (∑ i, x i)
    OnRegion S f ∧ RegionInt S f =
      ∏ i, if i = Fin.last n then exp (b i)-exp (a i) else b i-a i := by
  intro S f
  let A := running n
  have d : A.det ≠ 0 := (p523_l46 n).trans_ne one_ne_zero
  have e : S = slabs A a b := by
    ext x
    simp [S,slabs,A,running,mulVec,dotProduct,ite_mul,Pi.le_def,forall_and]
  obtain ⟨z,q⟩ := inverseData d a b
  have w := linearFormula (A := A⁻¹) (f := f) isCompact_Icc
    (fromBoundary isCompact_Icc.isBounded (boxNull a b)) (by rw [z]; exact inv_ne_zero d)
    (by unfold f; fun_prop)
  have t (x : X (Fin (n+1))) : f (A⁻¹ *ᵥ x) = exp (x (Fin.last n)) := by
    have v := congrFun (show A *ᵥ (A⁻¹ *ᵥ x) = x by
      rw [mulVec_mulVec,A.mul_nonsing_inv (isUnit_iff_ne_zero.mpr d),one_mulVec]) (Fin.last n)
    have u (y : X (Fin (n+1))) : (A *ᵥ y) (Fin.last n) = ∑ i, y i := by
      simp [A,running,mulVec,dotProduct,Fin.le_last]
    rw [u] at v
    exact congrArg exp v
  let g := fun i : Fin (n+1) => if i = Fin.last n then exp else fun _ : ℝ => (1:ℝ)
  have H (x : X (Fin (n+1))) : (∏ i, g i (x i)) = exp (x (Fin.last n)) := by
    simp [g,ite_apply]
  have K (i) : (∫ u in Icc (a i) (b i), g i u) =
      if i = Fin.last n then exp (b i)-exp (a i) else b i-a i := by
    split_ifs with hi
    · subst i; simp only [g,if_true,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (h _), integral_exp]
    simp [g,hi,setIntegral_const,Real.volume_real_Icc_of_le (h i)]
  rw [e,← q]
  refine ⟨w.1,w.2.trans ?_⟩
  simp only [z,show A.det = 1 from p523_l46 n,inv_one,abs_one,one_mul,t]
  simpa only [H,K] using boxProduct a b g

private abbrev sym3 := Icc (fun _ : Fin 3 => (-1:ℝ)) (fun _ => 1)

private lemma mixedZero (i j : Fin 3) (h : i ≠ j) :
    (∫ x in sym3, x i*x j) = 0 := by
  let g := fun k : Fin 3 => fun u : ℝ =>
    (if k = i then u else 1)*(if k = j then u else 1)
  have e (x : X (Fin 3)) : (∏ k, g k (x k)) = x i*x j := by
    simp only [g,Finset.prod_mul_distrib]; simp
  have p := boxProduct (fun _ => -1) (fun _ => 1) g
  simp_rw [e] at p
  refine p.trans (Finset.prod_eq_zero (Finset.mem_univ i) ?_)
  simp only [g,h,if_true,if_false,mul_one,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (show (-1:ℝ) ≤ 1 by norm_num),integral_id]
  norm_num

theorem exercise_7_3_15 :
    let A : Matrix (Fin 3) (Fin 3) ℝ := !![1,-1,0;0,1,-1;1,0,1]
    let S := slabs A (fun _ => -1) (fun _ => 1)
    let f := fun x : X (Fin 3) => 3*(x 0)^2+2*x 1+x 2
    OnRegion S f ∧ RegionInt S f = 3 := by
  intro A S f
  let B : Matrix (Fin 3) (Fin 3) ℝ := !![1/2,1/2,1/2;-1/2,1/2,1/2;-1/2,-1/2,1/2]
  have d : A.det = 2 := by norm_num [A,Matrix.cons_val_two,det_fin_three]
  have z : A.det ≠ 0 := by rw [d]; norm_num
  have k : A*B = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [A,B,Matrix.mul_apply,Fin.sum_univ_succ]
  have v : A⁻¹ = B := by
    calc
      _ = A⁻¹ * (A*B) := by rw [k,Matrix.mul_one]
      _ = _ := by rw [← Matrix.mul_assoc,A.nonsing_inv_mul (isUnit_iff_ne_zero.mpr z),Matrix.one_mul]
  have h : (fun _ : Fin 3 => (-1:ℝ)) ≤ (fun _ => 1) := fun _ => by norm_num
  obtain ⟨w,m⟩ := inverseData z (fun _ => -1) (fun _ => 1)
  have R := linearFormula (A := A⁻¹) (f := f) (s := sym3) isCompact_Icc
    (fromBoundary isCompact_Icc.isBounded (boxNull _ _)) (by rw [w]; exact inv_ne_zero z)
    (by unfold f; fun_prop)
  change OnRegion (slabs A _ _) f ∧ RegionInt (slabs A _ _) f = _
  rw [← m]
  refine ⟨R.1,R.2.trans ?_⟩
  let c : X (Fin 3) := ![-3/2,1/2,3/2]
  have E (x : X (Fin 3)) : f (B *ᵥ x) =
      3/4*(∑ i, (x i)^2) + (∑ i, c i*x i) +
        3/2*(x 0*x 1+x 0*x 2+x 1*x 2) := by
    simp [f,B,c,mulVec,dotProduct,Fin.sum_univ_succ]; ring
  have a : (∫ x in sym3, ∑ i, (x i)^2) = 8 := by
    obtain ⟨r,e⟩ := exercise_7_2_19_b h
    rw [← bridge r,e]; norm_num [BoxVolume,p091_l17,Fin.prod_univ_succ,Fin.sum_univ_succ]
  have b : (∫ x in sym3, ∑ i, c i*x i) = 0 := by rw [linearMoment h]; simp
  have t {g : X (Fin 3) → ℝ} (u : Continuous g) : IntegrableOn g sym3 :=
    u.continuousOn.integrableOn_compact isCompact_Icc
  rw [w,d,v]
  simp_rw [E]
  rw [integral_add (t (by fun_prop)) (t (by fun_prop)),integral_add (t (by fun_prop)) (t (by fun_prop)),
    integral_const_mul,integral_const_mul,a,b,integral_add (t (by fun_prop)) (t (by fun_prop)),
    integral_add (t (by fun_prop)) (t (by fun_prop)),mixedZero 0 1 (by decide),mixedZero 0 2 (by decide),
    mixedZero 1 2 (by decide)]
  norm_num

abbrev UnitDeterminantOfPrefixMap := @p523_l46 -- 523:41-46
abbrev ExponentialUnderPrefixConstraints := @example_7_3_8 -- 523:33-524:20
abbrev QuadraticMomentInThreeObliqueStrips := @exercise_7_3_15 -- 526:9-16
end Trench.IntroductionToRealAnalysis.Chapter07
