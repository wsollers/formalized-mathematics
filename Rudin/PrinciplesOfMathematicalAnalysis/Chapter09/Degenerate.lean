import Rudin.PrinciplesOfMathematicalAnalysis.Chapter09.TaylorSegment
import Mathlib.Analysis.Calculus.FDeriv.Pow

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter09
open Filter Topology Set
noncomputable section

open Module Metric
local notation "E" n:max => EuclideanSpace ℝ (Fin n)
variable {n m k : ℕ}

local notation "vec" i:max => EuclideanSpace.single i (1:ℝ)

open Asymptotics
variable {s : Set (E n)} {g : E n → ℝ} {x : E n}

local notation "D" => exercise_9_29_partial
local notation "P" => exercise_9_29_iterated

def exercise_9_31_family (i j : Fin n) (c : ℝ) (p : E n) := p i ^ 2 + c * p j ^ 4
noncomputable abbrev DegenerateQuartics := @exercise_9_31_family
local notation "Q" => exercise_9_31_family

theorem exercise_9_31_smooth (i j : Fin n) (c : ℝ) : ContDiff ℝ 3 (Q i j c) := by
  unfold exercise_9_31_family
  fun_prop
noncomputable abbrev SmoothQuartics := @exercise_9_31_smooth

theorem exercise_9_31_first (i j : Fin n) (c : ℝ) (p v : E n) :
    HasLineDerivAt ℝ (Q i j c) (2*p i*v i + c*(4*p j^3*v j)) p v := by
  let L : Fin n → E n →L[ℝ] ℝ := fun k => PiLp.proj 2 (fun _ : Fin n => ℝ) k
  have h := (((L i).hasFDerivAt (x := p)).pow 2).add
    ((((L j).hasFDerivAt (x := p)).pow 4).const_mul c)
  simpa [L,exercise_9_31_family,nsmul_eq_mul] using! h.hasLineDerivAt v
noncomputable abbrev QuarticDirectional := @exercise_9_31_first

theorem exercise_9_31_stationary (i j : Fin n) (c : ℝ) :
    fderiv ℝ (Q i j c) 0 = 0 := by
  have d := ((exercise_9_31_smooth i j c).differentiable (by norm_num) 0).hasFDerivAt
  apply ContinuousLinearMap.ext
  intro v
  simpa using (d.hasLineDerivAt v).unique (exercise_9_31_first i j c 0 v)
noncomputable abbrev ZeroQuarticGradient := @exercise_9_31_stationary

theorem exercise_9_31_second (i j : Fin n) (c : ℝ) (v w : E n) :
    lineDeriv ℝ (fun p => lineDeriv ℝ (Q i j c) p v) 0 w = 2*w i*v i := by
  simp only [fun p => (exercise_9_31_first i j c p v).lineDeriv]
  let L : Fin n → E n →L[ℝ] ℝ := fun k => PiLp.proj 2 (fun _ : Fin n => ℝ) k
  have h := ((((L i).hasFDerivAt (x := 0)).const_mul 2).mul_const (v i)).add
    (((((L j).hasFDerivAt (x := 0)).pow 3).const_mul 4).mul_const (v j) |>.const_mul c)
  simpa [L,mul_assoc,mul_comm,mul_left_comm] using! (h.hasLineDerivAt w).lineDeriv
noncomputable abbrev CommonQuarticHessian := @exercise_9_31_second

theorem exercise_9_31_polynomial (i j : Fin n) (c : ℝ) (v : E n) :
    exercise_9_30_polynomial 2 (Q i j c) 0 v = v i ^ 2 := by
  have H (k : ℕ) (h : k ≤ 3) :
      exercise_9_30_sum k (Q i j c) 0 v = iteratedDeriv k (fun t : ℝ =>
        (t*v i)^2+c*(t*v j)^4) 0 := by
    have L := exercise_9_30 (g := Q i j c) (a := (0:E n)) (v := v) (t := 0)
      (k := k) isOpen_univ (mem_univ _) ((exercise_9_31_smooth i j c).contDiffOn.of_le
        (by exact_mod_cast h))
    simpa [exercise_9_31_family] using L.symm
  have d (t : ℝ) : deriv (fun u => (u*v i)^2+c*(u*v j)^4) t =
      2*(t*v i)*v i+c*(4*(t*v j)^3*v j) := by
    simpa using! ((((hasDerivAt_id' t).mul_const (v i)).pow 2).add
      ((((hasDerivAt_id' t).mul_const (v j)).pow 4).const_mul c)).deriv
  have e : deriv (fun t => 2*(t*v i)*v i+c*(4*(t*v j)^3*v j)) 0 = 2*v i*v i := by
    have l := hasDerivAt_id' (0:ℝ)
    simpa [mul_assoc] using! ((((l.mul_const (v i)).const_mul 2).mul_const (v i)).add
      (((((l.mul_const (v j)).pow 3).const_mul 4).mul_const (v j)).const_mul c)).deriv
  unfold exercise_9_30_polynomial
  rw [Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_one,H 0 (by decide),
    H 1 (by decide),H 2 (by decide)]
  norm_num [iteratedDeriv_succ, funext d,e,Nat.factorial]
  <;> ring
noncomputable abbrev CommonQuadraticPolynomial := @exercise_9_31_polynomial

theorem exercise_9_31 (i j : Fin n) (h : i ≠ j) :
    IsLocalMin (Q i j 1) 0 ∧ ¬ IsLocalExtr (Q i j (-1)) 0 ∧
    D i (D i (Q i j 1)) 0 = 2 ∧ D i (D i (Q i j (-1))) 0 = 2 ∧
    exercise_9_30_polynomial 2 (Q i j 1) 0 = exercise_9_30_polynomial 2 (Q i j (-1)) 0 := by
  have H (k : Fin n) : Tendsto (fun t : ℝ => t • (vec k)) (𝓝[≠] 0) (𝓝 (0:E n)) := by
    have C : Continuous (fun t : ℝ => t • (vec k)) := by fun_prop
    simpa using (C.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {(0:ℝ)}ᶜ))
  have Z : ∀ᶠ t : ℝ in 𝓝[≠] 0, t ≠ 0 := self_mem_nhdsWithin
  have A (c : ℝ) : D i (D i (Q i j c)) 0 = 2 := by
    simpa [exercise_9_29_partial] using! exercise_9_31_second i j c (vec i) (vec i)
  refine ⟨?_,?_,A _,A _,funext fun v => by rw [exercise_9_31_polynomial,exercise_9_31_polynomial]⟩
  · filter_upwards with p
    change Q i j 1 0 ≤ Q i j 1 p
    simp [exercise_9_31_family]
    positivity
  rintro (l|l)
  · obtain ⟨t,ht,p⟩ := (Z.and ((H j).eventually l)).exists
    change Q i j (-1) 0 ≤ Q i j (-1) (t • vec j) at p
    simp [exercise_9_31_family,PiLp.single_apply,h,h.symm] at p
    nlinarith [show 0 < t^4 by positivity]
  obtain ⟨t,ht,p⟩ := (Z.and ((H i).eventually l)).exists
  change Q i j (-1) (t • vec i) ≤ Q i j (-1) 0 at p
  simp [exercise_9_31_family,PiLp.single_apply,h,h.symm] at p
  nlinarith [sq_pos_of_ne_zero ht]
noncomputable abbrev QuadraticClassification := @exercise_9_31

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter09
