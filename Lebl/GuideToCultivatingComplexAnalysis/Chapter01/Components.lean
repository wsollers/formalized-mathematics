import Lebl.GuideToCultivatingComplexAnalysis.Chapter01.Plane
import Lebl.GuideToCultivatingComplexAnalysis.Chapter01.ComplexSums
import Lebl.BasicAnalysis1.Chapter05.Averages

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter01
open Complex Set
open scoped ComplexConjugate

theorem p012_l09 {X : Type*} (f : X → ℂ) :
    f = fun x => ((f x).re : ℂ) + I * (f x).im :=
  funext fun x => (p009_l31 (f x)).symm
abbrev ComponentFunctions := @p012_l09

theorem p012_l23 {f : ℝ → ℂ} {s : Set ℝ} {t u v : ℝ}
    (du : HasDerivWithinAt (fun r => (f r).re) u s t)
    (dv : HasDerivWithinAt (fun r => (f r).im) v s t) :
    HasDerivWithinAt f ((u : ℂ) + I * v) s t := by
  rw [p012_l09 f]
  exact du.ofReal_comp.add (dv.ofReal_comp.const_mul I)
abbrev DifferentiateComponents := @p012_l23

theorem p012_l12 {f : ℂ → ℂ} {z : ℂ} {s : Set ℂ} {u v : ℝ}
    (d : ℂ) (du : HasDerivWithinAt (fun r : ℝ => (f (z + r • d)).re) u
      {r : ℝ | z + r • d ∈ s} 0)
    (dv : HasDerivWithinAt (fun r : ℝ => (f (z + r • d)).im) v
      {r : ℝ | z + r • d ∈ s} 0) :
    HasDerivWithinAt (fun r : ℝ => f (z + r • d)) ((u : ℂ) + I * v)
      {r : ℝ | z + r • d ∈ s} 0 := p012_l23 du dv
abbrev BothCoordinateDirections := @p012_l12

open Lebl.BasicAnalysis1.Chapter05

def p012_l27 (f : ℝ → ℂ) (a b : ℝ) :=
  RI (fun t => (f t).re) a b ∧ RI (fun t => (f t).im) a b
abbrev ComplexRI := p012_l27

def p012_l29 (f : ℝ → ℂ) (a b : ℝ) : ℂ :=
  area (fun t => (f t).re) a b + I * area (fun t => (f t).im) a b
abbrev ComplexIntegral := p012_l29

def p012_l41 {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    (e : Module.Basis (Fin n) ℝ E) (f : ℝ → E) (a b : ℝ) (v : E) : Prop :=
  ∀ i, Has (fun t => e.repr (f t) i) a b (e.repr v i)
abbrev VectorRiemannIntegralInBasis := @p012_l41

theorem p012_l84 {a b : ℝ} (p : Part a b) (f : ℝ → ℂ) :
    ‖(p.sum (fun _ y => (f y).re) : ℂ) + I * p.sum (fun _ y => (f y).im)‖ ≤
      p.sum (fun _ y => ‖f y‖) := by
  induction p with
  | point => simp [Part.sum]
  | @cell x y e =>
    simp only [Part.sum, ofReal_mul, ← mul_assoc, ← add_mul, p009_l31]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr e)]
  | join p q i j =>
    simp only [Part.sum, ofReal_add, mul_add]
    rw [add_add_add_comm]
    exact (norm_add_le _ _).trans (add_le_add i j)
abbrev RightTagTriangle := @p012_l84

end Lebl.GuideToCultivatingComplexAnalysis.Chapter01
