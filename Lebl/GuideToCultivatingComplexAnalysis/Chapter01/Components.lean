import Lebl.GuideToCultivatingComplexAnalysis.Chapter01.Plane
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

theorem p012_l43 {g : ℝ → ℝ} {a b : ℝ} (h : RI g a b) :
    RI (fun t => |g t|) a b ∧ |area g a b| ≤ area (fun t => |g t|) a b :=
  Lebl.BasicAnalysis1.Chapter05.exercise_5_2_15 h
abbrev RealIntegralTriangle := @p012_l43

private theorem sumCells {a b : ℝ} (p : Part a b) (u v : ℝ → ℝ → ℝ) :
    p.sum (fun x y => u x y + v x y) = p.sum u + p.sum v := by
  induction p with
  | point => simp [Part.sum]
  | cell => simp [Part.sum, add_mul]
  | join p q i j => simp only [Part.sum, i, j]; ring

private theorem normRI {f : ℝ → ℂ} {a b : ℝ} (h : ComplexRI f a b) :
    RI (fun t => ‖f t‖) a b := by
  let u := fun t => (f t).re
  let v := fun t => (f t).im
  let g := fun t => ‖f t‖
  obtain ⟨M, _, hm⟩ := absoluteBound h.1.2.1
  obtain ⟨N, _, hn⟩ := absoluteBound h.2.2.1
  have bound : Bd g a b := ⟨0, M + N, fun x hx =>
    ⟨norm_nonneg _, (norm_le_abs_re_add_abs_im _).trans (add_le_add (hm x hx) (hn x hx))⟩⟩
  apply integrableOfSmallGaps bound
  intro ε he
  obtain ⟨p, i, j, k, l⟩ := simultaneous h.1.1 h.1.2.1 h.2.2.1
    (show 0 < ε/4 by positivity)
  refine ⟨p, lt_of_le_of_lt ?_ (show p.U u - p.L u + (p.U v - p.L v) < ε by
    dsimp [u, v]; linarith [h.1.2.2, h.2.2.2])⟩
  rw [(p182_l03 p (f := g)).2, (p182_l03 p (f := u)).2,
    (p182_l03 p (f := v)).2, ← sumCells]
  apply Part.mono
  apply Part.test
  intro x y hx e hy
  apply oscillation e.le (bound.sub hx hy)
  intro t ht r hr
  refine (norm_sub_norm_le (f t) (f r)).trans
    ((norm_le_abs_re_add_abs_im _).trans ?_)
  rw [sub_re, sub_im]
  have m := (h.1.2.1.sub hx hy).localBounds
  have n := (h.2.2.1.sub hx hy).localBounds
  dsimp [u, v]
  apply add_le_add
  · apply abs_le.mpr; constructor <;> linarith [(m t ht).1,(m t ht).2,(m r hr).1,(m r hr).2]
  · apply abs_le.mpr; constructor <;> linarith [(n t ht).1,(n t ht).2,(n r hr).1,(n r hr).2]

theorem proposition_1_1_4 {f : ℝ → ℂ} {a b : ℝ} (h : ComplexRI f a b) :
    RI (fun t => ‖f t‖) a b ∧ ‖ComplexIntegral f a b‖ ≤ area (fun t => ‖f t‖) a b := by
  have k := normRI h
  refine ⟨k, ?_⟩
  let z := ComplexIntegral f a b
  by_cases hz : z = 0
  · change ‖z‖ ≤ _
    rw [hz, norm_zero]
    have w := example_5_1_11 h.1.1 0
    simpa [w.2] using w.1.mono k (fun _ _ => norm_nonneg _)
  have i := h.1.scale z.re
  have j := h.2.scale z.im
  have m := Lebl.BasicAnalysis1.Chapter05.exercise_5_2_2 i.1 j.1
  have n := k.scale ‖z‖
  have g := m.1.mono n.1 (fun t _ => by
    rw [← p010_l24 z (f t)]
    exact (le_abs_self _).trans (proposition_1_1_1_i _ _))
  rw [m.2, i.2, j.2, n.2] at g
  have x : z.re = area (fun t => (f t).re) a b := by simp [z, ComplexIntegral, p012_l29]
  have y : z.im = area (fun t => (f t).im) a b := by simp [z, ComplexIntegral, p012_l29]
  rw [← x, ← y, ← normSq_apply, normSq_eq_norm_sq, sq] at g
  exact le_of_mul_le_mul_left g (norm_pos_iff.mpr hz)
abbrev ComplexIntegralTriangle := @proposition_1_1_4

theorem exercise_1_1_4 {f : ℝ → ℂ} {a b : ℝ} (h : ComplexRI f a b) :
    RI (fun t => ‖f t‖) a b ∧ ‖ComplexIntegral f a b‖ ≤ area (fun t => ‖f t‖) a b :=
  proposition_1_1_4 h
abbrev EstimateIntegratedComponents := @exercise_1_1_4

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
