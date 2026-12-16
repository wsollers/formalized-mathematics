import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.StripWeights

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
open Filter Topology Set
noncomputable section

open MeasureTheory Set Filter Topology
local notation "P" => (Fin 2 → ℝ)
local notation "e" i:max => (Pi.single (i : Fin 2) (1:ℝ))
local notation "D" => (fun (i : Fin 2) (f : P → ℝ) (x : P) =>
  fderiv ℝ f x (Pi.single i 1))
local notation "avg" => helper_strip_mean
local notation "den" => helper_strip_density
local notation "step" => helper_strip_transition
local notation "con" => helper_strip_constraint
variable {O : Set P} {ρ σ f g : P → ℝ} {B t ε : ℝ}

theorem helper_strip_bridge {n : ℕ} (hn : 0 < n) (bound : 0 ≤ B)
    (large : 1 + 7*B < 2*n) (w : ℕ → P → ℝ)
    (weight : ∀ i ≤ 3*n^3, den O (w i))
    (tests : ∀ i < n^3, ∀ (j : ℕ) (s b : ℝ),
      (j = 0 ∧ s = 1/(n:ℝ) ∧ b = 1) ∨ (j = 1 ∧ s = -(1/(n:ℝ)) ∧ b = 1) ∨
      (j = 2 ∧ s = 0 ∧ b = -2) →
      step O s (1/(12*(n:ℝ)^3)) (w (3*i+j)) (w (3*i+j+1)) ∧
      |(avg (w (3*i+j+1)) (D 0 f) - avg (w (3*i+j)) (D 0 f)) - b| ≤ 1/(12*(n:ℝ)^3)) :
    helper_strip_excludes O B f := by
  intro a u c ha hu hc symmH eq
  have bm (i : ℕ) (hi : i ≤ 3*n^3) : |avg (w i) (D 1 u)| ≤ B :=
    helper_weight_bound (weight i hi) (fun x hx => (hu.2 x hx).2.2)
  apply large.not_ge
  apply helper_strip_obstruction n hn (fun i => avg (w i) (D 1 u)) B bm
  intro i hi j s b H
  obtain ⟨z,r⟩ := tests i hi j s b H
  have hj : j ≤ 2 := by rcases H with h|h|h <;> omega
  have left := weight (3*i+j) (by omega)
  have right := weight (3*i+j+1) (by omega)
  let Δ := fun g => avg (w (3*i+j+1)) g - avg (w (3*i+j)) g
  refine ⟨Δ (D 0 c),Δ (D 0 a),Δ (D 1 c),Δ (D 1 a),Δ (D 0 f),?_⟩
  have v : 1/(12*(n:ℝ)^3)*B ≤ (1+B)/(12*(n:ℝ)^3) := by
    rw [div_mul_eq_mul_div,one_mul]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  refine ⟨?_,?_,?_,(z B bound a ha).trans v,(z B bound c hc).trans v,
    r.trans (div_le_div_of_nonneg_right (by linarith) (by positivity))⟩
  · have k := helper_weight_bound (g := D 0 c) left (fun x hx => (hc.2 x hx).2.1)
    have l := helper_weight_bound (g := D 0 c) right (fun x hx => (hc.2 x hx).2.1)
    unfold Δ
    rw [abs_le] at k l ⊢
    constructor <;> linarith only [k.1,k.2,l.1,l.2]
  · have l : Continuous (D 0 a) := (ha.1.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have h : Continuous (D 1 c) := (hc.1.continuous_fderiv one_ne_zero).clm_apply continuous_const
    unfold Δ
    rw [helper_weight_congr left eq,helper_weight_congr right eq,
      helper_weight_add left l h,helper_weight_add right l h]
    ring
  · have k := (z B bound u hu).trans v
    rw [symmH] at k
    exact k
noncomputable abbrev DivergenceTestFromChangingWeights := @helper_strip_bridge

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
