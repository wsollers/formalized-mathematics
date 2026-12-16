import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.Exact
import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.Vertical

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
open Filter Topology Set
noncomputable section

open Function MeasureTheory
local notation "R" n:max => Fin n → ℝ
local notation "vec" i:max => (Pi.single i (1 : ℝ))
local notation "d" => definition_10_18
variable {k n : ℕ} {E : Set (R n)}
variable {A : (Fin k → Fin n) → (R n) → ℝ}

def theorem_10_39_filtration (E : Set (R n)) (p : ℕ) (A : (Fin k → Fin n) → (R n) → ℝ) :=
  (∀ I, ContDiffOn ℝ 1 (A I) E) ∧
  ∀ I, (∃ x ∈ E, definition_10_14_standard A I x ≠ 0) → ∀ i, (I i).val < p
noncomputable abbrev InitialCoordinateForms := @theorem_10_39_filtration

def helper_minor (I : Fin k → Fin n) (W : Fin k → R n) :=
  (Matrix.of fun i j => W j (I i)).det
noncomputable abbrev DirectionMinor := @helper_minor

def helper_value (A : (Fin k → Fin n) → (R n) → ℝ) (x : R n) (W : Fin k → R n) :=
  ∑ I, A I x * helper_minor I W
noncomputable abbrev FormEvaluation := @helper_value

local notation "M" => helper_minor
local notation "valf" => helper_value

theorem helper_value_zero (o : IsOpen E) (a : ∀ I, ContinuousOn (A I) E)
    (h : definition_10_13 E A 0) {x : R n} (hx : x ∈ E) (W : Fin k → R n) :
    valf A x W = 0 := by
  let L : (R k) →L[ℝ] (R n) :=
    ∑ i, (ContinuousLinearMap.proj i).smulRight (W i)
  have l (j : Fin k) : L (vec j) = W j := by
    simp [L,Pi.single_apply]
  have z := helper_density_detect o a (fun Φ s => definition_10_13_zero.mp h _ _ (.inr rfl)
    s.2.1 (fun y hy => (s.2.2 y hy).of_le (by decide))) L hx
  simpa only [helper_density,definition_10_11_matrix _ L.hasFDerivAt.differentiableAt,
    L.hasFDerivAt.fderiv,l,helper_value,helper_minor] using z
noncomputable abbrev ZeroFormEvaluation := @helper_value_zero

theorem helper_value_eq {B : (Fin k → Fin n) → (R n) → ℝ}
    (h : ∀ x ∈ E, ∀ W, valf A x W = valf B x W) : definition_10_13 E A B := by
  intro D Φ u m c
  apply setIntegral_congr_fun (definition_10_10_compact u).measurableSet
  intro y hy
  simp only [definition_10_11_matrix _ ((c y hy).differentiableAt one_ne_zero)]
  exact h _ (m hy) (fun j => fderiv ℝ Φ y (vec j))
noncomputable abbrev EvaluationDeterminesForm := @helper_value_eq

theorem helper_minor_first (i : Fin n) (I : Fin k → Fin n) (W : Fin (k+1) → R n) :
    M (Fin.cons i I) W =
      ∑ j, (-1:ℝ)^j.val * W j i * M I (W ∘ j.succAbove) := by
  unfold helper_minor
  rw [Matrix.det_succ_row_zero]
  rfl
noncomputable abbrev CoordinateRowExpansion := @helper_minor_first

theorem helper_minor_column (I : Fin (k+1) → Fin n) (w : R n) (W : Fin k → R n) :
    M I (Fin.cons w W) =
      ∑ i, (-1:ℝ)^i.val * w (I i) * M (I ∘ i.succAbove) W := by
  unfold helper_minor
  rw [Matrix.det_succ_column_zero]
  rfl
noncomputable abbrev DirectionColumnExpansion := @helper_minor_column

theorem helper_minor_replace (I : Fin (k+1) → Fin n) (W : Fin (k+1) → R n) (j : Fin (k+1)) :
    (-1:ℝ)^j.val * M I (Fin.cons (W j) (W ∘ j.succAbove)) = M I W := by
  rw [helper_minor_column,Finset.mul_sum]
  conv_rhs => unfold helper_minor; rw [Matrix.det_succ_column _ j]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Matrix.of_apply,pow_add]
  change _ = (-1:ℝ)^i.val * (-1:ℝ)^j.val * W j (I i) * M (I ∘ i.succAbove) (W ∘ j.succAbove)
  ring
noncomputable abbrev DirectionReinsertion := @helper_minor_replace

theorem helper_value_d (x : R n) (W : Fin (k+1) → R n) :
    valf (d A) x W =
      ∑ j, (-1:ℝ)^j.val * ∑ I, fderiv ℝ (A I) x (W j) * M I (W ∘ j.succAbove) := by
  have q (w : R n) : ∑ i, w i • (vec i : R n) = w := by
    funext i
    simp [Finset.sum_apply,Pi.single_apply]
  unfold helper_value
  rw [← Equiv.sum_comp (Fin.consEquiv (n := k) (fun _ => Fin n)),Fintype.sum_prod_type]
  change (∑ i, ∑ I, d A (Fin.cons i I) x * M (Fin.cons i I) W) = _
  simp only [definition_10_18,comp_def,Fin.cons_succ,Fin.cons_zero,helper_minor_first,
    Finset.mul_sum]
  conv_lhs =>
    arg 2; ext i; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun I _ => ?_
  conv_rhs =>
    arg 2; arg 1; rw [← q (W j)]
  simp only [map_sum,map_smul,smul_eq_mul,Finset.sum_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring
noncomputable abbrev ExteriorDerivativeEvaluation := @helper_value_d

theorem helper_closed_value {B : (Fin (k+1) → Fin n) → (R n) → ℝ}
    (h : definition_10_34_closed E B) {x : R n} (hx : x ∈ E)
    (r : R n) (W : Fin (k+1) → R n) :
    (∑ j, (-1:ℝ)^j.val * ∑ I, fderiv ℝ (B I) x (W j) * M I (Fin.cons r (W ∘ j.succAbove))) =
      ∑ I, fderiv ℝ (B I) x r * M I W := by
  have z := helper_value_zero h.1 (definition_10_18_continuous h.1 h.2.1) h.2.2 hx (Fin.cons r W)
  have a (j : Fin (k+1)) : (Fin.cons r W : Fin (k+2) → R n) ∘ j.succ.succAbove =
      Fin.cons r (W ∘ j.succAbove) := by
    funext i
    cases i using Fin.cases <;> simp [Fin.succ_succAbove_succ]
  rw [helper_value_d,Fin.sum_univ_succ] at z
  simp only [Fin.val_zero,Fin.val_succ,Fin.cons_zero,Fin.cons_succ,pow_zero,one_mul,pow_succ,
    mul_neg,mul_one,neg_mul,Finset.sum_neg_distrib,a,Fin.succAbove_zero] at z
  rw [show (Fin.cons r W : Fin (k+2) → R n) ∘ Fin.succ = W by funext i; simp,← sub_eq_add_neg] at z
  exact (sub_eq_zero.mp z).symm
noncomputable abbrev ClosedRadialIdentity := @helper_closed_value

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
