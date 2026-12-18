import Lebl.TastyBitsOfSeveralComplexVariables.Chapter04.Forms
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
import Mathlib.Tactic.Module

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter04
open Chapter01 Complex
variable {n : ℕ}

-- A pair gives the complex coefficients against the real coordinate
-- differentials dx and dy. Words need not already be in sorted order.
abbrev Covector (n : ℕ) := Space n × Space n
abbrev Wedge (n : ℕ) := ExteriorAlgebra ℂ (Covector n)

def word (L : List (Covector n)) : Wedge n := (L.map (ExteriorAlgebra.ι ℂ)).prod

lemma pass_word (L : List (Covector n)) (v : Covector n) :
    ExteriorAlgebra.ι ℂ v * word L = (-1:ℂ)^L.length • (word L * ExteriorAlgebra.ι ℂ v) := by
  induction L with
  | nil => simp [word]
  | cons u L ih =>
    have e : ExteriorAlgebra.ι ℂ v * ExteriorAlgebra.ι ℂ u =
        -(ExteriorAlgebra.ι ℂ u * ExteriorAlgebra.ι ℂ v) :=
      eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap v u)
    rw [show word (u :: L) = ExteriorAlgebra.ι ℂ u * word L by simp [word],
      ← mul_assoc,e,neg_mul,mul_assoc,ih,mul_smul_comm,List.length_cons,pow_succ,mul_assoc]
    module

def realSymbol (f : Space n → ℂ) (x : Space n) : Wedge n :=
  ∑ i : Fin n, ((fderiv ℝ f x (axis i 1)) •
    ExteriorAlgebra.ι ℂ ((Pi.single i 1,0) : Covector n) +
    (fderiv ℝ f x (axis i I)) • ExteriorAlgebra.ι ℂ ((0,Pi.single i 1) : Covector n))

def partSymbol (ε : ℂ) (f : Space n → ℂ) (x : Space n) : Wedge n :=
  ∑ i : Fin n, barred (axis i 1) (axis i ε) f x •
    ExteriorAlgebra.ι ℂ ((Pi.single i 1,(-ε) • Pi.single i 1) : Covector n)

lemma split_symbol (f : Space n → ℂ) (x : Space n) :
    realSymbol f x = partSymbol (-I) f x + partSymbol I f x := by
  unfold realSymbol partSymbol
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  let X : Covector n := (Pi.single i 1,0)
  let Y : Covector n := (0,Pi.single i 1)
  have e (c : ℂ) : ((Pi.single i 1,c • Pi.single i 1) : Covector n) = X + c • Y := by
    simp [X,Y,Prod.smul_mk]
  rw [e,e,map_add,map_add,map_smul,map_smul]
  change _ • ExteriorAlgebra.ι ℂ X + _ • ExteriorAlgebra.ι ℂ Y = _
  simp only [barred,map_neg,neg_neg]
  match_scalars <;> first | ring | linear_combination (fderiv ℝ f x (axis i I)) * I_sq

structure Term (n : ℕ) where
  coeff : Space n → ℂ
  factors : List (Covector n)

def termProduct (a b : Term n) : Term n :=
  ⟨fun x => a.coeff x * b.coeff x,a.factors ++ b.factors⟩
def termValue (a : Term n) (x : Space n) : Wedge n := a.coeff x • word a.factors
def termDiff (ε : ℂ) (a : Term n) (x : Space n) : Wedge n :=
  partSymbol ε a.coeff x * word a.factors

lemma term_rule (ε : ℂ) (a b : Term n) (x : Space n)
    (d : DifferentiableAt ℝ a.coeff x) (h : DifferentiableAt ℝ b.coeff x) :
    termDiff ε (termProduct a b) x =
      termDiff ε a x * termValue b x +
      (-1:ℂ)^a.factors.length • (termValue a x * termDiff ε b x) := by
  have p (i : Fin n) : barred (axis i 1) (axis i ε) (termProduct a b).coeff x =
      b.coeff x * barred (axis i 1) (axis i ε) a.coeff x +
      a.coeff x * barred (axis i 1) (axis i ε) b.coeff x := by
    simp [termProduct,barred,fderiv_mul d h]; ring
  have m : word (termProduct a b).factors = word a.factors * word b.factors := by
    simp [word,termProduct]
  unfold termDiff termValue partSymbol
  rw [m]
  simp only [p,Finset.sum_mul,Finset.mul_sum,Finset.smul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [smul_mul_assoc,mul_smul_comm,← mul_assoc]
  rw [pass_word]
  module

theorem exercise_4_4_1 {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    (a : ι → Term n) (b : κ → Term n) (p q : ℕ) (x : Space n)
    (r : ∀ i ∈ s, (a i).factors.length = p+q)
    (d : ∀ i ∈ s, DifferentiableAt ℝ (a i).coeff x)
    (h : ∀ j ∈ t, DifferentiableAt ℝ (b j).coeff x) :
    (∑ i ∈ s, realSymbol (a i).coeff x * word (a i).factors) =
      (∑ i ∈ s, termDiff (-I) (a i) x) + (∑ i ∈ s, termDiff I (a i) x) ∧
    ∀ ε ∈ ({-I,I} : Set ℂ), (∑ i ∈ s, ∑ j ∈ t, termDiff ε (termProduct (a i) (b j)) x) =
      (∑ i ∈ s, termDiff ε (a i) x) * (∑ j ∈ t, termValue (b j) x) +
      (-1:ℂ)^(p+q) • ((∑ i ∈ s, termValue (a i) x) * (∑ j ∈ t, termDiff ε (b j) x)) := by
  constructor
  · simp only [split_symbol,add_mul,Finset.sum_add_distrib,termDiff]
  intro ε _
  rw [Finset.sum_mul,Finset.sum_mul,Finset.smul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mul_sum,Finset.mul_sum,Finset.smul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j hj => by
    rw [term_rule ε _ _ x (d i hi) (h j hj),r i hi]
abbrev ExteriorSplitAndGradedProducts := @exercise_4_4_1

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter04
