import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.Reorder

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
open Filter Topology Set
noncomputable section

open MeasureTheory Function
local notation "R" n:max => Fin n → ℝ
variable {k n : ℕ}
local notation "vec" i:max => (Pi.single i (1 : ℝ))
local notation "Q" => example_10_4_simplex

local notation "S" => definition_10_26_simplex
local notation "J" => definition_10_11_jacobian
local notation "F" => definition_10_11_integral
variable {p : Fin (k+1) → R n}

variable {A : (Fin k → Fin n) → (R n) → ℝ}
local notation "V" => helper_vertices

def definition_10_28 (k n : ℕ) := List (ℤˣ × (Fin (k+1) → R n))
noncomputable abbrev AffineChain := @definition_10_28

def definition_10_28_integral (C : List (ℤˣ × (Fin (k+1) → R n)))
    (A : (Fin k → Fin n) → (R n) → ℝ) :=
  (C.map fun z => ((z.1 : ℤ) : ℝ) * F A (Q k) (S z.2)).sum
noncomputable abbrev AffineChainIntegral := @definition_10_28_integral

theorem definition_10_28_add (C H : List (ℤˣ × (Fin (k+1) → R n))) :
    definition_10_28_integral (C ++ H) A =
      definition_10_28_integral C A + definition_10_28_integral H A := by
  simp [definition_10_28_integral]
noncomputable abbrev ChainConcatenation := @definition_10_28_add

theorem definition_10_28_cancel (σ : Equiv.Perm (Fin (k+1))) (h : σ.sign = -1) :
    definition_10_28_integral [(1,p),(1,p ∘ σ)] A = 0 := by
  simp [definition_10_28_integral,theorem_10_27 σ p A,h]
noncomputable abbrev OppositeOrientationCancellation := @definition_10_28_cancel

theorem definition_10_28_pointwise (p q : Fin (k+1) → R n) :
    S p + S q = S (p+q) := by
  funext x
  simp only [Pi.add_apply,helper_weights_affine,smul_add,Finset.sum_add_distrib]
noncomputable abbrev PointwiseSimplexAddition := @definition_10_28_pointwise

def definition_10_29 (p : Fin (k+2) → R n) : List (ℤˣ × (Fin (k+1) → R n)) :=
  List.ofFn fun j : Fin (k+2) => ((-1)^j.val, p ∘ j.succAbove)
noncomputable abbrev AffineBoundary := @definition_10_29

theorem definition_10_29_integral (p : Fin (k+2) → R n) :
    definition_10_28_integral (definition_10_29 p) A =
      ∑ j : Fin (k+2), (-1:ℝ)^j.val * F A (Q k) (S (p ∘ j.succAbove)) := by
  unfold definition_10_28_integral definition_10_29
  rw [List.map_ofFn,List.sum_ofFn]
  apply Finset.sum_congr rfl
  intro i _
  have h : (((-1:ℤˣ)^i.val : ℤˣ) : ℤ) = (-1:ℤ)^i.val := rfl
  simp only [comp_apply,h,Int.cast_pow,Int.cast_neg,Int.cast_one]
noncomputable abbrev AlternatingFaceIntegral := @definition_10_29_integral

theorem definition_10_29_triangle (a b c : R n) :
    definition_10_29 ![a,b,c] = [(1,![b,c]),(-1,![a,c]),(1,![a,b])] := by
  simp only [definition_10_29,List.ofFn_succ,List.ofFn_zero,Fin.val_zero,Fin.val_succ,
    List.cons.injEq,Prod.mk.injEq]
  norm_num
  <;> repeat' first | constructor | rfl | (funext i; fin_cases i <;> rfl)
noncomputable abbrev TriangleBoundary := @definition_10_29_triangle

theorem definition_10_29_faces (p : Fin (k+2) → R n) (j : Fin (k+1)) (x : R k) :
    S (p ∘ j.succ.succAbove) x =
      p 0 + ∑ i, x i • (p (j.succAbove i).succ - p 0) := by
  simp [definition_10_26_simplex,Fin.succ_succAbove_zero]
noncomputable abbrev NoninitialFace := @definition_10_29_faces

theorem definition_10_29_first (p : Fin (k+2) → R n) (x : R k) :
    S (p ∘ (0 : Fin (k+2)).succAbove) x =
      p (Fin.succ 0) + ∑ i, x i • (p i.succ.succ - p (Fin.succ 0)) := rfl
noncomputable abbrev InitialFace := @definition_10_29_first

theorem definition_10_29_cycle (a b c : R n) (A : (Fin 1 → Fin n) → (R n) → ℝ) :
    definition_10_28_integral (definition_10_29 ![a,b,c]) A =
      definition_10_28_integral [(1,![a,b]),(1,![b,c]),(1,![c,a])] A := by
  have h : ![c,a] = ![a,c] ∘ Equiv.swap (0 : Fin 2) 1 := by
    funext j; fin_cases j <;> rfl
  have eq := theorem_10_27 (Equiv.swap (0 : Fin 2) 1) ![a,c] A
  rw [← h] at eq
  rw [definition_10_29_triangle]
  simp [definition_10_28_integral,eq,Equiv.Perm.sign_swap zero_ne_one]
  <;> ring
noncomputable abbrev CyclicTriangleBoundary := @definition_10_29_cycle

theorem definition_10_28_example :
    let p : Fin 2 → R 1 := ![0,1]
    S p + S (p ∘ Equiv.swap 0 1) ≠ 0 := by
  intro p h
  have a := congrFun h 0
  have b := (definition_10_26_vertices (p ∘ Equiv.swap 0 1)).1
  rw [Pi.add_apply,(definition_10_26_vertices p).1,b] at a
  simpa [p] using congrFun a 0
noncomputable abbrev OppositeMapsNeedNotSumToZero := @definition_10_28_example

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
