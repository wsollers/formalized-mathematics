import Lebl.TastyBitsOfSeveralComplexVariables.Chapter01.Coordinates
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Matrix.Permutation

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter01
open Complex Set
open scoped ComplexConjugate
variable {n : ℕ}

theorem p016_l11 (i j : Fin n) :
    (LinearMap.proj i : (Fin n → ℝ) →ₗ[ℝ] ℝ) (Pi.single j 1) =
      if i = j then 1 else 0 := by simp [Pi.single_apply]
abbrev RealDualPairing := @p016_l11

-- The two summands of a complexified tangent vector are the coefficients
-- of the real coordinate fields, now allowed to be complex.
def p016_l27 (i : Fin n) (v : Space n × Space n) : ℂ × ℂ :=
  (v.1 i + I * v.2 i, v.1 i - I * v.2 i)
abbrev CoordinateForms := @p016_l27

def p016_l29 (i j : Fin n) : ℂ := if i = j then 1 else 0
abbrev Kronecker := @p016_l29

theorem p016_l33 (i j : Fin n) :
    let x := fun k => p016_l29 k j / 2
    let y := fun k => I * p016_l29 k j / 2
    p016_l27 i (x,-y) = (p016_l29 i j,0) ∧
      p016_l27 i (x,y) = (0,p016_l29 i j) := by
  dsimp [p016_l27]
  constructor <;> ext1 <;> dsimp <;>
    simp only [mul_neg, ← mul_div_assoc, ← mul_assoc, I_mul_I] <;> ring
abbrev WirtingerDualPairing := @p016_l33

def p016_l55 (α β : Space n → Space n) (z : Space n) (v : Space n × Space n) : ℂ :=
  ∑ i, (α z i * (p016_l27 i v).1 + β z i * (p016_l27 i v).2)
abbrev ComplexOneForm := @p016_l55

def p016_l60 {V : Type*} [AddCommGroup V] [Module ℝ V] (ω η : V →ₗ[ℝ] ℂ) (u v : V) :
    ℂ := ω u * η v - ω v * η u
abbrev WedgePair := @p016_l60

theorem p016_l64 {V : Type*} [AddCommGroup V] [Module ℝ V] (ω η : V →ₗ[ℝ] ℂ) (u v : V) :
    p016_l60 ω η u v = -p016_l60 η ω u v := by unfold p016_l60; ring
abbrev WedgeAnticommutative := @p016_l64

def p016_l67 (z : Space n) : ((Fin n → ℝ) × (Fin n → ℝ)) × (Fin n → ℝ × ℝ) :=
  ((fun i => (z i).re, fun i => (z i).im), fun i => ((z i).re, (z i).im))
abbrev BlockAndInterleaved := @p016_l67

-- Positions are zero-based: real entries move to even slots, imaginary
-- entries to odd slots. The real entry i crosses exactly i imaginary entries.
private def interleave (n : ℕ) : Equiv.Perm (Fin (n+n)) :=
  let f : Fin (n+n) → Fin (n+n) := fun i =>
    ⟨if i.val < n then 2*i.val else 2*(i.val-n)+1, by split <;> omega⟩
  Equiv.ofBijective f (Finite.injective_iff_bijective.mp (by
    intro i j h
    have e := congrArg Fin.val h
    simp only [f] at e
    apply Fin.ext
    split_ifs at e <;> omega))

theorem p016_l71 (n : ℕ) :
    ((interleave n).permMatrix ℝ).det = (-1 : ℝ) ^ (n*(n-1)/2) := by
  let σ := interleave n
  let s (i : Fin (n+n)) := ∏ j ∈ Finset.Ioi i, (if σ i < σ j then 1 else (-1 : ℤˣ))
  have cast (i : Fin n) : (i.castAdd n).val = i.val := rfl
  have add (i : Fin n) : (Fin.natAdd n i).val = n+i.val := rfl
  have val (i) : (σ i).val = if i.val < n then 2*i.val else 2*(i.val-n)+1 := rfl
  have left (i : Fin n) : s (i.castAdd n) = (-1 : ℤˣ)^i.val := by
    unfold s
    rw [← Fintype.prod_ite_mem, Fin.prod_univ_add]
    have h₁ (j : Fin n) :
        (if j.castAdd n ∈ Finset.Ioi (i.castAdd n) then
          (if σ (i.castAdd n) < σ (j.castAdd n) then 1 else (-1 : ℤˣ)) else 1) = 1 := by
      simp only [Finset.mem_Ioi,Fin.lt_def,val,cast]
      split_ifs <;> first | rfl | omega
    have h₂ (j : Fin n) :
        (if Fin.natAdd n j ∈ Finset.Ioi (i.castAdd n) then
          (if σ (i.castAdd n) < σ (Fin.natAdd n j) then 1 else (-1 : ℤˣ)) else 1) =
        (if j ∈ Finset.Iio i then -1 else 1) := by
      simp only [Finset.mem_Ioi,Finset.mem_Iio,Fin.lt_def,val,cast,add]
      split_ifs <;> first | rfl | omega
    simp_rw [h₁,h₂]
    rw [Fintype.prod_ite_mem]
    simp; rfl
  have right (i : Fin n) : s (Fin.natAdd n i) = 1 := by
    apply Finset.prod_eq_one
    intro j hj
    apply if_pos
    simp only [Finset.mem_Ioi,Fin.lt_def,val,add] at hj ⊢
    split_ifs <;> omega
  have h : σ.sign = (-1 : ℤˣ) ^ (n*(n-1)/2) := by
    rw [Equiv.Perm.sign_eq_prod_prod_Ioi]
    change (∏ i, s i) = _
    rw [Fin.prod_univ_add]
    simp_rw [left,right]
    rw [Finset.prod_const_one,mul_one]
    refine (Finset.prod_pow_eq_pow_sum Finset.univ (fun i : Fin n => i.val) (-1 : ℤˣ)).trans ?_
    exact congrArg ((-1 : ℤˣ) ^ ·) ((Fin.sum_univ_eq_sum_range (fun i => i) n).trans (Finset.sum_range_id n))
  rw [Matrix.det_permutation, h]
  norm_cast
abbrev InterleavingDeterminant := p016_l71

def p018_l76 (v : Fin n → Space n) : ℂ :=
  Matrix.det (Matrix.of fun i j => v j i)
abbrev HolomorphicVolumeForm := @p018_l76

def p018_l15 (a b c : Space n) := convexHull ℝ ({a,b,c} : Set (Space n))
abbrev Triangle := @p018_l15

def p018_l17 (a b c : Space n) : Prop := ∃ t : ℂ, t • (b-a) = c-a
abbrev TriangleInLine := @p018_l17

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter01
