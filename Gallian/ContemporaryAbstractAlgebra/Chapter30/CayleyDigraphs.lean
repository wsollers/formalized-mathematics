import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Group.Action.End

noncomputable section
namespace Gallian.ContemporaryAbstractAlgebra.Chapter30
variable {G : Type*} [Group G] {n : ℕ}

def p513_l24 (S : Set G) (x y : G) : Prop := ∃ s ∈ S, x * s = y
abbrev CayleyArc := @p513_l24

theorem p514_l04  : (0 : ZMod 6) + 1 = 1 ∧ (1 : ZMod 6) + 1 ≠ 0 := by decide
abbrev DirectedEdgeNeedNotReverse := @p514_l04

theorem p514_l09 (S : Set G) (x y : G) (h : p513_l24 S x y) : ∃! s : G, s ∈ S ∧ x * s = y := by
  obtain ⟨s, hs, rfl⟩ := h
  exact ⟨s, ⟨hs, rfl⟩, fun _ h => mul_left_cancel h.2⟩
abbrev UniqueGeneratorLabel := @p514_l09

theorem p514_l12 (S : Set G) (x s : G) (hs : s ∈ S) (hi : s⁻¹ ∈ S) :
    p513_l24 S x (x * s) ∧ p513_l24 S (x * s) x :=
  ⟨⟨s, hs, rfl⟩, ⟨s⁻¹, hi, mul_inv_cancel_right x s⟩⟩
abbrev ReverseArc := @p514_l12

theorem example_30_1  : Function.Bijective (fun x : ZMod 6 => x + 1) ∧ addOrderOf (1 : ZMod 6) = 6 := by
  refine ⟨(Equiv.addRight (1 : ZMod 6)).bijective, ?_⟩
  simp
abbrev SixCycle := @example_30_1

def p518_l01 (S : Set G) (v : Fin n ≃ G) (s : Fin n → G) : Prop :=
  ∀ i, s i ∈ S ∧ v i * s i = v (finRotate n i)
abbrev HamiltonianCircuit := @p518_l01

def p518_l04 (S : Set G) (v : Fin (n + 1) ≃ G) : Prop :=
  ∀ i : Fin n, p513_l24 S (v i.castSucc) (v i.succ)
abbrev HamiltonianPath := @p518_l04

theorem exercise_30_11 (S : Set G) (v : Fin n ≃ G) (s : Fin n → G) (h : p518_l01 S v s)
    (i₀ : Fin n) (b : G) : ∃ w : Fin n ≃ G, w i₀ = b ∧ p518_l01 S w s := by
  let a := b * (v i₀)⁻¹
  refine ⟨v.trans (Equiv.mulLeft a), inv_mul_cancel_right b (v i₀), ?_⟩
  intro i
  refine ⟨(h i).1, ?_⟩
  change a * v i * s i = a * v (finRotate n i)
  rw [mul_assoc, (h i).2]
abbrev StartCircuitAtAnyVertex := @exercise_30_11

end Gallian.ContemporaryAbstractAlgebra.Chapter30
