import Laures.ABasicCourseInTopology.Chapter01.Metrics
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Tactic.FinCases

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter01
open Equiv

variable {n : ℕ}

def adjacent (i : Fin n) : Perm (Fin (n+1)) := swap i.castSucc i.succ

def actionOf (w : List (Fin n)) := (w.map adjacent).prod

theorem p017_l05 (σ : Perm (Fin (n+1))) : ∃ w : List (Fin n), actionOf w = σ := by
  have h : σ ∈ Submonoid.closure (Set.range (@adjacent n)) := by
    rw [show Submonoid.closure (Set.range (@adjacent n)) = ⊤ from
      Perm.mclosure_swap_castSucc_succ n]
    trivial
  induction h using Submonoid.closure_induction with
  | mem x hx => obtain ⟨i, rfl⟩ := hx; exact ⟨[i], by simp [actionOf]⟩
  | one => exact ⟨[], rfl⟩
  | mul x y _ _ hx hy =>
    obtain ⟨v, rfl⟩ := hx
    obtain ⟨w, rfl⟩ := hy
    exact ⟨v ++ w, by simp [actionOf]⟩
abbrev AdjacentGeneration := @p017_l05

theorem p017_l08 (i : Fin n) (w : List (Fin n)) :
    i :: i :: w ≠ w ∧ actionOf (i :: i :: w) = actionOf w := by
  constructor
  · intro h
    have := congrArg List.length h
    simp only [List.length_cons] at this
    omega
  · simp [actionOf, adjacent, ← mul_assoc]
abbrev RedundantAdjacentPair := @p017_l08

private theorem lengthsExist (σ : Perm (Fin (n+1))) :
    ∃ k : ℕ, ∃ w : List (Fin n), w.length = k ∧ actionOf w = σ := by
  obtain ⟨w, hw⟩ := p017_l05 σ
  exact ⟨w.length, w, rfl, hw⟩

open Classical in
def p017_l09 (σ : Perm (Fin (n+1))) := Nat.find (lengthsExist σ)
abbrev AdjacentLength := @p017_l09

private theorem shortest (σ : Perm (Fin (n+1))) :
    ∃ w : List (Fin n), w.length = p017_l09 σ ∧ actionOf w = σ := by
  classical
  exact Nat.find_spec (lengthsExist σ)

private theorem length_le (w : List (Fin n)) : p017_l09 (actionOf w) ≤ w.length := by
  classical
  exact Nat.find_min' (lengthsExist _) ⟨w, rfl, rfl⟩

private theorem inverse_le (σ : Perm (Fin (n+1))) : p017_l09 σ⁻¹ ≤ p017_l09 σ := by
  obtain ⟨w, hw, rfl⟩ := shortest σ
  have he : (actionOf w)⁻¹ = actionOf w.reverse := by
    simp [actionOf, List.prod_inv_reverse, List.map_reverse, Function.comp_def, adjacent]
    rfl
  rw [he, ← hw]
  simpa using length_le w.reverse

private theorem length_metric {G : Type*} [Group G] (L : G → ℕ)
    (hz : ∀ a, L a = 0 ↔ a = 1) (hi : ∀ a, L a⁻¹ = L a)
    (hm : ∀ a b, L (a*b) ≤ L a + L b) :
    definition_1_1_1 (fun a b => (L (a⁻¹*b) : ℝ)) := by
  refine ⟨fun _ _ => Nat.cast_nonneg _, fun a b => ?_, fun a b => ?_, fun a b c => ?_⟩
  · simp only [Nat.cast_eq_zero, hz, inv_mul_eq_one]
  · simpa using congrArg (Nat.cast : ℕ → ℝ) (hi (b⁻¹*a))
  · have h : L (a⁻¹*c) ≤ L (a⁻¹*b) + L (b⁻¹*c) := by
      simpa [mul_assoc] using hm (a⁻¹*b) (b⁻¹*c)
    simpa only [Nat.cast_add] using (Nat.cast_le (α := ℝ)).mpr h

theorem exercise_1_1_5_metric (n : ℕ) :
    definition_1_1_1 (fun a b : Perm (Fin (n+1)) => (p017_l09 (a⁻¹*b) : ℝ)) := by
  apply length_metric (@p017_l09 n)
  · intro σ
    constructor
    · intro h
      obtain ⟨w, hw, rfl⟩ := shortest σ
      have := List.length_eq_zero_iff.mp (hw.trans h)
      subst w; rfl
    · rintro rfl
      exact Nat.eq_zero_of_le_zero (length_le ([] : List (Fin n)))
  · intro σ
    exact le_antisymm (inverse_le σ) (by simpa using inverse_le σ⁻¹)
  · intro a b
    obtain ⟨v, hv, rfl⟩ := shortest a
    obtain ⟨w, hw, rfl⟩ := shortest b
    have he : actionOf (v ++ w) = actionOf v * actionOf w := by simp [actionOf]
    simpa only [he, List.length_append, hv, hw] using length_le (v ++ w)
abbrev AdjacentWordMetric := exercise_1_1_5_metric

def table (a b : Perm (Fin 3)) : Prop :=
  b = 1 ∨ b = adjacent (0 : Fin 2) ∨ b = adjacent (1 : Fin 2) ∨
  b = adjacent (0 : Fin 2) * adjacent (1 : Fin 2) ∨
  b = adjacent (1 : Fin 2) * adjacent (0 : Fin 2) ∨ b = a

private theorem s3Lengths (w : List (Fin 2)) (h : w.length ≤ 3)
    (h1 : 1 ≤ w.length → actionOf w ≠ 1)
    (h2 : 2 ≤ w.length → ∀ i : Fin 2, actionOf w ≠ adjacent i)
    (h3 : 3 ≤ w.length → ∀ i j : Fin 2, actionOf w ≠ adjacent i * adjacent j) :
    p017_l09 (actionOf w) = w.length := by
  apply le_antisymm (length_le w)
  obtain ⟨v, hv, he⟩ := shortest (actionOf w)
  rw [← hv]
  by_contra! hc
  match v with
  | [] => exact h1 hc he.symm
  | [i] => exact h2 hc i (by simpa [actionOf] using he.symm)
  | [i,j] => exact h3 hc i j (by simpa [actionOf] using he.symm)
  | _ :: _ :: _ :: _ => simp only [List.length_cons] at hc; omega

theorem exercise_1_1_5_table :
    let a := adjacent (0 : Fin 2)
    let b := adjacent (1 : Fin 2)
    (∀ σ, table (a*b*a) σ) ∧ p017_l09 (1 : Perm (Fin 3)) = 0 ∧
      p017_l09 a = 1 ∧ p017_l09 b = 1 ∧ p017_l09 (a*b) = 2 ∧
      p017_l09 (b*a) = 2 ∧ p017_l09 (a*b*a) = 3 := by
  dsimp only
  have cover (w : List (Fin 2)) :
      table (adjacent (0 : Fin 2) * adjacent (1 : Fin 2) * adjacent (0 : Fin 2))
        (actionOf w) := by
    induction w with
    | nil => exact Or.inl rfl
    | cons i w ih =>
      rw [show actionOf (i :: w) = adjacent i * actionOf w by simp [actionOf]]
      rcases ih with h | h | h | h | h | h <;> rw [h] <;> fin_cases i <;>
        unfold table <;> decide
  refine ⟨fun σ => by obtain ⟨w, rfl⟩ := p017_l05 σ; exact cover w, ?_⟩
  have e (w : List (Fin 2)) := s3Lengths w
  have h0 := e [] (by decide) (by decide) (by decide) (by decide)
  have h1 := e [0] (by decide) (by decide) (by decide) (by decide)
  have h2 := e [1] (by decide) (by decide) (by decide) (by decide)
  have h3 := e [0,1] (by decide) (by decide) (by decide) (by decide)
  have h4 := e [1,0] (by decide) (by decide) (by decide) (by decide)
  have h5 := e [0,1,0] (by decide) (by decide) (by decide) (by decide)
  simp [actionOf, mul_assoc] at h0 h1 h2 h3 h4 h5
  rw [mul_assoc]
  exact ⟨h0,h1,h2,h3,h4,h5⟩
abbrev ThreeLetterLengths := exercise_1_1_5_table

abbrev exercise_1_1_6_count (σ : Perm (Fin n)) := σ.support.card
abbrev MovedPoints := @exercise_1_1_6_count

theorem exercise_1_1_6 (n : ℕ) :
    definition_1_1_1 (fun a b : Perm (Fin n) => (exercise_1_1_6_count (a⁻¹*b) : ℝ)) := by
  apply length_metric (@exercise_1_1_6_count n)
  · intro σ; simp [exercise_1_1_6_count, Perm.support_eq_empty_iff]
  · intro σ; rw [exercise_1_1_6_count, Perm.support_inv]
  · intro a b
    exact (Finset.card_le_card (Perm.support_mul_le a b)).trans (Finset.card_union_le _ _)
abbrev MovedPointDistance := exercise_1_1_6

end Laures.ABasicCourseInTopology.Chapter01
