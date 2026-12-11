import Kaplansky.SetTheoryAndMetricSpaces.Section1_4.Composition
import Mathlib.Data.PNat.Basic
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

set_option autoImplicit false
namespace Kaplansky.SetTheoryAndMetricSpaces.Section1_4

theorem exercise_5 :
    let f : ℕ+ → ℕ+ := fun x => x ^ 2
    let g : ℕ+ → ℕ+ := fun x => x + 1
    (∀ x, (g ∘ f) x = x ^ 2 + 1) ∧
    (∀ x, (f ∘ g) x = (x + 1) ^ 2) ∧
    (∀ x, (g * f) x = (x + 1) * x ^ 2) ∧
    g ∘ f ≠ f ∘ g ∧ g ∘ f ≠ g * f ∧ f ∘ g ≠ g * f := by
  dsimp
  refine ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, ?_, ?_, ?_⟩
  · intro h
    have hh := congrArg PNat.val (congrFun h 1)
    norm_num at hh
  · intro h
    have hh := congrArg PNat.val (congrFun h 2)
    norm_num at hh
  · intro h
    have hh := congrArg PNat.val (congrFun h 1)
    norm_num at hh
abbrev SquaringAndSuccessorDoNotCommute := exercise_5

theorem exercise_6 :
    (Function.Injective (fun x : ℕ+ => x ^ 2) ∧
      ¬ Function.Surjective (fun x : ℕ+ => x ^ 2)) ∧
    (¬ Function.Injective (fun x : ℤ => x ^ 2) ∧
      ¬ Function.Surjective (fun x : ℤ => x ^ 2)) ∧
    (¬ Function.Injective (fun x : ℝ => x ^ 2) ∧
      ¬ Function.Surjective (fun x : ℝ => x ^ 2)) ∧
    (Function.Injective (fun x : ℕ+ => x ^ 3) ∧
      ¬ Function.Surjective (fun x : ℕ+ => x ^ 3)) ∧
    (Function.Injective (fun x : ℤ => x ^ 3) ∧
      ¬ Function.Surjective (fun x : ℤ => x ^ 3)) ∧
    Function.Bijective (fun x : ℝ => x ^ 3) := by
  have hp (n : ℕ) (hn : n ≠ 0) : Function.Injective (fun x : ℕ+ => x ^ n) := by
    intro a b h
    apply Subtype.ext
    exact (Nat.pow_left_strictMono hn).injective (congrArg PNat.val h)
  have hreal : Function.Surjective (fun x : ℝ => x ^ 3) := by
    have hpos (y : ℝ) (hy : 0 ≤ y) : ∃ x : ℝ, x ^ 3 = y := by
      obtain ⟨x, hx⟩ := (NNReal.powOrderIso 3 (by decide)).surjective ⟨y, hy⟩
      exact ⟨x, congrArg (fun t : NNReal => (t : ℝ)) hx⟩
    intro y
    by_cases hy : 0 ≤ y
    · exact hpos y hy
    · obtain ⟨x, hx⟩ := hpos (-y) (by linarith)
      exact ⟨-x, by nlinarith [hx]⟩
  refine ⟨⟨hp 2 (by decide), ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩,
    ⟨hp 3 (by decide), ?_⟩, ⟨(show Odd 3 by decide).strictMono_pow.injective, ?_⟩,
    (show Odd 3 by decide).strictMono_pow.injective, hreal⟩
  · intro h
    obtain ⟨x, hx⟩ := h 2
    have hh := congrArg PNat.val hx
    change (x : ℕ) ^ 2 = 2 at hh
    have hp := x.pos
    have hd : (x : ℕ) = 1 ∨ 2 ≤ (x : ℕ) := by omega
    rcases hd with hd | hd
    · simp [hd] at hh
    · have hh2 := Nat.pow_le_pow_left hd 2
      norm_num at hh2
      omega
  · intro h
    have hh := h (a₁ := 1) (a₂ := -1) (by norm_num)
    norm_num at hh
  · intro h
    obtain ⟨x, hx⟩ := h (-1)
    nlinarith [sq_nonneg x]
  · intro h
    have hh := h (a₁ := 1) (a₂ := -1) (by norm_num)
    norm_num at hh
  · intro h
    obtain ⟨x, hx⟩ := h (-1)
    nlinarith [sq_nonneg x]
  · intro h
    obtain ⟨x, hx⟩ := h 2
    have hh := congrArg PNat.val hx
    change (x : ℕ) ^ 3 = 2 at hh
    have := x.pos
    have : (x : ℕ) = 1 ∨ 2 ≤ (x : ℕ) := by omega
    rcases this with h | h
    · simp [h] at hh
    · have := Nat.pow_le_pow_left h 3
      norm_num at this
      omega
  · intro h
    obtain ⟨x, hx⟩ := h 2
    change x ^ 3 = 2 at hx
    have hm := (show Odd 3 by decide).strictMono_pow (R := ℤ)
    have h1 : 1 < x := (hm.lt_iff_lt).mp (by norm_num; linarith)
    have h2 : x < 2 := (hm.lt_iff_lt).mp (by norm_num; linarith)
    omega
abbrev SquaresAndCubesOnThreeDomains := exercise_6
end Kaplansky.SetTheoryAndMetricSpaces.Section1_4

