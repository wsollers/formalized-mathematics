import Bartle.RealAnalysis.AppendixA.Quantifiers
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Tactic.Ring

/-! Appendix A: composing implications and constructing the odd-square witness. -/
namespace Bartle.RealAnalysis.AppendixA

theorem p352_l20 {P Q : Prop} (h : P → Q) (hp : P) : Q := h hp

theorem p352_l29 {R₁ R₂ R₃ : Prop} (f : R₁ → R₂) (g : R₂ → R₃) : R₁ → R₃ :=
  fun h => g (f h)

theorem p352_l24 {P Q : Prop} (n : ℕ) (hn : 1 ≤ n) (R : ℕ → Prop)
    (hfirst : P → R 1) (step : ∀ i, 1 ≤ i → i < n → R i → R (i + 1))
    (hlast : R n → Q) : P → Q := by
  have chain : ∀ i, 1 ≤ i → i ≤ n → P → R i := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base => exact fun _ => hfirst
    | succ i hi ih =>
      intro bound
      exact p352_l29 (ih (Nat.le_of_succ_le bound)) (step i hi bound)
  exact p352_l29 (chain n hn le_rfl) hlast

theorem p352_l33 {P Q : Prop} {k r : ℕ} (forward : Fin k → Prop) (backward : Fin r → Prop)
    (start : ∀ i, P → forward i) (finish : ∀ j, backward j → Q)
    (link : ∃ i j, forward i → backward j) : P → Q := by
  obtain ⟨i, j, h⟩ := link
  exact p352_l29 (start i) (p352_l29 h (finish j))

theorem p352_l38 (P Q H : Prop) (h : P → Q) : P ∧ H → Q := fun p => h p.1

theorem p352_l39 {α : Type*} (P Q W : α → Prop)
    (h : ∀ x, P x → Q x) (weaker : ∀ x, Q x → W x) :
    (∀ x, P x → W x) ∧ ((¬∀ x, Q x ↔ W x) ↔ ∃ x, W x ∧ ¬Q x) := by
  refine ⟨fun x => p352_l29 (h x) (weaker x), ?_⟩
  refine (p351_l14 (fun x => Q x ↔ W x)).trans (exists_congr fun x => ?_)
  exact ⟨fun e => (p348_l44 _ _).mp (fun rev => e ⟨weaker x, rev⟩),
    fun w e => w.2 (e.mpr w.1)⟩

theorem p352_l50 (n : ℤ) : Odd n ↔ ∃ k : ℤ, n = 2 * k - 1 := by
  rw [odd_iff_exists_bit1]
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨k + 1, by ring⟩
  · rintro ⟨k, rfl⟩
    exact ⟨k - 1, by ring⟩

theorem p353_l06 (k : ℤ) : (2 * k - 1) ^ 2 = 2 * (2 * k ^ 2 - 2 * k + 1) - 1 :=
  calc
    (2 * k - 1) ^ 2 = 4 * k ^ 2 - 4 * k + 1 := by ring
    _ = (4 * k ^ 2 - 4 * k + 2) - 1 := by ring
    _ = 2 * (2 * k ^ 2 - 2 * k + 1) - 1 := by ring

theorem p353_l24 (k : ℤ) :
    ∃ m : ℤ, m = 2 * k ^ 2 - 2 * k + 1 ∧ (2 * k - 1) ^ 2 = 2 * m - 1 :=
  ⟨2 * k ^ 2 - 2 * k + 1, rfl, p353_l06 k⟩

theorem theorem_a_1 (n : ℤ) : Odd n → Odd (n ^ 2) := by
  intro hn
  obtain ⟨k, rfl⟩ := (p352_l50 n).mp hn
  obtain ⟨m, _, hm⟩ := p353_l24 k
  exact (p352_l50 _).mpr ⟨m, hm⟩

abbrev ApplyConditional := @p352_l20
abbrev LawOfSyllogism := @p352_l29
abbrev FiniteImplicationChain := @p352_l24
abbrev MeetInTheMiddle := @p352_l33
abbrev StrengthenHypothesis := @p352_l38
abbrev StrictlyWeakerConclusion := @p352_l39
abbrev IntegerOddMinusOne := @p352_l50
abbrev OddSquareFactorization := @p353_l06
abbrev IntegralOddSquareWitness := @p353_l24
abbrev SquareOfOddInteger := @theorem_a_1

end Bartle.RealAnalysis.AppendixA
