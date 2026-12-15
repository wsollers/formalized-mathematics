import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Ring

/-! Appendix A: positive divisors and the finite-list contradiction. -/
namespace Bartle.RealAnalysis.AppendixA

theorem p354_l32_signed (p : ℕ) :
    ¬∀ d : ℤ, d ∣ (p : ℤ) → d = 1 ∨ d = (p : ℤ) := by
  intro h
  have bad := h (-1) ⟨-(p : ℤ), by ring⟩
  omega

theorem p354_l32_counterexample :
    (Nat.Prime 2 ∧ ¬∀ d : ℤ, d ∣ 2 → d = 1 ∨ d = 2) ∧
    ((∀ d : ℕ, 0 < d → d ∣ 1 → d = 1 ∨ d = 1) ∧ ¬Nat.Prime 1) :=
  ⟨⟨Nat.prime_two, p354_l32_signed 2⟩,
    ⟨fun _ _ hd => Or.inl (Nat.eq_one_of_dvd_one hd), Nat.not_prime_one⟩⟩

theorem p354_l32_corrected (p : ℕ) :
    Nat.Prime p ↔ 1 < p ∧ ∀ d : ℕ, 0 < d → d ∣ p → d = 1 ∨ d = p := by
  constructor
  · intro hp
    exact ⟨hp.one_lt, fun d _ hd => (Nat.prime_def.mp hp).2 d hd⟩
  · rintro ⟨hp, h⟩
    refine Nat.prime_def.mpr ⟨hp, fun d hd => h d ?_ hd⟩
    apply Nat.pos_of_ne_zero
    intro hz
    obtain ⟨k, hk⟩ := hd
    rw [hz, zero_mul] at hk
    omega

theorem p354_l33 {p : ℕ} (hp : Nat.Prime p) : 1 < p := hp.one_lt

theorem p354_l34 (q : ℕ) (hq : 1 < q) : Nat.Prime q ∨ ∃ p, Nat.Prime p ∧ p ∣ q :=
  Or.inr (Nat.exists_prime_and_dvd hq.ne')

theorem p354_l42 (S : Finset ℕ) (h : ∀ p ∈ S, Nat.Prime p) :
    let m := ∏ p ∈ S, p
    0 < m ∧ (∀ p ∈ S, p ∣ m ∧ p < m + 1) ∧ m + 1 ∉ S := by
  intro m
  have hm : 0 < m := Finset.prod_pos (s := S) (f := fun p => p)
    fun p hp => Nat.zero_lt_one.trans (p354_l33 (h p hp))
  have factors : ∀ p ∈ S, p ∣ m ∧ p < m + 1 := by
    intro p hp
    have hd : p ∣ m := Finset.dvd_prod_of_mem (fun i => i) hp
    exact ⟨hd, Nat.lt_succ_of_le (Nat.le_of_dvd hm hd)⟩
  exact ⟨hm, factors, fun hin => lt_irrefl _ (factors _ hin).2⟩

theorem p354_l45 {p m : ℕ} (hm : p ∣ m) (hq : p ∣ m + 1) : p ∣ 1 :=
  (Nat.dvd_add_iff_right hm).mpr hq

theorem theorem_a_6 : Set.Infinite {p : ℕ | Nat.Prime p} := by
  intro finite
  let S := finite.toFinset
  have listed : ∀ p, p ∈ S ↔ Nat.Prime p := fun _ => finite.mem_toFinset
  let m := ∏ p ∈ S, p
  obtain ⟨hm, factors, outside⟩ := p354_l42 S (fun p hp => (listed p).mp hp)
  have composite : ¬Nat.Prime (m + 1) := fun h => outside ((listed _).mpr h)
  obtain ⟨p, hp, hq⟩ := (p354_l34 (m + 1) (Nat.succ_lt_succ hm)).resolve_left composite
  have hd : p ∣ m := (factors p ((listed p).mpr hp)).1
  exact hp.not_dvd_one (p354_l45 hd hq)

abbrev NegativeUnitDivisor := @p354_l32_signed
abbrev PrimeDefinitionObstructions := @p354_l32_counterexample
abbrev PositiveDivisorPrimeCriterion := @p354_l32_corrected
abbrev PrimeExceedsOne := @p354_l33
abbrev PrimeOrHasPrimeDivisor := @p354_l34
abbrev SuccessorBeyondPrimeList := @p354_l42
abbrev CommonDivisorDividesOne := @p354_l45
abbrev EuclidInfinitePrimes := @theorem_a_6

end Bartle.RealAnalysis.AppendixA
