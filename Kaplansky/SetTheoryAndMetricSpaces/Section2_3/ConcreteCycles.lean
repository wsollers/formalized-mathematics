import Kaplansky.SetTheoryAndMetricSpaces.Section2_3.GeneralCycles
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Nat.Factorization.Basic

noncomputable section
namespace Kaplansky.SetTheoryAndMetricSpaces.Section2_3
open Set Function Equiv

/-- Translation gives one, two, or n unilateral chains; integer translation gives
residue-class bilateral chains (or fixed points at step zero). Doubling gives
one unilateral chain for each odd positive integer. The two involutions have
only the indicated fixed points and otherwise two-cycles. -/
theorem exercise_1 :
    (∀ n : ℕ+, ∃ e : (ℕ × Fin (n : ℕ)) ≃ ℕ+,
      ∀ k r, e (k + 1, r) = e (k, r) + n) ∧
    ((∀ x : ℤ, x + 0 = x) ∧
      ∀ n : ℤ, n ≠ 0 → ∃ e : (ℤ × Fin n.natAbs) ≃ ℤ,
        ∀ k r, e (k + n.sign, r) = e (k, r) + n) ∧
    (∃ e : (ℕ × {m : ℕ // Odd m}) ≃ ℕ+,
      ∀ k m, (e (k + 1, m) : ℕ) = 2 * (e (k, m) : ℕ)) ∧
    (Involutive (fun x : ℤ => -x + 2) ∧
      ∀ x : ℤ, -x + 2 = x ↔ x = 1) ∧
    (Involutive (fun x : {q : ℚ // q ≠ 0} =>
      (⟨x.val⁻¹, inv_ne_zero x.property⟩ : {q : ℚ // q ≠ 0})) ∧
      ∀ x : {q : ℚ // q ≠ 0}, x.val⁻¹ = x.val ↔ x.val = 1 ∨ x.val = -1) := by
  classical
  refine ⟨?_, ⟨fun x => add_zero x, ?_⟩, ?_, ?_, ?_⟩
  · intro n
    letI : NeZero (n : ℕ) := ⟨n.ne_zero⟩
    refine ⟨(Nat.divModEquiv (n : ℕ)).symm.trans Equiv.pnatEquivNat.symm, ?_⟩
    intro k r
    apply Subtype.ext
    change (k + 1) * (n : ℕ) + r.val + 1 = (k * (n : ℕ) + r.val + 1) + n
    ring
  · intro n hn
    letI : NeZero n.natAbs := ⟨Int.natAbs_ne_zero.mpr hn⟩
    refine ⟨(Int.divModEquiv n.natAbs).symm, ?_⟩
    intro k r
    change (k + n.sign) * (n.natAbs : ℤ) + (r : ℕ) = k * (n.natAbs : ℤ) + (r : ℕ) + n
    rw [add_mul, Int.sign_mul_natAbs]
    ring
  · let f : (ℕ × {m : ℕ // Odd m}) → ℕ+ := fun p =>
      ⟨2 ^ p.1 * p.2.val, Nat.mul_pos (pow_pos (by decide) _) p.2.property.pos⟩
    have hf : Bijective f := by
      constructor
      · rintro ⟨k, m⟩ ⟨l, q⟩ h
        have hval : 2 ^ k * m.val = 2 ^ l * q.val := congrArg Subtype.val h
        have hm : ¬2 ∣ m.val := by simpa [← even_iff_two_dvd] using (Nat.not_even_iff_odd.mpr m.property)
        have hq : ¬2 ∣ q.val := by simpa [← even_iff_two_dvd] using (Nat.not_even_iff_odd.mpr q.property)
        have he : m.val = q.val := by
          have hh := congrArg (fun x : ℕ => ordCompl[2] x) hval
          simpa only [Nat.ordCompl_pow_mul_of_not_dvd _ Nat.prime_two hm,
            Nat.ordCompl_pow_mul_of_not_dvd _ Nat.prime_two hq] using hh
        have hmq : m = q := Subtype.ext he
        subst q
        have hk : k = l := Nat.pow_right_injective (by decide : 2 ≤ 2)
          (Nat.eq_of_mul_eq_mul_right m.property.pos hval)
        subst l
        rfl
      · intro x
        obtain ⟨k, m, hm, he⟩ := Nat.exists_eq_two_pow_mul_odd x.ne_zero
        exact ⟨(k, ⟨m, hm⟩), Subtype.ext he.symm⟩
    refine ⟨Equiv.ofBijective f hf, ?_⟩
    intro k m
    change 2 ^ (k + 1) * m.val = 2 * (2 ^ k * m.val)
    ring
  · constructor
    · intro x; dsimp; ring
    · intro x; omega
  · constructor
    · intro x; apply Subtype.ext; exact inv_inv x.val
    · intro x
      constructor
      · intro h
        have he : x.val * x.val = 1 := by nth_rw 1 [← h]; exact inv_mul_cancel₀ x.property
        have hz : (x.val - 1) * (x.val + 1) = 0 := by nlinarith
        rcases mul_eq_zero.mp hz with h | h
        · left; linarith
        · right; linarith
      · rintro (h | h) <;> simp [h]
abbrev ConcreteCycleStructures := exercise_1

end Kaplansky.SetTheoryAndMetricSpaces.Section2_3
