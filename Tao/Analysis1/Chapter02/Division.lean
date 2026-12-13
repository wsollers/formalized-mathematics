import Tao.Analysis1.Chapter02.Multiplication

/-! Proposition 2.3.9 and Exercise 2.3.5. Count with a carry at the divisor. -/

namespace Tao.Analysis1.Chapter02

def exercise_2_3_5_algorithm (q : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | n + 1 =>
    let p := exercise_2_3_5_algorithm q n
    if p.2.succ = q then (p.1.succ, 0) else (p.1, p.2.succ)

abbrev DivideByCounting := exercise_2_3_5_algorithm

theorem exercise_2_3_5 (n q : ℕ) (hq : Positive q) :
    (DivideByCounting q n).2 < q ∧
      n = (DivideByCounting q n).1 * q + (DivideByCounting q n).2 := by
  have hpos := (definition_2_2_7_iff q).mp hq
  induction n with
  | zero => exact ⟨hpos, (p047_l05 0 q).1.symm⟩
  | succ n ih =>
    generalize h : DivideByCounting q n = pair at ih
    obtain ⟨m, r⟩ := pair
    change r < q ∧ n = m * q + r at ih
    by_cases carry : r.succ = q
    · have hs : DivideByCounting q n.succ = (m.succ, 0) := by
        change (if (DivideByCounting q n).2.succ = q then ((DivideByCounting q n).1.succ, 0)
          else ((DivideByCounting q n).1, (DivideByCounting q n).2.succ)) = _
        rw [h, if_pos carry]
      rw [hs]
      refine ⟨hpos, ?_⟩
      calc
        n.succ = m * q + r.succ := congrArg Nat.succ ih.2
        _ = m * q + q := congrArg (fun x => m * q + x) carry
        _ = m.succ * q := (p047_l05 m q).2.symm
    · have hs : DivideByCounting q n.succ = (m, r.succ) := by
        change (if (DivideByCounting q n).2.succ = q then ((DivideByCounting q n).1.succ, 0)
          else ((DivideByCounting q n).1, (DivideByCounting q n).2.succ)) = _
        rw [h, if_neg carry]
      rw [hs]
      exact ⟨(p044_l32 r.succ q).mpr ⟨(exercise_2_2_3_e r q).mp ih.1, Ne.symm carry⟩,
        congrArg Nat.succ ih.2⟩

abbrev CountingDivisionInvariant := exercise_2_3_5

theorem proposition_2_3_9 (n q : ℕ) (hq : Positive q) :
    ∃ m r : ℕ, 0 ≤ r ∧ r < q ∧ n = m * q + r := by
  obtain ⟨hr, he⟩ := exercise_2_3_5 n q hq
  exact ⟨(DivideByCounting q n).1, (DivideByCounting q n).2, exercise_2_2_4_i _, hr, he⟩

abbrev EuclideanDivision := proposition_2_3_9

-- Division and modulo enter only after the independent invariant proof.
theorem remark_2_3_10 (n q : ℕ) (hq : Positive q) :
    DivideByCounting q n = (n / q, n % q) ∧ n % q < q ∧ n = (n / q) * q + n % q := by
  have hp := (definition_2_2_7_iff q).mp hq
  have hi := exercise_2_3_5 n q hq
  generalize h : DivideByCounting q n = pair at hi ⊢
  obtain ⟨m, r⟩ := pair
  change r < q ∧ n = m * q + r at hi
  have e := hi.2.trans (proposition_2_2_4 (m * q) r)
  have hm : n / q = m := by
    rw [e, Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt hi.1, Nat.zero_add]
  have hr : n % q = r := by rw [e, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi.1]
  rw [hm, hr]
  exact ⟨rfl, hi.1, hi.2⟩

abbrev CountingAgreesWithDivMod := remark_2_3_10

end Tao.Analysis1.Chapter02
