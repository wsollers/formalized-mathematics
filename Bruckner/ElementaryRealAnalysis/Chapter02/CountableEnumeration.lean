import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.Set
import Mathlib.Data.Set.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.OrderIsoNat
import Mathlib.Tactic.NormNum

/-! # §2.3 · Enumerating number systems (PDF 59–60) -/

namespace Bruckner.ElementaryRealAnalysis.Chapter02

open Set

theorem p060_l08 : range Nat.succ = {n : ℕ | 0 < n} := by
  exact Nat.range_succ

abbrev EnumeratePositiveIntegers := p060_l08

theorem p060_l09 :
    ∃ x : ℕ → ℤ, Function.Surjective x ∧ x 0 = 0 ∧
      ∀ n : ℕ, x (2 * n + 1) = (n : ℤ) + 1 ∧ x (2 * n + 2) = -((n : ℤ) + 1) := by
  let x (k : ℕ) : ℤ := if k % 2 = 0 then -((k / 2 : ℕ) : ℤ) else ((k / 2 : ℕ) : ℤ) + 1
  have he (n : ℕ) : x (2 * n) = -(n : ℤ) := by
    unfold x
    rw [if_pos (show 2 * n % 2 = 0 by omega), show 2 * n / 2 = n by omega]
  have ho (n : ℕ) : x (2 * n + 1) = (n : ℤ) + 1 := by
    unfold x
    rw [if_neg (show (2 * n + 1) % 2 ≠ 0 by omega), show (2 * n + 1) / 2 = n by omega]
  refine ⟨x, ?_, by norm_num [x], fun n => ⟨ho n, ?_⟩⟩
  · intro z
    by_cases hz : 0 < z
    · exact ⟨2 * (z.toNat - 1) + 1, by rw [ho]; omega⟩
    · exact ⟨2 * (-z).toNat, by rw [he]; omega⟩
  · rw [show 2 * n + 2 = 2 * (n + 1) by omega, he, Nat.cast_add, Nat.cast_one]

abbrev AlternatingIntegerEnumeration := p060_l09

def p060_l15 (q : ℚ) : ℕ := q.num.natAbs + q.den

abbrev RationalRank := p060_l15

private theorem numeratorSign (z : ℤ) : z = (z.natAbs : ℤ) ∨ z = -(z.natAbs : ℤ) := by
  cases z with
  | ofNat n => exact Or.inl rfl
  | negSucc n => exact Or.inr rfl

theorem p060_l16 (k : ℕ) : {q : ℚ | RationalRank q ≤ k}.Finite := by
  refine (Set.Finite.image2 (fun a : ℤ => fun b : ℕ => (a : ℚ) / b)
    (finite_Icc (-(k : ℤ)) k) (finite_Icc 1 k)).subset ?_
  intro q h
  change q.num.natAbs + q.den ≤ k at h
  have hd := q.den_pos
  have hs := numeratorSign q.num
  exact ⟨q.num, ⟨by omega, by omega⟩, q.den, ⟨hd, by omega⟩, Rat.num_div_den q⟩

abbrev FiniteRationalRanks := p060_l16

private theorem smallRank (q : ℚ) (h : RationalRank q ≤ 3) :
    q = 0 ∨ q = -1 ∨ q = 1 ∨ q = -2 ∨ q = -1 / 2 ∨ q = 1 / 2 ∨ q = 2 := by
  change q.num.natAbs + q.den ≤ 3 at h
  have hd := q.den_pos
  have hs := numeratorSign q.num
  have hz : q.num = 0 → q.den = 1 := by
    intro he
    rw [Rat.zero_of_num_zero he]; rfl
  have hc : (q.num = 0 ∧ q.den = 1) ∨ (q.num = -1 ∧ q.den = 1) ∨
      (q.num = 1 ∧ q.den = 1) ∨ (q.num = -2 ∧ q.den = 1) ∨
      (q.num = -1 ∧ q.den = 2) ∨ (q.num = 1 ∧ q.den = 2) ∨
      (q.num = 2 ∧ q.den = 1) := by omega
  rw [← Rat.num_div_den q]
  rcases hc with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;>
    rw [a, b] <;> norm_num

theorem p060_l17 (q : ℚ) :
    (RationalRank q = 1 ↔ q = 0) ∧
    (RationalRank q = 2 ↔ q = -1 ∨ q = 1) ∧
    (RationalRank q = 3 ↔ q = -2 ∨ q = -1 / 2 ∨ q = 1 / 2 ∨ q = 2) := by
  refine ⟨⟨fun h => ?_, ?_⟩, ⟨fun h => ?_, ?_⟩, ⟨fun h => ?_, ?_⟩⟩
  · rcases smallRank q (by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rfl
    all_goals revert h; decide +kernel
  · rintro rfl; decide +kernel
  · rcases smallRank q (by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      revert h <;> decide +kernel
  · rintro (rfl | rfl) <;> decide +kernel
  · rcases smallRank q (by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      revert h <;> decide +kernel
  · rintro (rfl | rfl | rfl | rfl) <;> decide +kernel

abbrev FirstThreeRationalRanks := p060_l17

def p060_l19 (p q : ℚ) : Prop :=
  RationalRank p < RationalRank q ∨ (RationalRank p = RationalRank q ∧ p < q)

abbrev EarlierRational := p060_l19

private theorem earlierTrans {p q r : ℚ} (hp : EarlierRational p q)
    (hq : EarlierRational q r) : EarlierRational p r := by
  rcases hp with h | ⟨h, hp⟩ <;> rcases hq with g | ⟨g, hq⟩
  · exact Or.inl (lt_trans h g)
  · exact Or.inl (h.trans_eq g)
  · exact Or.inl (h.trans_lt g)
  · exact Or.inr ⟨h.trans g, lt_trans hp hq⟩

private theorem earlierTotal {p q : ℚ} (h : p ≠ q) : EarlierRational p q ∨ EarlierRational q p := by
  rcases lt_trichotomy (RationalRank p) (RationalRank q) with hl | he | hg
  · exact Or.inl (Or.inl hl)
  · rcases lt_or_gt_of_ne h with hp | hq
    · exact Or.inl (Or.inr ⟨he, hp⟩)
    · exact Or.inr (Or.inr ⟨he.symm, hq⟩)
  · exact Or.inr (Or.inl hg)

private noncomputable def rankCode (q : ℚ) : ℕ := {p | EarlierRational p q}.ncard

private theorem rankCode_lt {p q : ℚ} (h : EarlierRational p q) : rankCode p < rankCode q := by
  unfold rankCode
  refine Set.ncard_lt_ncard ?_ ?_
  · refine Set.ssubset_iff_exists.mpr ⟨fun _ hr => earlierTrans hr h, p, h, ?_⟩
    simp [EarlierRational, p060_l19]
  · refine (p060_l16 (RationalRank q)).subset ?_
    rintro r (hr | ⟨hr, _⟩)
    · exact hr.le
    · exact hr.le

-- Increasing enumeration of the image of the code needs no assumption
-- that consecutive ranks have equal size, or even that every code occurs.
theorem example_2_3 :
    ∃ x : ℕ ≃ ℚ, ∀ m n : ℕ, m < n ↔ EarlierRational (x m) (x n) := by
  have hi : Function.Injective rankCode := by
    intro p q he
    by_contra hpq
    exact (earlierTotal hpq).elim (fun h => (rankCode_lt h).ne he)
      (fun h => (rankCode_lt h).ne he.symm)
  letI : Infinite (range rankCode) := infinite_coe_iff.mpr (infinite_range_of_injective hi)
  let e := Nat.Subtype.orderIsoOfNat (range rankCode)
  let x := e.toEquiv.trans (Equiv.ofInjective rankCode hi).symm
  have hx (n : ℕ) : rankCode (x n) = (e n).val := Equiv.apply_ofInjective_symm hi (e n)
  have hm : StrictMono (fun n => rankCode (x n)) := by
    intro m n h
    change rankCode (x m) < rankCode (x n)
    rw [hx, hx]
    exact e.strictMono h
  refine ⟨x, fun m n => ⟨fun h => ?_, fun h => hm.lt_iff_lt.mp (rankCode_lt h)⟩⟩
  rcases earlierTotal (x.injective.ne h.ne) with h' | h'
  · exact h'
  · exact ((hm h).not_ge (rankCode_lt h').le).elim

abbrev RationalEnumerationByRank := example_2_3

end Bruckner.ElementaryRealAnalysis.Chapter02
