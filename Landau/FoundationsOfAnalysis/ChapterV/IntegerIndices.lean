import Landau.FoundationsOfAnalysis.ChapterV.FiniteReindexing

/-!
# Signed integer coordinates for finite intervals

Source context: SRC-000372, Chapter V §8, printed p. 120 (PDF 134).
Landau explicitly permits all signed integers as endpoints here. These
coordinates include zero and negative integers, unlike Chapter I's naturals.
The map below embeds each coordinate through the existing rational cuts into
the signed reals; its range is exactly Definition 51's integers.
-/

set_option autoImplicit false

namespace Landau.FoundationsOfAnalysis.ChapterV

def integerIndexReal : Int → ChapterIV.RealNumber
  | .ofNat 0 => .zero
  | .ofNat (n + 1) => .positive (ChapterIII.definition_41 (ChapterII.definition_26 ⟨n + 1, by omega⟩))
  | .negSucc n => .negative (ChapterIII.definition_41 (ChapterII.definition_26 ⟨n + 1, by omega⟩))

theorem integerIndexReal_isInteger (n : Int) : ChapterIV.definition_51 (integerIndexReal n) := by
  cases n with
  | ofNat n =>
    cases n with
    | zero => trivial
    | succ n => exact ⟨⟨n + 1, by omega⟩, rfl⟩
  | negSucc n => exact ⟨⟨n + 1, by omega⟩, rfl⟩

theorem integerIndexReal_range (Ξ : ChapterIV.RealNumber) :
    ChapterIV.definition_51 Ξ ↔ ∃ n : Int, integerIndexReal n = Ξ := by
  constructor
  · intro h
    cases Ξ with
    | zero => exact ⟨0, rfl⟩
    | positive ξ =>
      rcases h with ⟨⟨n, hn⟩, rfl⟩
      cases n with
      | zero => omega
      | succ n => exact ⟨Int.ofNat (n + 1), rfl⟩
    | negative ξ =>
      rcases h with ⟨⟨n, hn⟩, rfl⟩
      cases n with
      | zero => omega
      | succ n => exact ⟨Int.negSucc n, rfl⟩
  · rintro ⟨n, rfl⟩
    exact integerIndexReal_isInteger n

theorem naturalCut_injective {x y : ChapterI.Natural}
    (h : ChapterIII.definition_41 (ChapterII.definition_26 x) =
      ChapterIII.definition_41 (ChapterII.definition_26 y)) : x = y :=
  ChapterIII.integralCutOfNatural_injective (Subtype.ext h)

theorem integerIndexReal_injective {m n : Int}
    (h : integerIndexReal m = integerIndexReal n) : m = n := by
  cases m with
  | ofNat m =>
    cases n with
    | ofNat n =>
      cases m <;> cases n <;> simp only [integerIndexReal] at h
      · rfl
      · cases h
      · cases h
      · have hn := congrArg ChapterI.Natural.val
          (naturalCut_injective (ChapterIV.definition_43.positive.inj h))
        simp only at hn
        simp_all only [Int.ofNat_eq_natCast] <;> omega
    | negSucc n => cases m <;> cases h
  | negSucc m =>
    cases n with
    | ofNat n => cases n <;> cases h
    | negSucc n =>
      have hn := congrArg ChapterI.Natural.val
        (naturalCut_injective (ChapterIV.definition_43.negative.inj h))
      simp only at hn
      omega

theorem naturalCut_lt_iff (x y : ChapterI.Natural) :
    ChapterIII.definition_31 (ChapterIII.definition_41 (ChapterII.definition_26 x))
      (ChapterIII.definition_41 (ChapterII.definition_26 y)) ↔ x.val < y.val := by
  change ChapterIII.definition_31 (ChapterIII.definition_37 _) (ChapterIII.definition_37 _) ↔ _
  rw [← (ChapterIII.theorem_154 _ _).2.2]
  change ChapterII.definition_19 (ChapterII.rationalOfFraction (x, 1))
    (ChapterII.rationalOfFraction (y, 1)) ↔ _
  rw [ChapterII.rational_less_iff, (ChapterII.theorem_111 x y).2.2, ChapterI.lt_iff_val]

theorem integerIndexReal_lt_iff (m n : Int) :
    ChapterIV.definition_46 (integerIndexReal m) (integerIndexReal n) ↔ m < n := by
  cases m with
  | ofNat m =>
    cases n with
    | ofNat n =>
      cases m <;> cases n <;>
        simp only [integerIndexReal, ChapterIV.definition_46, ChapterIV.definition_45]
      · simp [Int.ofNat_eq_natCast] <;> omega
      · simp [Int.ofNat_eq_natCast] <;> omega
      · simp [Int.ofNat_eq_natCast] <;> omega
      · rw [ChapterIV.cut_greater_reverse_iff, naturalCut_lt_iff]
        simp only
        simp_all only [Int.ofNat_eq_natCast] <;> omega
    | negSucc n =>
      cases m <;> simp only [integerIndexReal, ChapterIV.definition_46, ChapterIV.definition_45] <;> simp [Int.ofNat_eq_natCast] <;> omega
  | negSucc m =>
    cases n with
    | ofNat n =>
      cases n <;> simp only [integerIndexReal, ChapterIV.definition_46, ChapterIV.definition_45] <;> simp [Int.ofNat_eq_natCast] <;> omega
    | negSucc n =>
      change ChapterIII.definition_31 _ _ ↔ _
      rw [naturalCut_lt_iff]
      simp only
      omega

theorem integerIndexReal_neg (n : Int) :
    integerIndexReal (-n) = ChapterIV.definition_53 (integerIndexReal n) := by
  cases n with
  | ofNat n => cases n <;> rfl
  | negSucc n => rfl

theorem integerIndexReal_nat_add (a b : Nat) :
    integerIndexReal ((a + b : Nat) : Int) =
      ChapterIV.definition_52 (integerIndexReal (a : Int)) (integerIndexReal (b : Int)) := by
  cases a with
  | zero =>
    rw [Nat.zero_add, ChapterIV.theorem_175]
    exact (ChapterIV.real_add_zero _).symm
  | succ a =>
    cases b with
    | zero => exact (ChapterIV.real_add_zero _).symm
    | succ b =>
      exact congrArg Prod.fst (complexOfNatural_add ⟨a + 1, by omega⟩ ⟨b + 1, by omega⟩)

theorem integerIndexReal_nat_sub (a b : Nat) :
    integerIndexReal ((a : Int) - (b : Int)) =
      ChapterIV.definition_54 (integerIndexReal (a : Int)) (integerIndexReal (b : Int)) := by
  by_cases h : b ≤ a
  · have he : (a : Int) - (b : Int) = ((a - b : Nat) : Int) := by omega
    rw [he]
    apply (ChapterIV.theorem_187 _ _).2
    rw [ChapterIV.theorem_175, ← integerIndexReal_nat_add]
    congr 1
    omega
  · have he : (a : Int) - (b : Int) = -((b - a : Nat) : Int) := by omega
    have hb : b = a + (b - a) := by omega
    rw [he, integerIndexReal_neg]
    apply (ChapterIV.theorem_187 _ _).2
    calc
      ChapterIV.definition_52 (integerIndexReal (b : Int))
          (ChapterIV.definition_53 (integerIndexReal ((b - a : Nat) : Int))) =
          ChapterIV.definition_52
            (ChapterIV.definition_52 (integerIndexReal (a : Int)) (integerIndexReal ((b - a : Nat) : Int)))
            (ChapterIV.definition_53 (integerIndexReal ((b - a : Nat) : Int))) := by
              rw [← integerIndexReal_nat_add, ← hb]
      _ = integerIndexReal (a : Int) := by
        rw [ChapterIV.theorem_186, ChapterIV.theorem_179, ChapterIV.real_add_zero]

theorem integerIndexReal_add (m n : Int) :
    integerIndexReal (m + n) = ChapterIV.definition_52 (integerIndexReal m) (integerIndexReal n) := by
  cases m with
  | ofNat a =>
    cases n with
    | ofNat b => exact integerIndexReal_nat_add a b
    | negSucc b =>
      have h := integerIndexReal_nat_sub a (b + 1)
      change integerIndexReal ((a : Int) + -((b + 1 : Nat) : Int)) = _ at h
      exact h
  | negSucc a =>
    cases n with
    | ofNat b =>
      rw [Int.add_comm, ChapterIV.theorem_175]
      exact integerIndexReal_nat_sub b (a + 1)
    | negSucc b =>
      have he : Int.negSucc a + Int.negSucc b = -(((a + 1) + (b + 1) : Nat) : Int) := by omega
      rw [he, integerIndexReal_neg, integerIndexReal_nat_add, ChapterIV.theorem_180]
      rfl

end Landau.FoundationsOfAnalysis.ChapterV




