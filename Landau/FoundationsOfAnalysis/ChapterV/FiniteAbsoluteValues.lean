import Landau.FoundationsOfAnalysis.ChapterV.IntervalFolds

/-!
# Absolute values of finite sums and products

Source: SRC-000372, Chapter V §8, printed pp. 123–125 (PDF 137–139).
Landau returns to positive integer indices in this passage. The sum bound in
Theorem 287 is a constructed real number whose embedding equals the sum of
the absolute-value pairs; it is not an unspecified bound hypothesis.
-/

set_option autoImplicit false

namespace Landau.FoundationsOfAnalysis.ChapterV

theorem prefixSum_absolute_bound {size : Nat} (f : Fin size → ComplexNumber)
    (n : Nat) (hn : n < size) :
    ∃ Ξ : ChapterIV.RealNumber,
      ChapterIV.definition_48 (definition_68 (prefixFold .addition f n hn)) Ξ ∧
      prefixFold .addition (fun i => (definition_68 (f i), ChapterIV.definition_43.zero)) n hn = (Ξ, .zero) := by
  induction n with
  | zero => exact ⟨definition_68 (f ⟨0, hn⟩), Or.inr rfl, rfl⟩
  | succ n ih =>
    rcases ih (by omega) with ⟨Ξ, hb, he⟩
    refine ⟨ChapterIV.definition_52 Ξ (definition_68 (f ⟨n + 1, hn⟩)), ?_, ?_⟩
    · exact ChapterIV.theorem_173 (theorem_271 _ _) (real_add_le_right hb _)
    · change definition_60
        (prefixFold .addition (fun i => (definition_68 (f i), ChapterIV.definition_43.zero)) n _)
        (definition_68 (f ⟨n + 1, hn⟩), .zero) = _
      rw [he]
      rfl

theorem theorem_287 (x : ChapterI.Natural) (f : Fin x.val → ComplexNumber) :
    ∃ Ξ : ChapterIV.RealNumber,
      ChapterIV.definition_48 (definition_68 (definition_69 x .addition f)) Ξ ∧
      definition_69 x .addition (fun n => (definition_68 (f n), ChapterIV.definition_43.zero)) = (Ξ, .zero) :=
  prefixSum_absolute_bound f _ _
abbrev FiniteTriangleInequalityWithAbsoluteValueSum := theorem_287

theorem prefixProduct_absolute {size : Nat} (f : Fin size → ComplexNumber)
    (n : Nat) (hn : n < size) :
    (definition_68 (prefixFold .multiplication f n hn), ChapterIV.definition_43.zero) =
      prefixFold .multiplication (fun i => (definition_68 (f i), ChapterIV.definition_43.zero)) n hn := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (definition_68 (definition_63 (prefixFold .multiplication f n _) (f ⟨n + 1, hn⟩)),
        ChapterIV.definition_43.zero) =
      definition_63 (prefixFold .multiplication (fun i => (definition_68 (f i), ChapterIV.definition_43.zero)) n _)
        (definition_68 (f ⟨n + 1, hn⟩), .zero)
    rw [← ih (by omega), real_pair_mul, theorem_268]

theorem theorem_288 (x : ChapterI.Natural) (f : Fin x.val → ComplexNumber) :
    (definition_68 (definition_69 x .multiplication f), ChapterIV.definition_43.zero) =
      definition_69 x .multiplication (fun n => (definition_68 (f n), ChapterIV.definition_43.zero)) :=
  prefixProduct_absolute f _ _
abbrev AbsoluteValueOfFiniteProduct := theorem_288

theorem prefixProduct_zero_iff {size : Nat} (f : Fin size → ComplexNumber)
    (n : Nat) (hn : n < size) :
    prefixFold .multiplication f n hn = definition_58 ↔
      ∃ i : Fin size, i.val ≤ n ∧ f i = definition_58 := by
  induction n with
  | zero =>
    constructor
    · intro h
      exact ⟨⟨0, hn⟩, Nat.le_refl _, h⟩
    · rintro ⟨i, hi, hf⟩
      have he : i = ⟨0, hn⟩ := Fin.ext (show i.val = 0 by omega)
      change f ⟨0, hn⟩ = definition_58
      rw [← he]
      exact hf
  | succ n ih =>
    change definition_63 (prefixFold .multiplication f n _) (f ⟨n + 1, hn⟩) = _ ↔ _
    rw [theorem_221, ih (by omega)]
    constructor
    · rintro (⟨i, hi, hf⟩ | hf)
      · exact ⟨i, by omega, hf⟩
      · exact ⟨⟨n + 1, hn⟩, Nat.le_refl _, hf⟩
    · rintro ⟨i, hi, hf⟩
      by_cases hle : i.val ≤ n
      · exact Or.inl ⟨i, hle, hf⟩
      · have he : i = ⟨n + 1, hn⟩ := Fin.ext (show i.val = n + 1 by omega)
        exact Or.inr (he ▸ hf)

theorem theorem_289 (x : ChapterI.Natural) (f : Fin x.val → ComplexNumber) :
    definition_69 x .multiplication f = definition_58 ↔ ∃ n, f n = definition_58 := by
  change prefixFold .multiplication f (x.val - 1) _ = _ ↔ _
  rw [prefixProduct_zero_iff]
  constructor
  · rintro ⟨n, _, hn⟩
    exact ⟨n, hn⟩
  · rintro ⟨n, hn⟩
    exact ⟨n, by have := n.isLt; omega, hn⟩
abbrev FiniteProductIsZeroExactlyWhenAFactorIsZero := theorem_289

end Landau.FoundationsOfAnalysis.ChapterV
