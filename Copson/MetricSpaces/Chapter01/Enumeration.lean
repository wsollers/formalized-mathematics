import Copson.MetricSpaces.Chapter01.Sets
import Mathlib.Order.OrderIsoNat
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Rat.Encodable

open Set Function
namespace Copson.MetricSpaces.Chapter01

def p008_l29 {X : Type*} (members : Set X) : Prop :=
  members.Infinite ∧ members.Countable
abbrev DenumerableSet := @p008_l29

private theorem sortedEnumeration {X : Type*} [Infinite X] (code : X → ℕ)
    (unique : Injective code) : ∃ listing : ℕ ≃ X, StrictMono (code ∘ listing) := by
  letI : Infinite (range code) := infinite_coe_iff.mpr (infinite_range_of_injective unique)
  let sorted := Nat.Subtype.orderIsoOfNat (range code)
  refine ⟨sorted.toEquiv.trans (Equiv.ofInjective code unique).symm, ?_⟩
  intro first second earlier
  change code ((Equiv.ofInjective code unique).symm (sorted first)) <
    code ((Equiv.ofInjective code unique).symm (sorted second))
  rw [Equiv.apply_ofInjective_symm unique (sorted first),
    Equiv.apply_ofInjective_symm unique (sorted second)]
  exact sorted.strictMono earlier

theorem p008_l30 {X : Type*} (members : Set X) :
    p008_l29 members ↔ Nonempty (ℕ ≃ members) := by
  constructor
  · rintro ⟨infinite, countable⟩
    letI : Infinite members := infinite_coe_iff.mpr infinite
    letI : Countable members := countable_coe_iff.mpr countable
    obtain ⟨code, injective⟩ := exists_injective_nat members
    obtain ⟨listing, _⟩ := sortedEnumeration code injective
    exact ⟨listing⟩
  · rintro ⟨listing⟩
    exact ⟨infinite_coe_iff.mp (Infinite.of_injective listing listing.injective),
      countable_coe_iff.mp listing.symm.injective.countable⟩
abbrev DenumerableIffListing := @p008_l30

theorem p008_l31 : p008_l29 (Ioc (0 : ℚ) 1) :=
  ⟨Ioc_infinite zero_lt_one, to_countable _⟩
abbrev RationalUnitSlice := p008_l31

-- The second coordinate is at most the first, so distinct rows cannot overlap.
private theorem rowBefore {row position nextRow nextPosition : ℕ}
    (within : position ≤ row) (earlier : row < nextRow) :
    row ^ 2 + position < nextRow ^ 2 + nextPosition := by
  have growth : (row + 1) ^ 2 ≤ nextRow ^ 2 := Nat.pow_le_pow_left earlier 2
  nlinarith

private theorem rowUnique {row position nextRow nextPosition : ℕ}
    (within : position ≤ row) (withinNext : nextPosition ≤ nextRow)
    (same : row ^ 2 + position = nextRow ^ 2 + nextPosition) :
    row = nextRow ∧ position = nextPosition := by
  rcases lt_trichotomy row nextRow with earlier | rfl | later
  · exact False.elim ((rowBefore within earlier).ne same)
  · exact ⟨rfl, Nat.add_left_cancel same⟩
  · exact False.elim ((rowBefore withinNext later).ne same.symm)

theorem p008_l32 :
    ∃ listing : ℕ ≃ Ioc (0 : ℚ) 1, ∀ i j : ℕ, i < j →
      let x := (listing i).val
      let y := (listing j).val
      x.den < y.den ∨ (x.den = y.den ∧ x.num < y.num) := by
  letI := Ioc.infinite (show (0 : ℚ) < 1 by norm_num)
  let code := fun x : Ioc (0 : ℚ) 1 => x.val.den ^ 2 + x.val.num.toNat
  have within (x : Ioc (0 : ℚ) 1) : x.val.num.toNat ≤ x.val.den := by
    have := Rat.num_le_denom_iff.mpr x.property.2
    omega
  have unique : Injective code := by
    intro x y same
    obtain ⟨denominator, numerator⟩ := rowUnique (within x) (within y) same
    have positiveX := Rat.num_pos.mpr x.property.1
    have positiveY := Rat.num_pos.mpr y.property.1
    exact Subtype.ext (Rat.ext (by omega) denominator)
  obtain ⟨listing, sorted⟩ := sortedEnumeration code unique
  refine ⟨listing, fun i j earlier => ?_⟩
  have before := sorted earlier
  simp only [comp_apply, code] at before
  dsimp
  rcases lt_trichotomy (listing i).val.den (listing j).val.den with smaller | same | larger
  · exact .inl smaller
  · right
    rw [same] at before
    exact ⟨same, by omega⟩
  · exact False.elim (not_lt_of_ge (rowBefore (within (listing j)) larger).le before)
abbrev ReducedDenominatorEnumeration := p008_l32

theorem p013_l02 {X ι : Type*} [Infinite ι] [Countable ι]
    (family : ι → Set X) (each : ∀ i, p008_l29 (family i)) :
    p008_l29 (⋃ i, family i) := by
  obtain ⟨i⟩ := (inferInstance : Nonempty ι)
  exact ⟨(each i).1.mono (subset_iUnion family i), countable_iUnion fun j => (each j).2⟩
abbrev DenumerableUnion := @p013_l02

theorem p013_l04 :
    ∃ diagonal : ℕ ≃ ℕ × ℕ, ∀ i j : ℕ, i < j →
      let first := diagonal i
      let second := diagonal j
      first.1 + first.2 < second.1 + second.2 ∨
        (first.1 + first.2 = second.1 + second.2 ∧ first.1 < second.1) := by
  let code := fun pair : ℕ × ℕ => (pair.1 + pair.2) ^ 2 + pair.1
  have unique : Injective code := by
    rintro ⟨i, j⟩ ⟨k, l⟩ same
    obtain ⟨sums, rows⟩ := rowUnique (Nat.le_add_right i j) (Nat.le_add_right k l) same
    exact Prod.ext rows (show j = l by omega)
  obtain ⟨diagonal, sorted⟩ := sortedEnumeration code unique
  refine ⟨diagonal, fun i j earlier => ?_⟩
  have before := sorted earlier
  simp only [comp_apply, code] at before
  dsimp
  rcases lt_trichotomy ((diagonal i).1 + (diagonal i).2)
      ((diagonal j).1 + (diagonal j).2) with smaller | same | larger
  · exact .inl smaller
  · rw [same] at before
    exact .inr ⟨same, by omega⟩
  · exact False.elim (not_lt_of_ge (rowBefore (Nat.le_add_right _ _) larger).le before)
abbrev IncreasingDiagonalEnumeration := p013_l04

theorem p013_l07 {X : Type*} (terms : ℕ → X) (infinite : (range terms).Infinite) :
    ∃ indices : ℕ → ℕ, StrictMono indices ∧ Injective (terms ∘ indices) ∧
      range (terms ∘ indices) = range terms ∧
      ∀ i j, j < indices i → terms j ≠ terms (indices i) := by
  classical
  let firsts := {n : ℕ | ∀ m < n, terms m ≠ terms n}
  have covered : terms '' firsts = range terms := by
    refine Subset.antisymm (image_subset_range _ _) ?_
    rintro value ⟨index, atIndex⟩
    have occurs : ∃ n, terms n = value := ⟨index, atIndex⟩
    exact ⟨Nat.find occurs, fun m earlier same =>
      Nat.find_min occurs earlier (same.trans (Nat.find_spec occurs)), Nat.find_spec occurs⟩
  have many : (terms '' firsts).Infinite := by rw [covered]; exact infinite
  letI : Infinite firsts := infinite_coe_iff.mpr (many.of_image terms)
  let sorted := Nat.Subtype.orderIsoOfNat firsts
  let indices := fun n => (sorted n).val
  have increasing : StrictMono indices := fun _ _ earlier => sorted.strictMono earlier
  have initial : ∀ i j, j < indices i → terms j ≠ terms (indices i) :=
    fun i => (sorted i).property
  refine ⟨indices, increasing, ?_, ?_, initial⟩
  · intro i j same
    rcases lt_trichotomy i j with earlier | equal | later
    · exact False.elim (initial _ _ (increasing earlier) same)
    · exact equal
    · exact False.elim (initial _ _ (increasing later) same.symm)
  · refine Subset.antisymm (range_comp_subset_range _ _) ?_
    rw [← covered]
    rintro _ ⟨index, first, rfl⟩
    obtain ⟨n, equality⟩ := sorted.surjective ⟨index, first⟩
    exact ⟨n, congrArg terms (congrArg Subtype.val equality)⟩
abbrev RemoveRepeatedTerms := @p013_l07

theorem p013_l12 (n : ℤ) :
    BijOn (fun q : ℚ => q + n) (Ioc 0 1) (Ioc n (n + 1)) ∧
    p008_l29 (Ioc (n : ℚ) (n + 1)) := by
  refine ⟨⟨?_, ?_, ?_⟩, Ioc_infinite (by linarith), to_countable _⟩
  · rintro x ⟨lower, upper⟩
    exact ⟨by linarith, by linarith⟩
  · exact fun _ _ _ _ equal => add_right_cancel equal
  · rintro x ⟨lower, upper⟩
    exact ⟨x - n, ⟨by linarith, by linarith⟩, sub_add_cancel _ _⟩
abbrev TranslatedRationalSlice := p013_l12

def alternatingTranslation : ℕ ≃ ℤ where
  toFun i := if i % 2 = 0 then -((i / 2 : ℕ) : ℤ) else ((i / 2 : ℕ) : ℤ) + 1
  invFun n := if 0 < n then (2 * n - 1).toNat else (-2 * n).toNat
  left_inv := by intro i; dsimp only; split_ifs <;> omega
  right_inv := by intro n; dsimp only; split_ifs <;> omega

theorem p013_l17 :
    (⋃ n : ℤ, Ioc (n : ℚ) (n + 1)) = univ ∧
    (⋃ i : ℕ, Ioc (alternatingTranslation i : ℚ) (alternatingTranslation i + 1)) = univ ∧
    p008_l29 (univ : Set ℚ) := by
  have cover : (⋃ n : ℤ, Ioc (n : ℚ) (n + 1)) = univ := by
    apply eq_univ_of_forall
    intro x
    apply mem_iUnion.mpr
    refine ⟨⌈x⌉ - 1, ?_⟩
    rw [mem_Ioc, Int.cast_sub, Int.cast_one]
    constructor <;> linarith [Int.ceil_lt_add_one x, Int.le_ceil x]
  let slice := fun n : ℤ => Ioc (n : ℚ) (n + 1)
  have listed : (⋃ i : ℕ, slice (alternatingTranslation i)) = univ :=
    (alternatingTranslation.surjective.iUnion_comp slice).trans cover
  refine ⟨cover, listed, ?_⟩
  rw [← listed]
  exact p013_l02 _ fun i => (p013_l12 (alternatingTranslation i)).2
abbrev RationalCoverAndCountability := p013_l17

end Copson.MetricSpaces.Chapter01
