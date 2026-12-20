import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Data.PNat.Basic
import Mathlib.Data.PNat.Equiv
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.SetTheory.Cardinal.Rat
import Mathlib.Tactic.NormNum

/-! The enumeration in Figure 4, keeping the order within each diagonal.
The internal rank and the offsets of both coordinates start at zero. -/

namespace Lebl.BasicAnalysis1.Chapter00

open Function Set

def diagonalStart : ℕ → ℕ
  | 0 => 0
  | n + 1 => diagonalStart n + n + 1

def pairRank (p : ℕ × ℕ) := diagonalStart (p.1 + p.2) + p.1

private theorem earlierDiagonal {a b c d : ℕ} (h : a + b < c + d) :
    pairRank (a, b) < pairRank (c, d) := by
  have mono : StrictMono diagonalStart :=
    strictMono_nat_of_lt_succ fun n => by rw [diagonalStart]; omega
  have hl := mono.monotone (show a + b + 1 ≤ c + d from h)
  rw [diagonalStart] at hl
  change diagonalStart (a + b) + a < diagonalStart (c + d) + c
  omega

theorem p018_l24 : Bijective pairRank := by
  constructor
  · rintro ⟨a,b⟩ ⟨c,d⟩ he
    rcases lt_trichotomy (a+b) (c+d) with h | h | h
    · exact ((earlierDiagonal h).ne he).elim
    · change diagonalStart (a+b) + a = diagonalStart (c+d) + c at he
      rw [h] at he
      exact Prod.ext (by dsimp; omega) (by dsimp; omega)
    · exact ((earlierDiagonal h).ne he.symm).elim
  · intro k
    induction k with
    | zero => exact ⟨(0,0), rfl⟩
    | succ k ih =>
      obtain ⟨⟨a,b⟩, he⟩ := ih
      rw [← he]
      cases b with
      | zero => exact ⟨(0,a+1), by simp [pairRank, diagonalStart]⟩
      | succ b =>
        refine ⟨(a+1,b), ?_⟩
        change diagonalStart (a+1+b) + (a+1) = diagonalStart (a+(b+1)) + a + 1
        rw [show a+1+b = a+(b+1) by omega, add_assoc]

abbrev DiagonalRankIsBijective := p018_l24

noncomputable def example_0_3_31 : ℕ+ ≃ ℕ+ × ℕ+ :=
  Equiv.pnatEquivNat.trans ((Equiv.ofBijective pairRank p018_l24).symm.trans
    (Equiv.prodCongr Equiv.pnatEquivNat.symm Equiv.pnatEquivNat.symm))

noncomputable abbrev PositivePairEnumeration := example_0_3_31

theorem p018_l26 :
    example_0_3_31 1 = (1,1) ∧ example_0_3_31 2 = (1,2) ∧
    example_0_3_31 3 = (2,1) ∧ example_0_3_31 4 = (1,3) ∧
    example_0_3_31 5 = (2,2) ∧ example_0_3_31 6 = (3,1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply example_0_3_31.symm.injective <;>
    rw [Equiv.symm_apply_apply] <;> rfl

abbrev FirstThreeDiagonals := p018_l26

noncomputable def diagonalFraction (n : ℕ) : ℚ :=
  let p := example_0_3_31 (Equiv.pnatEquivNat.symm n)
  (p.1.val : ℚ) / (p.2.val : ℚ)

theorem p018_l29 (q : ℚ) :
    0 < q ↔ ∃! n, diagonalFraction n = q ∧ ∀ m < n, diagonalFraction m ≠ q := by
  constructor
  · intro hq
    have hnum := Rat.num_nonneg.mpr hq.le
    have hne := mt Rat.zero_iff_num_zero.mpr hq.ne'
    let p : ℕ+ × ℕ+ := (⟨q.num.toNat, by omega⟩, ⟨q.den, q.den_pos⟩)
    have ex : ∃ n, diagonalFraction n = q := by
      refine ⟨Equiv.pnatEquivNat (example_0_3_31.symm p), ?_⟩
      simp only [diagonalFraction, Equiv.symm_apply_apply, Equiv.apply_symm_apply]
      change (q.num.toNat : ℚ) / (q.den : ℚ) = q
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hnum, Rat.num_div_den]
    refine ⟨Nat.find ex, ⟨Nat.find_spec ex, fun _ hm => Nat.find_min ex hm⟩, ?_⟩
    rintro k ⟨hk, hmin⟩
    exact le_antisymm (le_of_not_gt fun h => hmin _ h (Nat.find_spec ex)) (Nat.find_min' ex hk)
  · rintro ⟨n, ⟨rfl, _⟩, _⟩
    let p := example_0_3_31 (Equiv.pnatEquivNat.symm n)
    exact div_pos (Nat.cast_pos.mpr p.1.2) (Nat.cast_pos.mpr p.2.2)

abbrev FirstOccurrenceOfPositiveFraction := p018_l29

abbrev FreshRank := {n : ℕ // ∀ m < n, diagonalFraction m ≠ diagonalFraction n}

noncomputable def signedFraction : Option (FreshRank ⊕ FreshRank) → ℚ
  | none => 0
  | some (.inl i) => diagonalFraction i
  | some (.inr i) => -diagonalFraction i

theorem p018_l30 : Bijective signedFraction := by
  have pos (i : FreshRank) : 0 < diagonalFraction i := by
    let p := example_0_3_31 (Equiv.pnatEquivNat.symm i)
    exact div_pos (Nat.cast_pos.mpr p.1.2) (Nat.cast_pos.mpr p.2.2)
  have inj (i j : FreshRank) (h : diagonalFraction i = diagonalFraction j) : i = j := by
    apply Subtype.ext
    exact ((p018_l29 _).mp (pos j)).unique
      ⟨h, by rw [← h]; exact i.2⟩ ⟨rfl, j.2⟩
  have cover (q : ℚ) (hq : 0 < q) : ∃ i : FreshRank, diagonalFraction i = q := by
    obtain ⟨n, ⟨hn, hmin⟩, _⟩ := (p018_l29 q).mp hq
    exact ⟨⟨n, by rwa [hn]⟩, hn⟩
  constructor
  · rintro (_ | (i | i)) (_ | (j | j)) h
    · rfl
    · exact ((pos j).ne h).elim
    · exact ((neg_neg_of_pos (pos j)).ne' h).elim
    · exact ((pos i).ne' h).elim
    · rw [inj i j h]
    · exact ((lt_trans (neg_neg_of_pos (pos j)) (pos i)).ne' h).elim
    · exact ((neg_neg_of_pos (pos i)).ne h).elim
    · exact ((lt_trans (neg_neg_of_pos (pos i)) (pos j)).ne h).elim
    · change -diagonalFraction i = -diagonalFraction j at h
      rw [inj i j (neg_injective h)]
  · intro q
    rcases lt_trichotomy q 0 with h | h | h
    · obtain ⟨i, hi⟩ := cover (-q) (neg_pos.mpr h)
      exact ⟨some (.inr i), by rw [signedFraction, hi, neg_neg]⟩
    · exact ⟨none, h.symm⟩
    · obtain ⟨i, hi⟩ := cover q h
      exact ⟨some (.inl i), hi⟩

abbrev SignedListWithoutRepeatedFractions := p018_l30

theorem p018_l31 :
    diagonalFraction 0 = 1 ∧ diagonalFraction 1 = 1/2 ∧ diagonalFraction 2 = 2 ∧
    diagonalFraction 3 = 1/3 ∧ diagonalFraction 4 = diagonalFraction 0 ∧
    diagonalFraction 5 = 3 ∧ diagonalFraction 6 = 1/4 ∧ diagonalFraction 7 = 2/3 := by
  have entry (i a b : ℕ) (h : pairRank (a,b) = i) :
      diagonalFraction i = ((a + 1 : ℕ) : ℚ) / ((b + 1 : ℕ) : ℚ) := by
    have hp : example_0_3_31 (Equiv.pnatEquivNat.symm i) = (a.succPNat, b.succPNat) := by
      apply example_0_3_31.symm.injective
      rw [Equiv.symm_apply_apply, ← h] <;> rfl
    rw [diagonalFraction, hp] <;> rfl
  norm_num [entry 0 0 0 rfl, entry 1 0 1 rfl, entry 2 1 0 rfl, entry 3 0 2 rfl,
    entry 4 1 1 rfl, entry 5 2 0 rfl, entry 6 0 3 rfl, entry 7 1 2 rfl]

abbrev FirstFractionDiagonalsAndRepetition := p018_l31

theorem example_0_3_32 :
    Countable ℚ ∧ ∀ q : ℚ, q = 0 ∨ ∃ n, q = diagonalFraction n ∨ q = -diagonalFraction n := by
  refine ⟨p018_l30.surjective.countable, fun q => ?_⟩
  rcases lt_trichotomy q 0 with h | h | h
  · obtain ⟨n, ⟨he, _⟩, _⟩ := (p018_l29 (-q)).mp (neg_pos.mpr h)
    exact Or.inr ⟨n, Or.inr (by rw [he, neg_neg])⟩
  · exact Or.inl h
  · obtain ⟨n, ⟨he, _⟩, _⟩ := (p018_l29 q).mp h
    exact Or.inr ⟨n, Or.inl he.symm⟩

abbrev CountableSignedRationals := example_0_3_32

theorem exercise_0_3_19 :
    ∃ A : ℕ+ → Set ℕ, Injective A ∧ (∀ n, (A n).Finite) ∧ (⋃ n, A n).Infinite := by
  let A := fun n : ℕ+ => ({Equiv.pnatEquivNat n} : Set ℕ)
  have hall : (⋃ n, A n) = univ := by
    apply Set.eq_univ_iff_forall.mpr
    intro n
    exact mem_iUnion.mpr ⟨Equiv.pnatEquivNat.symm n,
      (Equiv.pnatEquivNat.apply_symm_apply n).symm⟩
  exact ⟨A, fun _ _ h => Equiv.pnatEquivNat.injective (singleton_injective h),
    fun _ => finite_singleton _, by rw [hall]; exact infinite_univ⟩

abbrev InfiniteUnionOfDistinctSingletons := exercise_0_3_19

theorem exercise_0_3_20 :
    ∃ A : ℕ+ → Set ℕ, Injective A ∧ (∀ n, (A n).Infinite) ∧
      (∀ j k, (A j ∩ A k).Infinite) ∧ (⋂ j, A j).Nonempty ∧ (⋂ j, A j).Finite := by
  let A := fun n : ℕ+ => ({0} ∪ Ici (n : ℕ) : Set ℕ)
  have pair (j k : ℕ+) : (A j ∩ A k).Infinite :=
    (Set.Ici_infinite (max (j : ℕ) (k : ℕ))).mono fun x hx => by
      change max (j : ℕ) (k : ℕ) ≤ x at hx
      exact ⟨Or.inr (le_trans (le_max_left _ _) hx), Or.inr (le_trans (le_max_right _ _) hx)⟩
  have recover {j k : ℕ+} (h : A j = A k) : (k : ℕ) ≤ (j : ℕ) := by
    have hj : (j : ℕ) ∈ A k := h ▸ (show (j : ℕ) ∈ A j from Or.inr (mem_Ici.mpr le_rfl))
    exact Or.resolve_left hj j.2.ne'
  have all : (⋂ j, A j) = {0} := by
    ext n
    constructor
    · intro hn
      have h : n = 0 ∨ n + 1 ≤ n := mem_iInter.mp hn ⟨n+1, Nat.succ_pos n⟩
      exact h.resolve_right (Nat.not_succ_le_self n)
    · intro hn
      exact mem_iInter.mpr fun _ => Or.inl hn
  refine ⟨A, fun _ _ h => PNat.coe_injective (le_antisymm (recover h.symm) (recover h)),
    fun j => (Set.Ici_infinite (j : ℕ)).mono (fun _ h => Or.inr h), pair, ?_, ?_⟩
  · rw [all]; exact singleton_nonempty _
  · rw [all]; exact finite_singleton _

abbrev InfinitePairIntersectionsWithSingletonCore := exercise_0_3_20

end Lebl.BasicAnalysis1.Chapter00
