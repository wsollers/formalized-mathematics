import Lebl.BasicAnalysis1.Chapter01.OrderedFields
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ENat.Lattice
import Mathlib.Data.Set.Countable
import Mathlib.Data.Sum.Order
import Mathlib.Tactic.Ring

namespace Lebl.BasicAnalysis1.Chapter01
open Set
variable {S : Type*} [LinearOrder S] {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

theorem exercise_1_1_1 {x y z : F} (hx : x < 0) (h : y < z) : x * z < x * y :=
  mul_lt_mul_of_neg_left h hx
abbrev NegativeMultiplier := @exercise_1_1_1

private theorem finiteEnds (A : Set S) (hf : A.Finite) (hn : A.Nonempty) :
    (∃ a, IsLeast A a) ∧ (∃ b, IsGreatest A b) := by
  revert hn
  refine Set.Finite.induction_on (motive := fun s _ => s.Nonempty →
    (∃ a, IsLeast s a) ∧ (∃ b, IsGreatest s b)) A hf (by simp) ?_
  intro x s _ _ ih _
  rcases s.eq_empty_or_nonempty with rfl | hs
  · rw [insert_empty_eq]
    exact ⟨⟨x, isLeast_singleton⟩, ⟨x, isGreatest_singleton⟩⟩
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := ih hs
  exact ⟨⟨_, ha.insert x⟩, ⟨_, hb.insert x⟩⟩

theorem exercise_1_1_2 (A : Set S) (hf : A.Finite) (hn : A.Nonempty) :
    p024_l10 A ∧ (∃ a ∈ A, IsGLB A a) ∧ ∃ b ∈ A, IsLUB A b := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := finiteEnds A hf hn
  exact ⟨⟨⟨b, hb.2⟩, ⟨a, ha.2⟩⟩, ⟨a, ha.1, ha.isGLB⟩, ⟨b, hb.1, hb.isLUB⟩⟩
abbrev FiniteExtremaByInduction := @exercise_1_1_2

theorem exercise_1_1_3 {x y : F} (hx : 0 < x) (h : x < y) : x ^ 2 < y ^ 2 := by
  nlinarith
abbrev SquareStrictlyIncreasing := @exercise_1_1_3

theorem exercise_1_1_4 {A B : Set S} {a b c d : S} (hn : A.Nonempty) (h : A ⊆ B)
    (ha : IsGLB B a) (hb : IsGLB A b) (hc : IsLUB A c) (hd : IsLUB B d) :
    a ≤ b ∧ b ≤ c ∧ c ≤ d := by
  obtain ⟨x, hx⟩ := hn
  exact ⟨hb.2 (fun _ hy => ha.1 (h hy)), (hb.1 hx).trans (hc.1 hx),
    hc.2 (fun _ hy => hd.1 (h hy))⟩
abbrev InclusionBoundsChain := @exercise_1_1_4

theorem exercise_1_1_5 {A : Set S} {b : S} (hu : b ∈ upperBounds A) (hb : b ∈ A) :
    IsLUB A b := ⟨hu, fun _ h => h hb⟩
abbrev AttainedUpperBound := @exercise_1_1_5

theorem exercise_1_1_6 {A : Set S} {b : S} (hn : A.Nonempty) (hs : IsLUB A b) (h : b ∉ A) :
    ∃ B ⊆ A, B.Countable ∧ B.Infinite := by
  apply Set.Infinite.exists_subset_countable_infinite
  intro hf
  obtain ⟨_, _, c, hc, hsup⟩ := exercise_1_1_2 A hf hn
  exact h ((hsup.unique hs) ▸ hc)
abbrev CountablyManyBelowMissingSup := @exercise_1_1_6

-- The index n encodes the positive integer n + 1. Put the first index last.
private def rank : ℕ → ℕ∞
  | 0 => ⊤
  | n + 1 => n

private theorem rank_inj : Function.Injective rank := by
  rintro (_ | n) (_ | m) h
  · rfl
  · exact ((ENat.coe_ne_top m) h.symm).elim
  · exact ((ENat.coe_ne_top n) h).elim
  · exact congrArg Nat.succ (ENat.coe_inj.mp h)

theorem exercise_1_1_7 :
    ∃ o : LinearOrder ℕ, ∃ A : Set ℕ, A.Nonempty ∧ A ⊂ univ ∧ @IsLUB ℕ o.toLE A 0 ∧ 0 ∉ A := by
  let o := LinearOrder.lift' rank rank_inj
  refine ⟨o, range Nat.succ, ⟨1, 0, rfl⟩, ⟨subset_univ _, ?_⟩, ⟨?_, ?_⟩, by simp⟩
  · intro h
    have := h (mem_univ 0)
    simp at this
  · rintro _ ⟨n, rfl⟩
    exact (ENat.coe_lt_top n).le
  · rintro (_ | n) h
    · exact le_rfl (a := rank 0)
    · have e : ((n + 1 : ℕ) : ℕ∞) ≤ n := h ⟨n + 1, rfl⟩
      exact ((Nat.not_succ_le_self n) (ENat.coe_le_coe.mp e)).elim
abbrev FirstNaturalLast := exercise_1_1_7

private abbrev Tables := (ZMod 3 → ZMod 3 → ZMod 3) × (ZMod 3 → ZMod 3 → ZMod 3)

private def fieldTables (t : Tables) : Prop :=
  ∃ (K : Type) (_ : Field K) (e : K ≃ ZMod 3), e 0 = 0 ∧ e 1 = 1 ∧
    ∀ x y, t.1 (e x) (e y) = e (x + y) ∧ t.2 (e x) (e y) = e (x * y)

private theorem threeLabels (x : ZMod 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  revert x
  decide

private theorem forcedTables {K : Type} [Field K] (e : K ≃ ZMod 3) (h0 : e 0 = 0)
    (h1 : e 1 = 1) (x y : K) : e (x + y) = e x + e y ∧ e (x * y) = e x * e y := by
  let t := e.symm 2
  have ht : e t = 2 := e.apply_symm_apply _
  have cases3 (z : K) : z = 0 ∨ z = 1 ∨ z = t := by
    rcases threeLabels (e z) with h | h | h
    · exact .inl (e.injective (h.trans h0.symm))
    · exact .inr (.inl (e.injective (h.trans h1.symm)))
    · exact .inr (.inr (e.injective (h.trans ht.symm)))
  have ht0 : t ≠ 0 := fun he => (by decide : (2 : ZMod 3) ≠ 0) (ht.symm.trans ((congrArg e he).trans h0))
  have ht1 : t ≠ 1 := fun he => (by decide : (2 : ZMod 3) ≠ 1) (ht.symm.trans ((congrArg e he).trans h1))
  have ha : t + 1 = 0 := by
    rcases cases3 (t + 1) with h | h | h
    · exact h
    · exact (ht0 (add_right_cancel (h.trans (zero_add 1).symm))).elim
    · exact (one_ne_zero (add_left_cancel (h.trans (add_zero t).symm))).elim
  have hn : t = -1 := eq_neg_of_add_eq_zero_left ha
  have hb : (1 : K) + 1 = t := by
    rcases cases3 (1 + 1) with h | h | h
    · exact (ht1 (add_right_cancel (ha.trans h.symm))).elim
    · exact (one_ne_zero (add_left_cancel (h.trans (add_zero 1).symm))).elim
    · exact h
  have hc : t + t = 1 := calc
    _ = t + (1 + 1) := congrArg (t + ·) hb.symm
    _ = 1 := by rw [← add_assoc, ha, zero_add]
  have hd : t * t = 1 := by rw [hn]; simp
  rcases cases3 x with rfl | rfl | rfl <;> rcases cases3 y with rfl | rfl | rfl <;>
    simp only [h0, h1, ht, zero_mul, mul_zero, one_mul, mul_one, zero_add, add_zero,
      ha, show 1 + t = 0 by rw [add_comm, ha], hb, hc, hd] <;> decide

theorem exercise_1_1_8_a : ∃! t : Tables, fieldTables t := by
  letI : Fact (Nat.Prime 3) := ⟨by decide⟩
  refine ⟨((· + ·), (· * ·)), ⟨ZMod 3, inferInstance, Equiv.refl _, rfl, rfl,
    fun _ _ => ⟨rfl, rfl⟩⟩, ?_⟩
  rintro t ⟨K, k, e, h0, h1, ht⟩
  letI := k
  apply Prod.ext <;> funext a b <;>
    obtain ⟨x, rfl⟩ := e.surjective a <;> obtain ⟨y, rfl⟩ := e.surjective b
  · exact (ht x y).1.trans (forcedTables e h0 h1 x y).1
  · exact (ht x y).2.trans (forcedTables e h0 h1 x y).2
abbrev UniqueThreeElementFieldTables := exercise_1_1_8_a

theorem exercise_1_1_8_b (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    ¬ Nonempty (K ≃ ZMod 3) := by
  rintro ⟨e⟩
  haveI := Finite.of_injective e e.injective
  exact _root_.not_finite K
abbrev NoOrderedThreeElementField := exercise_1_1_8_b

theorem exercise_1_1_9 {A B : Set S} {s : S} (hs : IsLUB A s) (h : B ⊆ A)
    (hc : ∀ a ∈ A, ∃ b ∈ B, a ≤ b) : IsLUB B s := by
  refine ⟨fun _ hb => hs.1 (h hb), fun _ hu => hs.2 ?_⟩
  intro a ha
  obtain ⟨b, hb, hab⟩ := hc a ha
  exact hab.trans (hu hb)
abbrev CofinalSubsetSupremum := @exercise_1_1_9

abbrev Word := List (Fin 26)

theorem p028_l08 :
    ([0,0] : Word) < [0,0,0] ∧ ([0,0,0] : Word) < [3,14,6] ∧
      ([3,14,6] : Word) < [3,14,14,17] ∧
      ([0] : Word) ∈ range (fun w : Word => (0 : Fin 26) :: w) ∧
      ([0,1,2,3] : Word) ∈ range (fun w : Word => (0 : Fin 26) :: w) :=
  ⟨by decide, by decide, by decide, ⟨[], rfl⟩, ⟨[1,2,3], rfl⟩⟩
abbrev DictionaryExamples := p028_l08

private theorem longerWord (w : Word) : w < w ++ [0] := by
  induction w with
  | nil => exact List.Lex.nil
  | cons a w ih => exact List.Lex.cons ih

theorem exercise_1_1_10 :
    IsLUB (range (fun w : Word => (0 : Fin 26) :: w)) ([1] : Word) := by
  constructor
  · rintro _ ⟨w, rfl⟩
    exact le_of_lt (List.Lex.rel (by decide : (0 : Fin 26) < 1))
  · rintro (_ | ⟨a, w⟩) hu
    · exact (not_le_of_gt (show ([] : Word) < [0] from List.Lex.nil) (hu ⟨[], rfl⟩)).elim
    · rcases lt_trichotomy a 1 with h | rfl | h
      · have : a = 0 := by omega
        subst a
        exact (not_le_of_gt (show (0 : Fin 26) :: w < 0 :: (w ++ [0]) from
          List.Lex.cons (longerWord w)) (hu ⟨w ++ [0], rfl⟩)).elim
      · cases w
        · exact le_rfl
        · exact le_of_lt (List.Lex.cons List.Lex.nil)
      · exact le_of_lt (List.Lex.rel h)
abbrev DictionarySupremumB := exercise_1_1_10

theorem exercise_1_1_11_a {x y z w : F} (h : x ≤ y) (k : z ≤ w) :
    x + z ≤ y + w := add_le_add h k
abbrev WeakAdditiveComparison := @exercise_1_1_11_a

theorem exercise_1_1_11_b {x y z w : F} (h : x < y) (k : z ≤ w) :
    x + z < y + w := add_lt_add_of_lt_of_le h k
abbrev MixedAdditiveComparison := @exercise_1_1_11_b

theorem exercise_1_1_12 (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    ∃ A : Set K, A.Countable ∧ A.Infinite :=
  ⟨range (Nat.cast : ℕ → K), countable_range _, infinite_range_of_injective Nat.cast_injective⟩
abbrev CountableCopyOfNaturals := exercise_1_1_12

theorem exercise_1_1_13 :
    Nonempty (LinearOrder ℕ∞) ∧ (∀ n m : ℕ, (n : ℕ∞) ≤ m ↔ n ≤ m) ∧
    (∀ n : ℕ, (n : ℕ∞) < ⊤) ∧ (∀ A : Set ℕ∞, IsLUB A (sSup A)) ∧
    IsLUB (∅ : Set ℕ∞) 0 :=
  ⟨⟨inferInstance⟩, fun _ _ => ENat.coe_le_coe, ENat.coe_lt_top, isLUB_sSup,
    by simpa using (isLUB_sSup (∅ : Set ℕ∞))⟩
abbrev CompletedNaturalsSuprema := exercise_1_1_13

abbrev TwoChains := ℕ ⊕ₗ ℕᵒᵈ
def rising (k : ℕ) : TwoChains := toLex (Sum.inl k)
def falling (k : ℕ) : TwoChains := toLex (Sum.inr (OrderDual.toDual k))

theorem exercise_1_1_14_a :
    Nonempty (LinearOrder TwoChains) ∧ StrictMono rising ∧ StrictAnti falling ∧
    ∀ j k, rising j < falling k :=
  ⟨⟨inferInstance⟩, fun _ _ h => Sum.Lex.inl_lt_inl_iff.mpr h,
    fun _ _ h => Sum.Lex.inr_lt_inr_iff.mpr h, fun _ _ => Sum.Lex.inl_lt_inr _ _⟩
abbrev OpposedChainsOrder := exercise_1_1_14_a

theorem exercise_1_1_14_b (A : Set TwoChains) : p024_l10 A := by
  refine ⟨⟨falling 0, ?_⟩, ⟨rising 0, ?_⟩⟩
  · rintro (k | k) _
    · exact (Sum.Lex.inl_lt_inr _ _).le
    · exact Sum.Lex.inr_le_inr_iff.mpr (Nat.zero_le _)
  · rintro (k | k) _
    · exact Sum.Lex.inl_le_inl_iff.mpr (Nat.zero_le _)
    · exact (Sum.Lex.inl_lt_inr _ _).le
abbrev OpposedChainsBounded := exercise_1_1_14_b

theorem exercise_1_1_14_c :
    p024_l10 (range rising) ∧ ¬ ∃ b, IsLUB (range rising) b := by
  refine ⟨exercise_1_1_14_b _, ?_⟩
  obtain ⟨_, hr, hf, hc⟩ := exercise_1_1_14_a
  rintro ⟨(k | k), h⟩
  · exact (hr (Nat.lt_succ_self k)).not_ge (h.1 ⟨k + 1, rfl⟩)
  · let j := OrderDual.ofDual k
    apply (hf (Nat.lt_succ_self j)).not_ge
    apply h.2
    rintro _ ⟨i, rfl⟩
    exact (hc _ _).le
abbrev MissingCutBetweenChains := exercise_1_1_14_c

end Lebl.BasicAnalysis1.Chapter01
