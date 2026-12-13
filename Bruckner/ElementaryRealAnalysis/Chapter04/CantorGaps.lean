import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Set.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Instances.CantorSet
import Mathlib.Topology.Order.IntermediateValue

/-! ## §4.3 — Exercise 4.3.23: the deleted middle thirds (PDF 257)

Read a finite word from the outside in: `false` selects the left third,
`true` the right third. A word of length `n` locates a gap at stage `n + 1`.
Note 75 (PDF 282–283) is treated alongside part (b); index zero denotes
the first digit after the ternary point.
-/

namespace Bruckner.ElementaryRealAnalysis.Chapter04

open Set Filter
open scoped Topology

noncomputable section

abbrev p257_l20 : Set ℝ := Ioo 0 1 \ cantorSet

abbrev CantorGapOpenSet := p257_l20

/-- The position of `t` in the copy of the unit interval selected by `w`. -/
def cantorGapPoint : List Bool → ℝ → ℝ
  | [], t => t
  | b :: w, t => ((if b then 2 else 0) + cantorGapPoint w t) / 3

abbrev CantorGapPoint := cantorGapPoint

def cantorGapInterval (w : List Bool) : Set ℝ :=
  Ioo (cantorGapPoint w (1 / 3)) (cantorGapPoint w (2 / 3))

abbrev CantorGapInterval := cantorGapInterval

def cantorGapStage (n : ℕ) : Set (Set ℝ) :=
  range (fun v : List.Vector Bool n => CantorGapInterval v.val)

abbrev CantorGapStage := cantorGapStage

private def shrink (b : Bool) (t : ℝ) : ℝ := ((if b then 2 else 0) + t) / 3

private lemma shrink_inj {b c : Bool} {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) 1) (h : shrink b s = shrink c t) : b = c ∧ s = t := by
  obtain ⟨hs₀, hs₁⟩ := hs
  obtain ⟨ht₀, ht₁⟩ := ht
  cases b <;> cases c <;> simp [shrink] at h ⊢ <;> linarith

private lemma shrink_pre (n : ℕ) (b : Bool) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    shrink b t ∈ preCantorSet (n + 1) ↔ t ∈ preCantorSet n := by
  rw [preCantorSet_succ]
  constructor
  · rintro (⟨s, hs, he⟩ | ⟨s, hs, he⟩)
    · have e : shrink false s = shrink b t := by simpa [shrink] using he
      exact (shrink_inj (preCantorSet_subset_unitInterval hs) ht e).2 ▸ hs
    · have e : shrink true s = shrink b t := he
      exact (shrink_inj (preCantorSet_subset_unitInterval hs) ht e).2 ▸ hs
  · intro h
    cases b
    · exact Or.inl ⟨t, h, by simp [shrink]⟩
    · exact Or.inr ⟨t, h, rfl⟩

private lemma gap_cons (b : Bool) (w : List Bool) (x : ℝ) :
    x ∈ CantorGapInterval (b :: w) ↔ ∃ t ∈ CantorGapInterval w, shrink b t = x := by
  simp only [CantorGapInterval, cantorGapInterval, cantorGapPoint, mem_Ioo, shrink]
  constructor
  · rintro ⟨hl, hr⟩
    exact ⟨3 * x - (if b then 2 else 0), ⟨by linarith, by linarith⟩, by ring⟩
  · rintro ⟨t, ⟨hl, hr⟩, rfl⟩
    exact ⟨by linarith, by linarith⟩

private lemma loss_zero (x : ℝ) :
    x ∈ preCantorSet 0 \ preCantorSet 1 ↔ x ∈ CantorGapInterval [] := by
  rw [Set.mem_sdiff, preCantorSet_zero, preCantorSet_succ 0, preCantorSet_zero]
  change x ∈ Icc (0 : ℝ) 1 ∧ _ ↔ x ∈ Ioo (1 / 3 : ℝ) (2 / 3)
  constructor
  · rintro ⟨⟨h₀, h₁⟩, hout⟩
    constructor
    · by_contra! h
      exact hout (Or.inl ⟨3 * x, ⟨by linarith, by linarith⟩, by ring⟩)
    · by_contra! h
      exact hout (Or.inr ⟨3 * x - 2, ⟨by linarith, by linarith⟩, by ring⟩)
  · rintro ⟨hl, hr⟩
    refine ⟨⟨by linarith, by linarith⟩, ?_⟩
    rintro (⟨t, ⟨h₀, h₁⟩, he⟩ | ⟨t, ⟨h₀, h₁⟩, he⟩) <;> linarith

private lemma loss_iff (n : ℕ) (x : ℝ) :
    x ∈ preCantorSet n \ preCantorSet (n + 1) ↔
      ∃ w : List Bool, w.length = n ∧ x ∈ CantorGapInterval w := by
  induction n generalizing x with
  | zero =>
    rw [loss_zero]
    simp
  | succ n ih =>
    constructor
    · rintro ⟨hx, hout⟩
      obtain ⟨b, t, ht, rfl⟩ : ∃ (b : Bool) (t : ℝ), t ∈ preCantorSet n ∧ shrink b t = x := by
        rw [preCantorSet_succ] at hx
        rcases hx with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
        · exact ⟨false, t, ht, by simp [shrink]⟩
        · exact ⟨true, t, ht, rfl⟩
      have ht' : t ∉ preCantorSet (n + 1) := fun h =>
        hout ((shrink_pre (n + 1) b (preCantorSet_subset_unitInterval ht)).mpr h)
      obtain ⟨w, hw, hg⟩ := (ih t).mp ⟨ht, ht'⟩
      exact ⟨b :: w, by simp [hw], (gap_cons b w _).mpr ⟨t, hg, rfl⟩⟩
    · rintro ⟨w, hw, hg⟩
      obtain ⟨b, v, rfl, hv⟩ := List.length_eq_succ_iff.mp hw
      obtain ⟨t, ht, rfl⟩ := (gap_cons b v x).mp hg
      obtain ⟨hin, hout⟩ := (ih t).mpr ⟨v, hv, ht⟩
      have hu := preCantorSet_subset_unitInterval hin
      exact ⟨(shrink_pre n b hu).mpr hin, fun h => hout ((shrink_pre (n + 1) b hu).mp h)⟩

private lemma point_inside (w : List Bool) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    cantorGapPoint w t ∈ Ioo (0 : ℝ) 1 := by
  induction w with
  | nil => exact ht
  | cons b w ih =>
    obtain ⟨hl, hr⟩ := ih
    cases b <;> simp only [cantorGapPoint, mem_Ioo, Bool.false_eq_true, ↓reduceIte] <;>
      constructor <;> linarith

private lemma point_strict (w : List Bool) : StrictMono (cantorGapPoint w) := by
  intro s t h
  induction w with
  | nil => exact h
  | cons b w ih =>
    simp only [cantorGapPoint]
    linarith

private lemma gap_lt (w : List Bool) :
    cantorGapPoint w (1 / 3) < cantorGapPoint w (2 / 3) := by
  exact point_strict w (by norm_num)

private lemma gap_inj : Function.Injective CantorGapInterval := by
  have inside (w : List Bool) := point_inside w (show (1 / 3 : ℝ) ∈ Ioo 0 1 by norm_num)
  have hne (b : Bool) (w : List Bool) : cantorGapPoint (b :: w) (1 / 3) ≠ 1 / 3 := by
    obtain ⟨hl, hr⟩ := inside w
    intro he
    cases b <;> norm_num [cantorGapPoint] at he <;> linarith
  have inj : Function.Injective (fun w => cantorGapPoint w (1 / 3)) := by
    intro u
    induction u with
    | nil =>
      intro v he
      cases v with
      | nil => rfl
      | cons c v => exact (hne c v he.symm).elim
    | cons b u ih =>
      intro v he
      cases v with
      | nil => exact (hne b u he).elim
      | cons c v =>
        have eq := shrink_inj (b := b) (c := c) (Ioo_subset_Icc_self (inside u))
          (Ioo_subset_Icc_self (inside v)) he
        rw [eq.1, ih eq.2]
  intro u v he
  apply inj
  have e := congrArg sInf he
  simpa only [CantorGapInterval, cantorGapInterval, csInf_Ioo (gap_lt u), csInf_Ioo (gap_lt v)]
    using e

private lemma stage_mem (n : ℕ) (J : Set ℝ) :
    J ∈ CantorGapStage n ↔ ∃ w : List Bool, w.length = n ∧ J = CantorGapInterval w := by
  constructor
  · rintro ⟨⟨w, hw⟩, rfl⟩
    exact ⟨w, hw, rfl⟩
  · rintro ⟨w, hw, rfl⟩
    exact ⟨⟨w, hw⟩, rfl⟩

private lemma all_losses :
    CantorGapOpenSet = ⋃ n : ℕ, preCantorSet n \ preCantorSet (n + 1) := by
  ext x
  rw [mem_iUnion]
  constructor
  · rintro ⟨hx, hout⟩
    by_contra hmiss
    apply hout
    apply mem_iInter.mpr
    intro n
    induction n with
    | zero => exact Ioo_subset_Icc_self hx
    | succ n ih =>
      by_contra hn
      exact hmiss ⟨n, ih, hn⟩
  · rintro ⟨n, hx⟩
    obtain ⟨w, _, hw⟩ := (loss_iff n x).mp hx
    have hl := point_inside w (show (1 / 3 : ℝ) ∈ Ioo 0 1 by norm_num)
    have hr := point_inside w (show (2 / 3 : ℝ) ∈ Ioo 0 1 by norm_num)
    exact ⟨⟨hl.1.trans hw.1, hw.2.trans hr.2⟩, fun hc => hx.2 (mem_iInter.mp hc _)⟩

/-- The union here is `MiddleThirdLosses` of Exercise 4.4.9. At each step
the intervals counted are distinct, not just distinct addresses. -/
theorem p257_l15 (n : ℕ) :
    IsOpen CantorGapOpenSet ∧ CantorGapOpenSet ⊆ Ioo 0 1 ∧
    CantorGapOpenSet = (⋃ m : ℕ, preCantorSet m \ preCantorSet (m + 1)) ∧
    (CantorGapStage n).ncard = 2 ^ n ∧
    ⋃₀ (CantorGapStage n) = preCantorSet n \ preCantorSet (n + 1) := by
  refine ⟨isOpen_Ioo.sdiff isClosed_cantorSet, fun _ h => h.1, all_losses, ?_, ?_⟩
  · have inj : Function.Injective (fun v : List.Vector Bool n => CantorGapInterval v.val) := by
      intro u v h
      exact Subtype.ext (gap_inj h)
    rw [CantorGapStage, cantorGapStage, ncard_range_of_injective inj,
      Nat.card_eq_fintype_card, card_vector, Fintype.card_bool]
  · ext x
    rw [mem_sUnion, loss_iff]
    constructor
    · rintro ⟨J, hJ, hx⟩
      obtain ⟨w, hw, rfl⟩ := (stage_mem n J).mp hJ
      exact ⟨w, hw, hx⟩
    · rintro ⟨w, hw, hx⟩
      exact ⟨_, (stage_mem n _).mpr ⟨w, hw, rfl⟩, hx⟩

abbrev CantorDeletionStagesAndCounts := p257_l15

private lemma belongs_iff (x : ℝ) :
    x ∈ CantorGapOpenSet ↔ ∃ w, x ∈ CantorGapInterval w := by
  rw [all_losses, mem_iUnion]
  constructor
  · rintro ⟨n, hn⟩
    obtain ⟨w, _, hw⟩ := (loss_iff n x).mp hn
    exact ⟨w, hw⟩
  · rintro ⟨w, hw⟩
    exact ⟨w.length, (loss_iff _ _).mpr ⟨w, rfl, hw⟩⟩

private lemma gap_boundary (w : List Bool) :
    cantorGapPoint w (1 / 3) ∈ cantorSet ∧ cantorGapPoint w (2 / 3) ∈ cantorSet := by
  have prepend (b : Bool) {x : ℝ} (hx : x ∈ cantorSet) : shrink b x ∈ cantorSet := by
    rw [cantorSet_eq_union_halves]
    cases b
    · exact Or.inl ⟨x, hx, by simp [shrink]⟩
    · exact Or.inr ⟨x, hx, rfl⟩
  induction w with
  | nil =>
    have hone : (1 : ℝ) ∈ cantorSet := by
      rw [← Real.ofDigits_const_last_eq_one 2]
      exact ofDigits_zero_two_sequence_mem_cantorSet (fun _ => by decide)
    constructor
    · simpa [shrink, cantorGapPoint] using prepend false hone
    · simpa [shrink, cantorGapPoint] using prepend true zero_mem_cantorSet
  | cons b w ih => exact ⟨prepend b ih.1, prepend b ih.2⟩

private lemma component_gap {x : ℝ} {w : List Bool} (hx : x ∈ CantorGapInterval w) :
    connectedComponentIn CantorGapOpenSet x = CantorGapInterval w := by
  have sub : CantorGapInterval w ⊆ CantorGapOpenSet := fun t ht =>
    (belongs_iff t).mpr ⟨w, ht⟩
  have ord : Set.OrdConnected (connectedComponentIn CantorGapOpenSet x) :=
    isPreconnected_iff_ordConnected.mp isPreconnected_connectedComponentIn
  have self := mem_connectedComponentIn (sub hx)
  refine Subset.antisymm ?_ (isPreconnected_Ioo.subset_connectedComponentIn hx sub)
  intro t ht
  constructor
  · by_contra! h
    have he := ord.out ht self (show cantorGapPoint w (1 / 3) ∈ Icc t x from ⟨h, hx.1.le⟩)
    exact (connectedComponentIn_subset _ _ he).2 (gap_boundary w).1
  · by_contra! h
    have he := ord.out self ht (show cantorGapPoint w (2 / 3) ∈ Icc x t from ⟨hx.2.le, h⟩)
    exact (connectedComponentIn_subset _ _ he).2 (gap_boundary w).2

/-- (a) Exactly one component per finite left/right word, including the
empty word for the original middle third. -/
theorem exercise_4_3_23_a :
    Function.Injective CantorGapInterval ∧
    connectedComponentIn CantorGapOpenSet '' CantorGapOpenSet = range CantorGapInterval := by
  refine ⟨gap_inj, ?_⟩
  ext J
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨w, hw⟩ := (belongs_iff x).mp hx
    exact ⟨w, (component_gap hw).symm⟩
  · rintro ⟨w, rfl⟩
    obtain ⟨x, hx⟩ := nonempty_Ioo.mpr (gap_lt w)
    exact ⟨x, (belongs_iff x).mpr ⟨w, hx⟩, component_gap (w := w) hx⟩

abbrev CantorComponentsByFiniteWords := exercise_4_3_23_a

section Ternary

open Real

/-- Adjoin a digit to an infinite fractional expansion. -/
def ternaryStart (d : Fin 3) (a : ℕ → Fin 3) : ℕ → Fin 3
  | 0 => d
  | i + 1 => a i

abbrev TernaryStart := ternaryStart

/-- A left choice inserts a zero and a right choice inserts a two. -/
def cantorGapDigits : List Bool → (ℕ → Fin 3) → ℕ → Fin 3
  | [], a => a
  | b :: w, a => ternaryStart (if b then 2 else 0) (cantorGapDigits w a)

abbrev CantorGapDigits := cantorGapDigits

private def rest (a : ℕ → Fin 3) (n : ℕ) := a (n + 1)

private lemma start_iff (a : ℕ → Fin 3) (d : Fin 3) (u : ℕ → Fin 3) :
    a = ternaryStart d u ↔ a 0 = d ∧ rest a = u := by
  constructor
  · rintro rfl
    exact ⟨rfl, rfl⟩
  · rintro ⟨h, rfl⟩
    funext i
    cases i with
    | zero => exact h
    | succ i => rfl

private lemma first_value (a : ℕ → Fin 3) :
    ofDigits a = ((a 0).val + ofDigits (rest a)) / 3 := by
  unfold rest
  rw [ofDigits_eq_sum_add_ofDigits a 1]
  simp only [Finset.range_one, Finset.sum_singleton, ofDigitsTerm, zero_add,
    Nat.cast_ofNat, pow_one]
  ring

private lemma first_cases (a : ℕ → Fin 3) :
    (a 0 = 0 ∧ ofDigits a = ofDigits (rest a) / 3) ∨
    (a 0 = 1 ∧ ofDigits a = (1 + ofDigits (rest a)) / 3) ∨
    (a 0 = 2 ∧ ofDigits a = (2 + ofDigits (rest a)) / 3) := by
  have digits3 (d : Fin 3) : d = 0 ∨ d = 1 ∨ d = 2 := by fin_cases d <;> simp
  rcases digits3 (a 0) with h | h | h
  · exact Or.inl ⟨h, by rw [first_value a, h]; norm_num⟩
  · exact Or.inr (Or.inl ⟨h, by rw [first_value a, h]; norm_num⟩)
  · exact Or.inr (Or.inr ⟨h, by rw [first_value a, h]; norm_num⟩)

private lemma all_zero : ofDigits (fun _ => (0 : Fin 3)) = 0 := by
  simp [ofDigits, ofDigitsTerm]

private lemma all_two : ofDigits (fun _ => (2 : Fin 3)) = 1 := by
  exact ofDigits_const_last_eq_one 2

private lemma extreme_digits (a : ℕ → Fin 3) :
    (ofDigits a = 0 → a = fun _ => 0) ∧ (ofDigits a = 1 → a = fun _ => 2) := by
  have step (u : ℕ → Fin 3) :
      (ofDigits u = 0 → u 0 = 0 ∧ ofDigits (rest u) = 0) ∧
      (ofDigits u = 1 → u 0 = 2 ∧ ofDigits (rest u) = 1) := by
    have hl := ofDigits_nonneg (rest u)
    have hr := ofDigits_le_one (rest u)
    constructor
    · intro h
      rcases first_cases u with ⟨hd, he⟩ | ⟨_, he⟩ | ⟨_, he⟩
      · exact ⟨hd, by linarith⟩
      · linarith
      · linarith
    · intro h
      rcases first_cases u with ⟨_, he⟩ | ⟨_, he⟩ | ⟨hd, he⟩
      · linarith
      · linarith
      · exact ⟨hd, by linarith⟩
  constructor
  · intro h
    funext i
    induction i generalizing a with
    | zero => exact ((step a).1 h).1
    | succ i ih => exact ih (rest a) ((step a).1 h).2
  · intro h
    funext i
    induction i generalizing a with
    | zero => exact ((step a).2 h).1
    | succ i ih => exact ih (rest a) ((step a).2 h).2

private lemma first_thirds (a : ℕ → Fin 3) :
    (ofDigits a = 1 / 3 ↔ a = ternaryStart 0 (fun _ => 2) ∨
      a = ternaryStart 1 (fun _ => 0)) ∧
    (ofDigits a = 2 / 3 ↔ a = ternaryStart 2 (fun _ => 0) ∨
      a = ternaryStart 1 (fun _ => 2)) := by
  have hl := ofDigits_nonneg (rest a)
  have hr := ofDigits_le_one (rest a)
  simp only [start_iff]
  constructor
  · constructor
    · intro h
      rcases first_cases a with ⟨hd, he⟩ | ⟨hd, he⟩ | ⟨_, he⟩
      · exact Or.inl ⟨hd, (extreme_digits _).2 (by linarith)⟩
      · exact Or.inr ⟨hd, (extreme_digits _).1 (by linarith)⟩
      · linarith
    · rintro (⟨hd, ht⟩ | ⟨hd, ht⟩) <;> rw [first_value a, hd, ht] <;>
        norm_num [all_zero, all_two]
  · constructor
    · intro h
      rcases first_cases a with ⟨_, he⟩ | ⟨hd, he⟩ | ⟨hd, he⟩
      · linarith
      · exact Or.inr ⟨hd, (extreme_digits _).2 (by linarith)⟩
      · exact Or.inl ⟨hd, (extreme_digits _).1 (by linarith)⟩
    · rintro (⟨hd, ht⟩ | ⟨hd, ht⟩) <;> rw [first_value a, hd, ht] <;>
        norm_num [all_zero, all_two]

/-- Note 75. Every point of the closed unit interval has a ternary series.
The first gap forces an initial one. For the whole open set, it is
essential to require a one in *every* expansion, not just in some expansion. -/
theorem note_4_3_23 :
    (∀ x ∈ Icc (0 : ℝ) 1, ∃ a : ℕ → Fin 3, ofDigits a = x ∧
      HasSum (fun i => ((a i).val : ℝ) / 3 ^ (i + 1)) x) ∧
    ofDigits (ternaryStart 0 (fun _ => 2)) = 1 / 3 ∧
    ofDigits (ternaryStart 2 (fun _ => 0)) = 2 / 3 ∧
    (∀ a : ℕ → Fin 3, ofDigits a ∈ Ioo (1 / 3 : ℝ) (2 / 3) → a 0 = 1) ∧
    ∀ x ∈ Icc (0 : ℝ) 1, x ∈ CantorGapOpenSet ↔
      ∀ a : ℕ → Fin 3, ofDigits a = x → ∃ i, a i = 1 := by
  refine ⟨?_, (first_thirds _).1.mpr (Or.inl rfl), (first_thirds _).2.mpr (Or.inl rfl), ?_, ?_⟩
  · intro x hx
    obtain ⟨a, _, he⟩ := ofDigits_SurjOn (b := 3) (by decide) hx
    refine ⟨a, he, ?_⟩
    rw [← he]
    have h := (summable_ofDigitsTerm (digits := a)).hasSum
    unfold ofDigitsTerm at h
    simpa only [ofDigits, ofDigitsTerm, Nat.cast_ofNat, div_eq_mul_inv] using h
  · rintro a ⟨hl, hr⟩
    rcases first_cases a with ⟨_, he⟩ | ⟨hd, _⟩ | ⟨_, he⟩
    · linarith [ofDigits_le_one (rest a)]
    · exact hd
    · linarith [ofDigits_nonneg (rest a)]
  · rintro x ⟨hx₀, hx₁⟩
    constructor
    · intro hx a ha
      by_contra! h
      exact hx.2 (ha ▸ ofDigits_zero_two_sequence_mem_cantorSet h)
    · intro h
      have hout : x ∉ cantorSet := by
        intro hx
        rw [cantorSet_eq_zero_two_ofDigits] at hx
        obtain ⟨a, ha, he⟩ := hx
        obtain ⟨i, hi⟩ := h a he
        exact ha i hi
      have hone : (1 : ℝ) ∈ cantorSet :=
        all_two ▸ ofDigits_zero_two_sequence_mem_cantorSet (a := fun _ => 2) (fun _ => by decide)
      exact ⟨⟨hx₀.lt_of_ne (fun e => hout (e ▸ zero_mem_cantorSet)),
        hx₁.lt_of_ne (fun e => hout (e.symm ▸ hone))⟩, hout⟩

abbrev CantorOpenSetByAllTernaryExpansions := note_4_3_23

private lemma peel_digit (b : Bool) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (a : ℕ → Fin 3) :
    ofDigits a = ((if b then 2 else 0) + t) / 3 ↔
      a 0 = (if b then 2 else 0) ∧ ofDigits (rest a) = t := by
  obtain ⟨ht₀, ht₁⟩ := ht
  have hl := ofDigits_nonneg (rest a)
  have hr := ofDigits_le_one (rest a)
  constructor
  · intro h
    cases b <;> rcases first_cases a with ⟨hd, he⟩ | ⟨hd, he⟩ | ⟨hd, he⟩ <;>
      simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢ <;>
      first | exact ⟨hd, by linarith⟩ | linarith
  · rintro ⟨hd, he⟩
    rw [first_value a, hd, he]
    cases b <;> norm_num

private lemma prefix_forms (w : List Bool) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    {u v : ℕ → Fin 3} (h : ∀ a, ofDigits a = t ↔ a = u ∨ a = v) (a : ℕ → Fin 3) :
    ofDigits a = cantorGapPoint w t ↔ a = cantorGapDigits w u ∨ a = cantorGapDigits w v := by
  induction w generalizing a with
  | nil => exact h a
  | cons b w ih =>
    rw [cantorGapPoint, peel_digit b (point_inside w ht), ih]
    simp only [cantorGapDigits, start_iff, and_or_left]

/-- (b) With the common zero/two prefix fixed, the left endpoint has the
two suffixes `0 222…` and `1 000…`, the right endpoint `2 000…` and
`1 222…`. The two equivalences also rule out any other expansions. -/
theorem exercise_4_3_23_b (w : List Bool) (a : ℕ → Fin 3) :
    (ofDigits a = sInf (CantorGapInterval w) ↔
      a = CantorGapDigits w (TernaryStart 0 (fun _ => 2)) ∨
      a = CantorGapDigits w (TernaryStart 1 (fun _ => 0))) ∧
    (ofDigits a = sSup (CantorGapInterval w) ↔
      a = CantorGapDigits w (TernaryStart 2 (fun _ => 0)) ∨
      a = CantorGapDigits w (TernaryStart 1 (fun _ => 2))) := by
  rw [CantorGapInterval, cantorGapInterval, csInf_Ioo (gap_lt w), csSup_Ioo (gap_lt w)]
  exact ⟨prefix_forms w (by norm_num) (fun d => (first_thirds d).1) a,
    prefix_forms w (by norm_num) (fun d => (first_thirds d).2) a⟩

abbrev BothTernaryExpansionsOfCantorGapEndpoints := exercise_4_3_23_b

end Ternary

private lemma gap_length (w : List Bool) :
    sSup (CantorGapInterval w) - sInf (CantorGapInterval w) =
      (1 / 3 : ℝ) ^ (w.length + 1) := by
  rw [CantorGapInterval, cantorGapInterval, csSup_Ioo (gap_lt w), csInf_Ioo (gap_lt w)]
  induction w with
  | nil => norm_num [cantorGapPoint]
  | cons b w ih =>
    rw [List.length_cons, pow_succ _ (w.length + 1)]
    simp only [cantorGapPoint]
    linarith

private lemma word_sum : HasSum (fun w : List Bool => (1 / 3 : ℝ) ^ (w.length + 1)) 1 := by
  apply (Equiv.sigmaFiberEquiv (@List.length Bool)).hasSum_iff.mp
  let f : (Σ n : ℕ, List.Vector Bool n) → ℝ :=
    fun p => (1 / 3 : ℝ) ^ (p.2.val.length + 1)
  change HasSum f 1
  have level (n : ℕ) : ∑' v : List.Vector Bool n, f ⟨n, v⟩ = (2 / 3 : ℝ) ^ n * (1 / 3) := by
    have hv (v : List.Vector Bool n) : f ⟨n, v⟩ = (1 / 3 : ℝ) ^ (n + 1) := by
      simp only [f, v.property]
    simp only [tsum_fintype, hv, Finset.sum_const, Finset.card_univ, card_vector,
      Fintype.card_bool, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [pow_succ, ← mul_assoc, ← mul_pow]
    norm_num
  have total : HasSum (fun n => ∑' v : List.Vector Bool n, f ⟨n, v⟩) 1 := by
    simp_rw [level]
    have geom := (hasSum_geometric_of_lt_one (r := (2 / 3 : ℝ)) (by norm_num)
      (by norm_num)).mul_right (1 / 3)
    rw [show (1 - (2 / 3 : ℝ))⁻¹ * (1 / 3) = 1 by norm_num] at geom
    exact geom
  have hs : Summable f := (summable_sigma_of_nonneg (f := f) (fun p => by
    unfold f
    positivity)).mpr ⟨fun n => (hasSum_fintype (fun v => f ⟨n, v⟩)).summable, total.summable⟩
  rw [hs.hasSum_iff, hs.tsum_sigma]
  exact total.tsum_eq

/-- (c) Sum the actual component lengths, without relying on an ordering
of the components or on the existence of a favorable enumeration. -/
theorem exercise_4_3_23_c :
    HasSum (fun J : ↥(connectedComponentIn CantorGapOpenSet '' CantorGapOpenSet) =>
      sSup (J : Set ℝ) - sInf (J : Set ℝ)) 1 := by
  rw [exercise_4_3_23_a.2]
  apply (gap_inj.hasSum_range_iff (f := fun J : Set ℝ => sSup J - sInf J)).mpr
  change HasSum (fun w => sSup (CantorGapInterval w) - sInf (CantorGapInterval w)) 1
  simp_rw [gap_length]
  exact word_sum

abbrev CantorComponentLengthsSumToOne := exercise_4_3_23_c

private lemma words_zero (P : List Bool → Prop) :
    (∃ w : List Bool, w.length = 0 ∧ P w) ↔ P [] := by simp

private lemma words_succ (n : ℕ) (P : List Bool → Prop) :
    (∃ w : List Bool, w.length = n + 1 ∧ P w) ↔
      (∃ w : List Bool, w.length = n ∧ P (false :: w)) ∨
      (∃ w : List Bool, w.length = n ∧ P (true :: w)) := by
  constructor
  · rintro ⟨w, hw, hp⟩
    obtain ⟨b, t, rfl, ht⟩ := List.length_eq_succ_iff.mp hw
    cases b
    · exact Or.inl ⟨t, ht, hp⟩
    · exact Or.inr ⟨t, ht, hp⟩
  · rintro (⟨w, hw, hp⟩ | ⟨w, hw, hp⟩)
    · exact ⟨false :: w, by simp [hw], hp⟩
    · exact ⟨true :: w, by simp [hw], hp⟩

/-- (d) Each row marks only the new gaps, on a common grid of 27 cells.
The interval equalities specify the open ends of the marked segments.
```
1  ·········█████████·········
2  ···███···············███···
3  ·█·····█···········█·····█·
```
-/
theorem exercise_4_3_23_d :
    CantorGapStage 0 = {Ioo (1 / 3) (2 / 3)} ∧
    CantorGapStage 1 = {Ioo (1 / 9) (2 / 9), Ioo (7 / 9) (8 / 9)} ∧
    CantorGapStage 2 =
      {Ioo (1 / 27) (2 / 27), Ioo (7 / 27) (8 / 27)} ∪
      {Ioo (19 / 27) (20 / 27), Ioo (25 / 27) (26 / 27)} := by
  refine ⟨?_, ?_, ?_⟩
  · ext J
    rw [stage_mem, words_zero, mem_singleton_iff]; rfl
  · ext J
    rw [stage_mem, words_succ 0, words_zero, words_zero, mem_insert_iff, mem_singleton_iff]
    norm_num [CantorGapInterval, cantorGapInterval, cantorGapPoint]
  · ext J
    rw [stage_mem, words_succ 1, words_succ 0, words_succ 0]
    simp only [words_zero, mem_union, mem_insert_iff, mem_singleton_iff]
    norm_num [CantorGapInterval, cantorGapInterval, cantorGapPoint]

abbrev FirstThreeDeletedMiddleThirdStages := exercise_4_3_23_d

private lemma point_continuous (w : List Bool) : Continuous (cantorGapPoint w) := by
  induction w with
  | nil => exact continuous_id
  | cons b w ih =>
    change Continuous (fun t => ((if b then (2 : ℝ) else 0) + cantorGapPoint w t) / 3)
    exact (continuous_const.add ih).div_const _

private lemma right_address (w : List Bool) (n : ℕ) (t : ℝ) :
    cantorGapPoint (w ++ (true :: List.replicate n false)) t =
      cantorGapPoint w ((2 + (1 / 3 : ℝ) ^ n * t) / 3) := by
  have zeros : cantorGapPoint (List.replicate n false) t = (1 / 3 : ℝ) ^ n * t := by
    induction n with
    | zero => simp [cantorGapPoint]
    | succ n ih =>
      rw [List.replicate_succ, cantorGapPoint, ih, pow_succ]
      simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
      ring
  induction w with
  | nil => simp [cantorGapPoint, zeros]
  | cons b w ih => simp only [List.cons_append, cantorGapPoint, ih]

/-- (e) After taking the right child of the gap containing `x`, take more
and more left children. Their middle thirds converge to its right endpoint. -/
theorem exercise_4_3_23_e {x y : ℝ} (hx : x ∈ CantorGapOpenSet) (hy : y ∈ CantorGapOpenSet)
    (hxy : x < y) (hne : connectedComponentIn CantorGapOpenSet x ≠
      connectedComponentIn CantorGapOpenSet y) :
    {J ∈ connectedComponentIn CantorGapOpenSet '' CantorGapOpenSet | J ⊆ Ioo x y}.Infinite := by
  obtain ⟨w, hw⟩ := (belongs_iff x).mp hx
  have hright : cantorGapPoint w (2 / 3) < y := by
    rcases lt_trichotomy (cantorGapPoint w (2 / 3)) y with h | h | h
    · exact h
    · exact (hy.2 (h ▸ (gap_boundary w).2)).elim
    · have hyw : y ∈ CantorGapInterval w := ⟨hw.1.trans hxy, h⟩
      exact (hne ((component_gap hw).trans (component_gap hyw).symm)).elim
  let addr (n : ℕ) := w ++ (true :: List.replicate n false)
  have lim : Tendsto (fun n : ℕ => cantorGapPoint (addr n) (2 / 3)) atTop
      (𝓝 (cantorGapPoint w (2 / 3))) := by
    have hp := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 3 : ℝ))
      (by norm_num) (by norm_num)
    have ht : Tendsto (fun n : ℕ => (2 + (1 / 3 : ℝ) ^ n * (2 / 3)) / 3) atTop
        (𝓝 (2 / 3)) := by
      simpa using ((tendsto_const_nhds (x := (2 : ℝ))).add
        (hp.mul_const (2 / 3))).div_const 3
    simp only [addr, right_address]
    exact ((point_continuous w).tendsto _).comp ht
  obtain ⟨N, hN⟩ := eventually_atTop.mp (lim.eventually_lt_const hright)
  have inj : Function.Injective (fun k : ℕ => CantorGapInterval (addr (N + k))) := by
    intro i j h
    have he := congrArg List.length (gap_inj h)
    simpa [addr] using he
  refine infinite_of_injective_forall_mem inj (fun k => ⟨?_, ?_⟩)
  · rw [exercise_4_3_23_a.2]
    exact mem_range_self _
  · intro z hz
    have hl : cantorGapPoint w (2 / 3) < cantorGapPoint (addr (N + k)) (1 / 3) := by
      simp only [addr, right_address]
      apply point_strict w
      have hp : (0 : ℝ) < (1 / 3 : ℝ) ^ (N + k) * (1 / 3) := by positivity
      linarith
    exact ⟨hw.2.trans (hl.trans hz.1), hz.2.trans (hN _ (Nat.le_add_right N k))⟩

abbrev InfinitelyManyGapsBetweenDifferentCantorComponents := @exercise_4_3_23_e

end

end Bruckner.ElementaryRealAnalysis.Chapter04
