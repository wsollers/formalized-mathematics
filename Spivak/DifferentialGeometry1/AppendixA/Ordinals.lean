import Mathlib.SetTheory.Cardinal.Aleph
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.SetTheory.Ordinal.Arithmetic
import Mathlib.Order.CountableDenseLinearOrder
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Rat.Encodable
import Mathlib.Tactic.Choose

noncomputable section
namespace Spivak.DifferentialGeometry1.AppendixA
open scoped Cardinal InitialSeg
open Set Order
universe u

/-- The inverse of an order isomorphism is an order isomorphism. -/
theorem p476_l06 {X Y : Type*} [LinearOrder X] [LinearOrder Y] (e : X ≃o Y) : Nonempty (Y ≃o X) := ⟨e.symm⟩
abbrev InverseOrderIso := @p476_l06

/-- A nonempty subset of a well-ordered set has a first member. -/
theorem p476_l10 {X : Type*} [LinearOrder X] [WellFoundedLT X] (s : Set X) (h : s.Nonempty) :
    ∃ x, IsLeast s x := by
  obtain ⟨x, hx, hmin⟩ := wellFounded_lt.has_min s h
  exact ⟨x, hx, fun y hy => le_of_not_gt (hmin y hy)⟩
abbrev LeastElement := @p476_l10

/-- A proper downward closed subset is the open lower ray at the first missing element. -/
theorem p477_l03 {X : Type*} [LinearOrder X] [WellFoundedLT X] (s : Set X) (h : IsLowerSet s)
    (hne : sᶜ.Nonempty) : ∃ a, s = Iio a := by
  obtain ⟨a, ha, hmin⟩ := LeastElement sᶜ hne
  refine ⟨a, Set.ext fun x => ⟨fun hx => lt_of_not_ge fun he => ha (h he hx), ?_⟩⟩
  intro hx
  by_contra hn
  exact (not_le_of_gt hx) (hmin (show x ∈ sᶜ from hn))
abbrev SegmentCut := @p477_l03

/-- Proposition 1 · A well order cannot be isomorphic to a proper initial segment of itself. -/
theorem p477_l14 {X : Type*} (r : X → X → Prop) [IsWellOrder X r] : ¬Nonempty (r ≺i r) :=
  fun ⟨e⟩ => e.irrefl
abbrev NoProperSelfSegment := @p477_l14

/-- Proposition 1 · Two initial embeddings into a well order agree pointwise. -/
theorem p477_l15 {X Y : Type*} {r : X → X → Prop} {s : Y → Y → Prop} [IsWellOrder Y s]
    (f g : r ≼i s) (x : X) : f x = g x := f.eq g x
abbrev UniqueSegmentMap := @p477_l15

/-- Proposition 2 · One of two well orders is an initial segment of the other. -/
theorem p477_l26 {X Y : Type*} (r : X → X → Prop) (s : Y → Y → Prop) [IsWellOrder X r]
    [IsWellOrder Y s] : Nonempty (r ≼i s) ∨ Nonempty (s ≼i r) := by
  rcases InitialSeg.total r s with f | f
  · exact Or.inl ⟨f⟩
  · exact Or.inr ⟨f⟩
abbrev OrdinalComparison := @p477_l26

/-- Proposition 3 · Every nonempty set of ordinals has a least member. -/
theorem p478_l14 (s : Set Ordinal.{u}) (h : s.Nonempty) : ∃ x, IsLeast s x := LeastElement s h
abbrev OrdinalMinimum := @p478_l14

/-- The ordinals below an ordinal have precisely its order type. -/
theorem p478_l22 (o : Ordinal.{u}) : Nonempty (Iio o ≃o o.ToType) := ⟨Ordinal.ToType.mk⟩
abbrev OrdinalPredecessors := @p478_l22

/-- The ordered carrier of the first uncountable ordinal. -/
abbrev p479_l18 := (ℵ₁ : Cardinal.{0}).ord.ToType
abbrev CountableOrdinals := @p479_l18

/-- Proposition 4 · The collection of countable ordinals is uncountable. -/
theorem p479_l18_uncountable : Uncountable CountableOrdinals := by
  rw [← Cardinal.aleph0_lt_mk_iff]
  change ℵ₀ < #(ℵ₁ : Cardinal.{0}).ord.ToType
  rw [Cardinal.mk_ord_toType]
  exact Cardinal.aleph0_lt_aleph_one
abbrev OrdinalsUncountable := @p479_l18_uncountable

/-- The ordinals below the first uncountable ordinal are exactly those with countable carrier. -/
theorem p479_l24 (o : Ordinal.{u}) : o < (ℵ₁ : Cardinal.{u}).ord ↔ Countable o.ToType := by
  rw [Cardinal.lt_ord, Cardinal.lt_aleph_one_iff, ← Cardinal.mk_le_aleph0_iff, Cardinal.mk_toType]
abbrev CountablePredecessors := @p479_l24

/-- Proposition 5 · Any nonempty countable linear order without a maximum has a strictly increasing cofinal sequence. -/
theorem p480_l02 (X : Type*) [LinearOrder X] [Countable X] [Nonempty X] [NoMaxOrder X] :
    ∃ b : ℕ → X, StrictMono b ∧ ∀ x, ∃ n, x < b n := by
  obtain ⟨f, hf⟩ := exists_surjective_nat X
  choose nextAbove h using (fun x : X => exists_gt x)
  let b : ℕ → X := Nat.rec (motive := fun _ => X) (f 0) (fun n y => nextAbove (max y (f n)))
  refine ⟨b, strictMono_nat_of_lt_succ fun n => (le_max_left (b n) (f n)).trans_lt (h _), ?_⟩
  intro x
  obtain ⟨n, rfl⟩ := hf x
  exact ⟨n + 1, (le_max_right (b n) (f n)).trans_lt (h _)⟩
abbrev CountableCofinalSequence := @p480_l02

/-- Corollary 6 · Each countable ordinal embeds as an ordered subset of the real line. -/
theorem p480_l08 (o : Ordinal.{u}) [Countable o.ToType] : Nonempty (o.ToType ↪o ℝ) :=
  Order.embedding_from_countable_to_dense o.ToType ℝ
abbrev RealOrderRepresentation := @p480_l08

/-- Corollary 6 · The first uncountable ordinal cannot be embedded in the real line. -/
theorem p480_l18 : ¬ Nonempty (CountableOrdinals ↪o ℝ) := by
  rintro ⟨e⟩
  letI : NoMaxOrder CountableOrdinals := Cardinal.noMaxOrder Cardinal.aleph0_lt_aleph_one.le
  have sep : ∀ x : CountableOrdinals, ∃ q : ℚ, e x < q ∧ ∀ y, x < y → (q : ℝ) < e y := by
    intro x
    obtain ⟨z, hz, hm⟩ := LeastElement (Ioi x) (exists_gt x)
    obtain ⟨q, hq, hq'⟩ := exists_rat_btwn (e.strictMono hz)
    exact ⟨q, hq, fun y hy => hq'.trans_le (e.monotone (hm hy))⟩
  choose q hq using sep
  have sm : StrictMono (fun x => (q x : ℝ)) := fun x y h => ((hq x).2 y h).trans (hq y).1
  have inj : Function.Injective q := fun x y h => sm.injective (congrArg (fun t : ℚ => (t : ℝ)) h)
  exact (not_countable_iff.mpr OrdinalsUncountable) inj.countable
abbrev NoRealOrderRepresentation := @p480_l18

/-- Problem 1(a) · No infinite decreasing sequence exists in a well-ordered set. -/
theorem p482_l12 {X : Type*} [LinearOrder X] [WellFoundedLT X] (f : ℕ → X) : ¬ ∀ n, f (n + 1) < f n :=
  fun h => (wellFounded_iff_isEmpty_descending_chain.mp (wellFounded_lt : WellFounded (fun x y : X => x < y))).false ⟨f, h⟩
abbrev NoInfiniteDescent := @p482_l12

/-- Problem 2(b) · Every set admits a well-ordering. -/
theorem p482_l23 (X : Type*) : ∃ r : X → X → Prop, IsWellOrder X r := ⟨WellOrderingRel, inferInstance⟩
abbrev WellOrderExists := @p482_l23

/-- Problem 2(c) · One of two sets can be mapped bijectively onto a subset of the other. -/
theorem p482_l25 (X Y : Type u) : Nonempty (X ↪ Y) ∨ Nonempty (Y ↪ X) := by
  rw [← Cardinal.le_def, ← Cardinal.le_def]
  exact le_total _ _
abbrev CardinalComparison := @p482_l25

/-- Problem 2(d) · An infinite set admits a well order with limit order type. -/
theorem p482_l27 (X : Type u) [Infinite X] :
    ∃ (r : X → X → Prop) (_ : IsWellOrder X r), IsSuccLimit (Ordinal.type r) := by
  obtain ⟨r, hw, hr⟩ := Cardinal.exists_ord_eq X
  refine ⟨r, hw, ?_⟩
  rw [← hr]
  exact Cardinal.isSuccLimit_ord (Cardinal.aleph0_le_mk X)
abbrev LimitWellOrder := @p482_l27

/-- Problem 2(e) · A disjoint union of two equinumerous infinite sets has their cardinality. -/
theorem p482_l29 {X Y : Type u} [Infinite Y] (e : X ≃ Y) : Nonempty ((X ⊕ Y) ≃ Y) := by
  apply Cardinal.eq.mp
  change #X + #Y = #Y
  rw [Cardinal.eq.mpr ⟨e⟩, Cardinal.add_eq_self (Cardinal.aleph0_le_mk Y)]
abbrev DisjointDouble := @p482_l29

end Spivak.DifferentialGeometry1.AppendixA
