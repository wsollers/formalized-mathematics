import Schroder.OrderedSets.Chapter01.Basics
import Mathlib.Order.Extension.Linear
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Rat.Defs

namespace Schroder.OrderedSets.Chapter10

open Set Chapter01
variable {P : Type*} [PartialOrder P]

theorem lemma_10_1 (p q : P) (h : ¬p019_l20 p q) :
    ∃ r : P → P → Prop, IsPartialOrder P r ∧ (· ≤ ·) ≤ r ∧ r p q := by
  let r (x y : P) := x ≤ y ∨ x ≤ p ∧ q ≤ y
  have bad : ¬q ≤ p := fun e => h (.inr e)
  refine ⟨r, { refl := fun _ => Or.inl le_rfl, trans := ?_, antisymm := ?_ },
    fun _ _ e => Or.inl e, Or.inr ⟨le_rfl, le_rfl⟩⟩
  · rintro a b c (ab | ⟨ap, qb⟩) (bc | ⟨bp, qc⟩)
    · exact Or.inl (ab.trans bc)
    · exact Or.inr ⟨ab.trans bp, qc⟩
    · exact Or.inr ⟨ap, qb.trans bc⟩
    · exact Or.inr ⟨ap, qc⟩
  · rintro a b (ab | ⟨ap, qb⟩) (ba | ⟨bp, qa⟩)
    · exact le_antisymm ab ba
    · exact (bad (qa.trans (ab.trans bp))).elim
    · exact (bad (qb.trans (ba.trans ap))).elim
    · exact (bad (qb.trans bp)).elim
abbrev AdjoinIncomparablePair := @lemma_10_1

def definition_10_3 (r : P → P → Prop) := IsLinearOrder P r ∧ (· ≤ ·) ≤ r
abbrev ExtendsLinearly := @definition_10_3

theorem theorem_10_2_extension (P : Type*) [PartialOrder P] :
    ∃ r : P → P → Prop, definition_10_3 r := extend_partialOrder (· ≤ ·)
abbrev SzpilrajnExtension := theorem_10_2_extension

noncomputable def definition_10_5 [Finite P] (a b : P) (_h : ¬ p019_l20 a b) : ℚ :=
  (Nat.card {r : P → P → Prop // definition_10_3 r ∧ r a b} : ℚ) /
    Nat.card {r : P → P → Prop // definition_10_3 r}
noncomputable abbrev ExtensionProportion := @definition_10_5

def definition_10_11 {ι : Type*} (R : ι → P → P → Prop) : Prop :=
  (∀ i, IsLinearOrder P (R i)) ∧ ∀ x y, x ≤ y ↔ ∀ i, R i x y
abbrev Realizer := @definition_10_11

theorem corollary_10_10_orientation {a b : P} (h : ¬ p019_l20 a b) :
    ∃ r : P → P → Prop, definition_10_3 r ∧ r a b := by
  obtain ⟨s, hs, le, ab⟩ := lemma_10_1 a b h
  letI : IsPartialOrder P s := hs
  obtain ⟨r, hr, sr⟩ := extend_partialOrder s
  exact ⟨r, ⟨hr, le_trans le sr⟩, sr a b ab⟩
abbrev PrescribedOrientation := @corollary_10_10_orientation

theorem corollary_10_10 (P : Type*) [PartialOrder P] :
    definition_10_11 (fun r : {r : P → P → Prop // definition_10_3 r} => r.val) := by
  refine ⟨fun r => r.property.1, fun x y => ⟨fun h r => r.property.2 x y h, ?_⟩⟩
  intro h
  by_contra n
  have step : ∃ r : P → P → Prop, definition_10_3 r ∧ r y x := by
    by_cases hy : y ≤ x
    · obtain ⟨r, hr⟩ := theorem_10_2_extension P
      exact ⟨r, hr, hr.2 y x hy⟩
    · exact corollary_10_10_orientation (fun e => Or.elim e hy n)
  obtain ⟨r, hr, ry⟩ := step
  have eq := hr.1.antisymm x y (h ⟨r, hr⟩) ry
  exact n eq.le
abbrev IntersectionOfLinearExtensions := corollary_10_10

def definition_10_13 (P : Type*) [PartialOrder P] (k : ℕ) : Prop :=
  IsLeast {n : ℕ | 0 < n ∧ ∃ R : Fin n → P → P → Prop, definition_10_11 R} k
abbrev LinearDimension := definition_10_13

def definition_10_20 (x y : P) : Prop :=
  ¬p019_l20 x y ∧ Iio x ⊆ Iio y ∧ Ioi y ⊆ Ioi x
abbrev CriticalPair := @definition_10_20

abbrev definition_10_28 (G : SimpleGraph P) := Gᶜ
abbrev ComplementGraph := @definition_10_28

theorem exercise_10_26 {Q : Type*} [PartialOrder Q] (e : P ↪o Q) {m n : ℕ}
    (hp : definition_10_13 P m) (hq : definition_10_13 Q n) : m ≤ n := by
  obtain ⟨pos, R, linear, realizes⟩ := hq.1
  apply hp.2
  refine ⟨pos, fun i x y => R i (e x) (e y), ?_, ?_⟩
  · intro i
    exact { refl := fun x => (linear i).refl (e x)
            trans := fun x y z => (linear i).trans (e x) (e y) (e z)
            antisymm := fun x y h k => e.injective ((linear i).antisymm (e x) (e y) h k)
            total := fun x y => (linear i).total (e x) (e y) }
  · intro x y
    exact e.le_iff_le.symm.trans (realizes _ _)
abbrev DimensionMonotoneUnderEmbedding := @exercise_10_26

theorem exercise_10_2 {r : P → P → Prop} (hr : definition_10_3 r) :
    Function.Bijective (id : P → P) ∧ ∀ x y : P, x ≤ y → r (id x) (id y) :=
  ⟨Function.bijective_id, hr.2⟩
abbrev IdentityIntoExtension := @exercise_10_2

theorem exercise_10_15_b (C : Type*) [LinearOrder C] : definition_10_13 C 1 := by
  refine ⟨⟨Nat.zero_lt_one, fun _ => (· ≤ ·), fun _ => inferInstance, ?_⟩, ?_⟩
  · exact fun _ _ => ⟨fun h _ => h, fun h => h 0⟩
  · exact fun _ h => h.1
abbrev ChainDimension := exercise_10_15_b

theorem theorem_10_2 (P : Type*) [PartialOrder P] :
    let E := {r : P → P → Prop | IsPartialOrder P r ∧ (· ≤ ·) ≤ r}
    (∀ A : Set (P → P → Prop), A ⊆ E → A.Nonempty → (∃ t ∈ E, t ∈ upperBounds A) →
      ∃ r ∈ E, IsLeast (E ∩ upperBounds A) r) ∧
    (∀ r, Maximal (· ∈ E) r → IsLinearOrder P r) ∧
    ∀ r ∈ E, ∃ s, r ≤ s ∧ Maximal (· ∈ E) s := by
  intro E
  have maxLinear (r : P → P → Prop) (hr : IsLinearOrder P r) (he : r ∈ E) :
      Maximal (· ∈ E) r := by
    refine ⟨he, ?_⟩
    intro s hs rs x y xy
    rcases hr.total x y with h | h
    · exact h
    · have eq := hs.1.antisymm x y xy (rs _ _ h)
      exact eq ▸ hr.refl x
  have extend (r : P → P → Prop) (he : r ∈ E) : ∃ s, r ≤ s ∧ IsLinearOrder P s ∧ s ∈ E := by
    letI : IsPartialOrder P r := he.1
    obtain ⟨s, hs, rs⟩ := extend_partialOrder r
    exact ⟨s, rs, hs, hs.toIsPartialOrder, le_trans he.2 rs⟩
  refine ⟨?_, ?_, ?_⟩
  · rintro A sub ⟨a, ha⟩ ⟨t, ht, hbound⟩
    let R : P → P → Prop := fun x y => ∃ s ∈ A, s x y
    have least (s : P → P → Prop) (hs : s ∈ E) (hb : s ∈ upperBounds A) :
        Relation.TransGen R ≤ s := by
      letI : IsPartialOrder P s := hs.1
      apply Relation.transGen_minimal
      rintro x y ⟨r, hr, xy⟩
      exact hb hr x y xy
    have ext (s : P → P → Prop) (hs : s ∈ A) : s ≤ Relation.TransGen R :=
      fun _ _ h => .single ⟨s, hs, h⟩
    have sup := least t ht hbound
    have ord : IsPartialOrder P (Relation.TransGen R) :=
      { refl := fun x => ext a ha x x ((sub ha).1.refl x)
        trans := fun _ _ _ => Relation.TransGen.trans
        antisymm := fun x y h k => ht.1.antisymm x y (sup _ _ h) (sup _ _ k) }
    have he : Relation.TransGen R ∈ E := ⟨ord, le_trans (sub ha).2 (ext a ha)⟩
    exact ⟨_, he, ⟨he, fun s hs => ext s hs⟩, fun s hs => least s hs.1 hs.2⟩
  · intro r h
    obtain ⟨s, rs, hs, he⟩ := extend r h.1
    exact (le_antisymm (h.2 he rs) rs : s = r) ▸ hs
  · intro r he
    obtain ⟨s, rs, hs, se⟩ := extend r he
    exact ⟨s, rs, maxLinear s hs se⟩
abbrev ConditionalCompletenessOfExtensions := theorem_10_2

end Schroder.OrderedSets.Chapter10
