import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.Topology.Instances.Real.Lemmas

/-! Section 7.1, PDFs 159–161. All thirteen properties are stated
for an arbitrary predicate H and assignment m. No value of m outside H
is used. Redundancies are proved independently of the construction. -/

namespace Tao.Analysis2.Chapter07

noncomputable section
open Set Function MeasureTheory
open scoped ENNReal

abbrev Coordinates (n : ℕ) := Fin n → ℝ

variable {n : ℕ} (H : Set (Coordinates n) → Prop) (m : Set (Coordinates n) → ℝ≥0∞)

def p160_l03 := ∀ s, IsOpen s ∨ IsClosed s → H s
abbrev BorelProperty := @p160_l03

def p160_l04 := ∀ s, H s → H sᶜ
abbrev ComplementProperty := @p160_l04

def p160_l05 := ∀ {J : Type} [Finite J] (A : J → Set (Coordinates n)),
  (∀ j, H (A j)) → H (⋃ j, A j) ∧ H (⋂ j, A j)
abbrev FiniteBooleanProperty := @p160_l05

def p160_l10 := ∀ {J : Type} [Countable J] (A : J → Set (Coordinates n)),
  (∀ j, H (A j)) → H (⋃ j, A j) ∧ H (⋂ j, A j)
abbrev SigmaAlgebraProperty := @p160_l10

def p160_l22 := m ∅ = 0
abbrev EmptyMeasure := @p160_l22

def p160_l23 := ∀ s, H s → 0 ≤ m s ∧ m s ≤ ∞
abbrev PositiveMeasure := @p160_l23

def p160_l24 := ∀ s t, H s → H t → s ⊆ t → m s ≤ m t
abbrev MonotoneMeasure := @p160_l24

def p160_l26 := ∀ {J : Type} [Fintype J] (A : J → Set (Coordinates n)),
  (∀ j, H (A j)) → m (⋃ j, A j) ≤ ∑ j, m (A j)
abbrev FiniteSubadditivity := @p160_l26

def p160_l33 := ∀ {J : Type} [Fintype J] (A : J → Set (Coordinates n)),
  (∀ j, H (A j)) → Pairwise (Disjoint on A) → m (⋃ j, A j) = ∑ j, m (A j)
abbrev FiniteAdditivity := @p160_l33

def p160_l37 := ∀ {J : Type} [Countable J] (A : J → Set (Coordinates n)),
  (∀ j, H (A j)) → m (⋃ j, A j) ≤ ∑' j, m (A j)
abbrev CountableSubadditivity := @p160_l37

def p160_l44 := ∀ {J : Type} [Countable J] (A : J → Set (Coordinates n)),
  (∀ j, H (A j)) → Pairwise (Disjoint on A) → m (⋃ j, A j) = ∑' j, m (A j)
abbrev CountableAdditivity := @p160_l44

def p160_l51 := m (Icc 0 1) = 1
abbrev UnitCubeNormalization := @p160_l51

def translate (x : Coordinates n) (s : Set (Coordinates n)) := (x + ·) '' s

def p160_l53 := ∀ x s, H s → H (translate x s) ∧ m (translate x s) = m s
abbrev TranslationInvariance := @p160_l53

structure MeasureGoal : Prop where
  borel : p160_l03 H
  complement : p160_l04 H
  boolean : p160_l05 H
  sigma : p160_l10 H
  empty : p160_l22 m
  positive : p160_l23 H m
  mono : p160_l24 H m
  finiteSubadd : p160_l26 H m
  finiteAdd : p160_l33 H m
  countableSubadd : p160_l37 H m
  countableAdd : p160_l44 H m
  unit : p160_l51 m
  shift : p160_l53 H m

variable {H m}

theorem p160_l15 (h : p160_l10 H) : p160_l05 H :=
  fun A hA => h A hA

abbrev FiniteFromCountable := @p160_l15

theorem p160_l16 (ho : ∀ s, IsOpen s → H s) (hc : p160_l04 H) : p160_l03 H := by
  rintro s (hs|hs)
  · exact ho s hs
  · simpa using hc _ (ho _ hs.isOpen_compl)

abbrev ClosedFromOpen := @p160_l16

theorem p160_l55 (h : p160_l44 H m) : p160_l33 H m := by
  intro J inst A hA hd
  simpa [tsum_fintype] using h A hA hd

abbrev FiniteSumFromSeries := @p160_l55

theorem differenceClosed (hc : p160_l04 H) (hb : p160_l05 H)
    {A B : Set (Coordinates n)} (hA : H A) (hB : H B) : H (A \ B) := by
  rw [sdiff_eq,inter_eq_iInter]
  exact (hb _ fun b => Bool.casesOn b (hc _ hB) hA).2

theorem pairAdd (h : p160_l33 H m) {A B : Set (Coordinates n)}
    (hA : H A) (hB : H B) (d : Disjoint A B) : m (A ∪ B) = m A + m B := by
  rw [union_eq_iUnion,h _ (fun b => Bool.casesOn b hB hA) (pairwise_on_bool.mpr d),
    Fintype.sum_bool,cond,cond]

theorem p160_l56 (hc : p160_l04 H) (hb : p160_l05 H) (h : p160_l33 H m) :
    p160_l24 H m := by
  intro A B hA hB sub
  have eq := pairAdd h hA (differenceClosed hc hb hB hA) disjoint_sdiff_self_right
  rw [union_sdiff_cancel sub] at eq
  rw [eq]
  exact le_self_add

abbrev MonotonicityByDifference := @p160_l56

theorem p160_l60 {J : Type} (a : J → NNReal) :
    (∑' j, (a j : ℝ≥0∞)) = ∞ ↔ ¬ Summable (fun j => (a j : ℝ)) :=
  ENNReal.tsum_coe_eq_top_iff_not_summable_coe

abbrev DivergentSumConvention := @p160_l60

end

end Tao.Analysis2.Chapter07
