import Laures.ABasicCourseInTopology.Chapter02.Subspaces
import Mathlib.Data.Setoid.Partition
import Mathlib.Topology.Order.DenselyOrdered

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter02
open Topology Set TopologicalSpace Function

variable {X Y T : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace T]

abbrev definition_2_4_1 (p : X → Y) := IsQuotientMap p
abbrev Identification := @definition_2_4_1

theorem definition_2_4_3 {M : Type*} (P : Set (Set M)) :
    Setoid.IsPartition P ↔ ∅ ∉ P ∧ ⋃₀ P = univ ∧ P.PairwiseDisjoint id :=
  ⟨fun h => ⟨h.1,h.sUnion_eq_univ,h.pairwiseDisjoint⟩,
    fun h => ⟨h.1, Setoid.eqv_classes_of_disjoint_union h.2.1 h.2.2⟩⟩
abbrev PartitionConditions := @definition_2_4_3

abbrev definition_2_4_4 {M : Type*} (R : Set (M × M)) :=
  Equivalence (fun x y => (x,y) ∈ R)
abbrev EquivalenceRelation := @definition_2_4_4

theorem p041_l06 {M : Type*} (R : Setoid M) (x y : M) :
    R x y ↔ ∃ B ∈ R.classes, x ∈ B ∧ y ∈ B := R.rel_iff_exists_classes
abbrev CommonBlockRelation := @p041_l06

abbrev p041_l11 {M : Type*} (R : Setoid M) := R.classes
abbrev ClassPartition := @p041_l11

abbrev p041_l15 (M : Type*) : Setoid M ≃o Setoid.Partitions M := Setoid.Partition.orderIso M
abbrev RelationsAndPartitions := p041_l15

abbrev definition_2_4_5 {M : Type*} (R : Setoid M) : M → Quotient R := Quotient.mk R
abbrev ClassProjection := @definition_2_4_5

theorem definition_2_4_6 (R : Setoid X) : IsQuotientMap (ClassProjection R) :=
  isQuotientMap_quotient_mk'
abbrev QuotientSpaceTopology := @definition_2_4_6

theorem remark_2_4_10 {p : X → Y} (hp : Identification p) (f : Y → T) :
    Continuous f ↔ Continuous (f ∘ p) := hp.continuous_iff
abbrev IdentificationUniversalProperty := @remark_2_4_10

theorem theorem_2_4_11 {p : X → Y} (hp : Continuous p) (hs : Surjective p)
    (h : IsOpenMap p ∨ IsClosedMap p) : Identification p :=
  h.elim (fun ho => ho.isQuotientMap hp hs) (fun hc => hc.isQuotientMap hp hs)
abbrev OpenOrClosedSurjection := @theorem_2_4_11

theorem equalFiberHomeomorph {p : X → Y} {q : X → T}
    (hp : IsQuotientMap p) (hq : IsQuotientMap q)
    (hk : ∀ x y, p x = p y ↔ q x = q y) :
    ∃ e : Y ≃ₜ T, ∀ x, e (p x) = q x := by
  let g := q ∘ surjInv hp.surjective
  have he (x : X) : g (p x) = q x := (hk _ _).mp (surjInv_eq hp.surjective _)
  have hg : IsQuotientMap g := hp.of_comp_iff.mp (by rw [show g ∘ p = q from funext he]; exact hq)
  have hi : Injective g := by
    intro y y'
    obtain ⟨x,rfl⟩ := hp.surjective y
    obtain ⟨x',rfl⟩ := hp.surjective y'
    rw [he,he]
    exact (hk x x').mpr
  exact ⟨(isHomeomorph_iff_isQuotientMap_injective.mpr ⟨hg,hi⟩).homeomorph g,he⟩

inductive SignPoint
  | low
  | high

open SignPoint
def signClass (x : ℝ) : SignPoint := if x ≤ 0 then low else high
instance : TopologicalSpace SignPoint := coinduced signClass inferInstance

theorem example_2_4_13_opens (s : Set SignPoint) :
    IsOpen s ↔ s = ∅ ∨ s = {high} ∨ s = univ := by
  have hlow : signClass ⁻¹' {low} = Iic 0 := by ext x; simp [signClass]
  have hhigh : signClass ⁻¹' {high} = Ioi 0 := by ext x; simp [signClass]
  constructor
  · intro h
    by_cases hl : low ∈ s
    · by_cases hh : high ∈ s
      · exact Or.inr (Or.inr (eq_univ_of_forall (by rintro (_|_); assumption; assumption)))
      · have he : s = {low} := by ext x; cases x <;> simp [hl,hh]
        have ho : IsOpen (signClass ⁻¹' s) := h
        rw [he, hlow] at ho
        have hc := ho.interior_eq
        rw [interior_Iic] at hc
        exact False.elim (by simpa using Set.ext_iff.mp hc (0 : ℝ))
    · by_cases hh : high ∈ s
      · right; left; ext x; cases x <;> simp [hl,hh]
      · left; ext x; cases x <;> simp [hl,hh]
  · rintro (rfl|rfl|rfl)
    · exact isOpen_empty
    · change IsOpen (signClass ⁻¹' {high})
      rw [hhigh]
      exact isOpen_Ioi
    · exact isOpen_univ
abbrev SignQuotientOpenSets := example_2_4_13_opens

theorem example_2_4_13 : Identification signClass ∧ ¬ IsOpenMap signClass ∧
    ¬ IsClosedMap signClass := by
  have hs : Surjective signClass := by
    rintro (_|_)
    · exact ⟨0,by simp [signClass]⟩
    · exact ⟨1,by norm_num [signClass]⟩
  have hn : ¬ IsOpen ({low} : Set SignPoint) := by
    rw [example_2_4_13_opens]
    rintro (h|h|h)
    · exact (singleton_nonempty low).ne_empty h
    · simpa using Set.ext_iff.mp h low
    · simpa using Set.ext_iff.mp h high
  refine ⟨⟨⟨rfl⟩,hs⟩, ?_, ?_⟩
  · intro h
    apply hn
    have he : signClass '' Ioo (-2) (-1) = {low} := by
      ext z
      constructor
      · rintro ⟨x,hx,rfl⟩
        simp [signClass,show x ≤ 0 by linarith [hx.2]]
      · rintro rfl
        exact ⟨-3/2,by constructor <;> norm_num,by norm_num [signClass]⟩
    rw [← he]
    exact h _ isOpen_Ioo
  · intro h
    have he : signClass '' Icc 1 2 = {high} := by
      ext z
      constructor
      · rintro ⟨x,hx,rfl⟩
        simp [signClass,show ¬ x ≤ 0 by linarith [hx.1]]
      · rintro rfl
        exact ⟨1,by constructor <;> norm_num,by norm_num [signClass]⟩
    have hc := (h (Icc 1 2) isClosed_Icc).isOpen_compl
    rw [he,show ({high}ᶜ : Set SignPoint) = {low} by ext z; cases z <;> simp] at hc
    exact hn hc
abbrev NeitherOpenNorClosed := example_2_4_13

end Laures.ABasicCourseInTopology.Chapter02
