import OSearcoid.MetricSpaces.Chapter11.Unions
import OSearcoid.MetricSpaces.AppendixB.Families

namespace OSearcoid.MetricSpaces.AppendixB

open Set Chapter11
variable {X : Type*}

def definition_b_15_1 (family : Set (Set X)) := family.Nonempty ∧ Chained family
abbrev NonemptyOverlapChain {X : Type*} := @definition_b_15_1 X

theorem p282_l25_counterexample :
    NonemptyOverlapChain ({∅} : Set (Set X)) ∧ ∅ ∈ ({∅} : Set (Set X)) := by
  refine ⟨⟨singleton_nonempty _, fun A B => ?_⟩, mem_singleton _⟩
  have equal : A = B := Subtype.ext ((mem_singleton_iff.mp A.property).trans
    (mem_singleton_iff.mp B.property).symm)
  rw [equal]
abbrev EmptyMemberCanFormAOneVertexChain := @p282_l25_counterexample

-- `several` added because of Errata OSearcoid-041.
theorem p282_l25_corrected {family : Set (Set X)} (chain : NonemptyOverlapChain family)
    (several : family.Nontrivial) : ∀ A ∈ family, A.Nonempty := by
  intro A member
  obtain ⟨B, belongs, different⟩ := several.exists_ne A
  rcases (chain.2 ⟨A, member⟩ ⟨B, belongs⟩).cases_head with same | ⟨_, ⟨x, inside, _⟩, _⟩
  · exact (different (congrArg Subtype.val same.symm)).elim
  · exact ⟨x, inside⟩
abbrev MembersOfNonsingletonChainsAreInhabited := @p282_l25_corrected

variable {n : ℕ+} (E : Fin n.val → Type*) [∀ i, Nonempty (E i)]

theorem theorem_b_15_2 : NonemptyOverlapChain (axes E) ∧ ⋃₀ axes E = univ := by
  letI : Nonempty (Fin n.val) := ⟨⟨0, n.pos⟩⟩
  obtain ⟨linked, cover⟩ := p212_l37 E
  exact ⟨⟨Set.Nonempty.of_sUnion_eq_univ cover, linked⟩, cover⟩
abbrev AxisCopiesChainAndCover := @theorem_b_15_2

def p282_l43 (j : Fin n.val) (base : ∀ i, E i) : E j ≃ Chapter01.Slice j base where
  toFun value := ⟨Function.update base j value, fun i different =>
    Function.update_of_ne different _ _⟩
  invFun point := point.val j
  left_inv value := Function.update_self j value base
  right_inv point := by
    apply Subtype.ext
    funext i
    by_cases same : i = j
    · subst i; exact Function.update_self j (point.val j) base
    · exact (Function.update_of_ne same _ _).trans (point.property i same).symm
abbrev CoordinateCopyBijection := @p282_l43

def p283_l03 (a b : ∀ i, E i) (m : ℕ) (i : Fin n.val) : E i :=
  if i.val < m then b i else a i
abbrev ReplaceInitialCoordinates := @p283_l03

theorem p283_l05 (a b : ∀ i, E i) :
    p283_l03 E a b 0 = a ∧ p283_l03 E a b n.val = b ∧
    (∀ m i, p283_l03 E a b m i = if i.val + 1 ≤ m then b i else a i) ∧
    (∀ m (i : Fin n.val), i.val ≠ m →
      p283_l03 E a b (m + 1) i = p283_l03 E a b m i) := by
  refine ⟨by funext i; simp [p283_l03], by funext i; simp [p283_l03, i.isLt],
    fun _ _ => rfl, ?_⟩
  intro m i different
  simp [p283_l03, show i.val < m + 1 ↔ i.val < m by omega]
abbrev InclusiveOneBasedCutChangesOnlyOneCoordinate := @p283_l05

abbrev definition_b_16_1 (relation : X → X → Prop) := Equivalence relation
abbrev EquivalenceLaws := @definition_b_16_1

def p283_l18 (relation : X → X → Prop) (a : X) := {b | relation b a}
abbrev EquivalenceClass {X : Type*} := @p283_l18 X

theorem p283_l21 {relation : X → X → Prop} (laws : Equivalence relation) :
    (range (EquivalenceClass relation)).Pairwise Disjoint ∧
    ⋃₀ range (EquivalenceClass relation) = univ := by
  constructor
  · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ different
    apply Set.disjoint_left.mpr
    intro x left right
    have related := laws.trans (laws.symm left) right
    exact different (Set.ext fun _ => ⟨fun member => laws.trans member related,
      fun member => laws.trans member (laws.symm related)⟩)
  · exact eq_univ_of_forall fun x =>
      mem_sUnion.mpr ⟨_, mem_range_self x, laws.refl x⟩
abbrev EquivalenceClassesPartitionTheCarrier := @p283_l21

end OSearcoid.MetricSpaces.AppendixB
