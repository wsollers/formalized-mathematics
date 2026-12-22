import Wilansky.TopologyForAnalysis.Chapter02.OpenFamilies
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.BooleanAlgebra

namespace Wilansky.TopologyForAnalysis.Chapter02
open Set
variable {n : ℕ}

abbrev FamilyCode (n : ℕ) := Finset (Finset (Fin n))
abbrev passesTopologyTest (family : FamilyCode n) :=
  ∅ ∈ family ∧ Finset.univ ∈ family ∧
    ∀ U ∈ family, ∀ V ∈ family, U ∩ V ∈ family ∧ U ∪ V ∈ family

def decodeFamily (family : FamilyCode n) : Set (Set (Fin n)) :=
  {S | ∃ U ∈ family, (U : Set (Fin n)) = S}

private theorem decodeMember (family : FamilyCode n) (U : Finset (Fin n)) :
    (U : Set (Fin n)) ∈ decodeFamily family ↔ U ∈ family := by
  exact ⟨fun ⟨_,member,same⟩ => Finset.coe_injective same ▸ member, fun member => ⟨U,member,rfl⟩⟩

theorem decodeBijective (n : ℕ) : Function.Bijective (decodeFamily (n := n)) := by
  classical
  constructor
  · intro first second equal
    ext U
    rw [← decodeMember, ← decodeMember, equal]
  · intro family
    refine ⟨Finset.univ.filter (fun U : Finset (Fin n) => (U : Set (Fin n)) ∈ family), ?_⟩
    ext S
    obtain ⟨U, rfl⟩ := (Set.toFinite S).exists_finset_coe
    simp [decodeMember]

theorem passes_iff (family : FamilyCode n) :
    passesTopologyTest family ↔ IsTopology (decodeFamily family) := by
  constructor
  · rintro ⟨empty,whole,binary⟩
    have emptyMember : ∅ ∈ decodeFamily family := ⟨∅,empty,Finset.coe_empty⟩
    have unions : ∀ A ∈ decodeFamily family, ∀ B ∈ decodeFamily family, A ∪ B ∈ decodeFamily family := by
      rintro _ ⟨U,first,rfl⟩ _ ⟨V,second,rfl⟩
      exact ⟨_,(binary U first V second).2,Finset.coe_union U V⟩
    refine ⟨emptyMember, ⟨_,whole,Finset.coe_univ⟩, ?_, ?_⟩
    · rintro _ ⟨U,first,rfl⟩ _ ⟨V,second,rfl⟩
      exact ⟨_,(binary U first V second).1,Finset.coe_inter U V⟩
    · intro parts included inhabited
      clear inhabited
      induction parts, Set.toFinite parts using Set.Finite.induction_on with
      | empty => simpa using emptyMember
      | @insert U rest _ _ induction =>
        rw [sUnion_insert]
        exact unions _ (included (mem_insert _ _)) _ (induction (fun _ member => included (.inr member)))
  · intro valid
    obtain ⟨topology, agrees⟩ := (p029_l20 _).1 valid
    letI := topology
    have codeOpen (U : Finset (Fin n)) : U ∈ family ↔ IsOpen (U : Set (Fin n)) :=
      (decodeMember family U).symm.trans (agrees _)
    refine ⟨(codeOpen _).2 (by simp), (codeOpen _).2 (by simp), ?_⟩
    intro U first V second
    have left := (codeOpen U).1 first
    have right := (codeOpen V).1 second
    exact ⟨(codeOpen _).2 (by simpa using left.inter right),
      (codeOpen _).2 (by simpa using left.union right)⟩

theorem selfDual_iff (family : FamilyCode n) :
    (∀ U ∈ family, Uᶜ ∈ family) ↔
    ∀ S, S ∈ decodeFamily family ↔ Sᶜ ∈ decodeFamily family := by
  constructor
  · intro stable
    have step : ∀ S ∈ decodeFamily family, Sᶜ ∈ decodeFamily family := by
      rintro _ ⟨U,member,rfl⟩
      exact ⟨_,stable U member,Finset.coe_compl U⟩
    exact fun S => ⟨step S, fun member => by simpa using step _ member⟩
  · intro stable U member
    rw [← decodeMember, Finset.coe_compl, ← stable, decodeMember]
    exact member

def p032_l23 (n : ℕ) : ℕ :=
  (Finset.univ.filter (passesTopologyTest (n := n))).card
abbrev TopologyCount := p032_l23

def p032_l27 (n : ℕ) : ℕ :=
  (Finset.univ.filter (fun family : FamilyCode n =>
    passesTopologyTest family ∧ ∀ U ∈ family, Uᶜ ∈ family)).card
abbrev ComplementStableCount := p032_l27

theorem problem_2_1_201_a : TopologyCount 0 = 1 ∧ TopologyCount 1 = 1 := by decide
abbrev TrivialTopologyCounts := problem_2_1_201_a

theorem problem_2_1_201_b : TopologyCount 2 = 4 := by decide
abbrev TwoPointTopologyCount := problem_2_1_201_b

set_option maxHeartbeats 4000000 in
theorem problem_2_1_201_c : TopologyCount 3 = 29 := by decide
abbrev ThreePointTopologyCount := problem_2_1_201_c

theorem problem_2_1_202_a : ComplementStableCount 0 = ComplementStableCount 1 := by decide
abbrev TrivialSelfDualCounts := problem_2_1_202_a

theorem problem_2_1_202_b : ComplementStableCount 2 = 2 := by decide
abbrev TwoPointSelfDualCount := problem_2_1_202_b

set_option maxHeartbeats 4000000 in
theorem problem_2_1_202_c : ComplementStableCount 3 = 5 := by decide
abbrev ThreePointSelfDualCount := problem_2_1_202_c

end Wilansky.TopologyForAnalysis.Chapter02
