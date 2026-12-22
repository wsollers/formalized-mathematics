import Laures.ABasicCourseInTopology.Chapter08.Transport
import Mathlib.GroupTheory.GroupAction.Quotient

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter08
open MulAction

theorem p177_l09 (G A : Type*) [Group G] [Finite G] [Finite A] [Nontrivial A]
    [MulAction G A] [IsPretransitive G A] : ∃ g : G, ∀ a : A, g • a ≠ a := by
  classical
  letI := Fintype.ofFinite G
  letI := Fintype.ofFinite A
  letI := (pretransitive_iff_subsingleton_quotient G A).mp inferInstance
  letI := Fintype.ofFinite (orbitRel.Quotient G A)
  letI (g : G) := Fintype.ofFinite (fixedBy A g)
  by_contra! hasFixedPoint
  have strictCount : ∑ _g : G, 1 < ∑ g : G, Fintype.card (fixedBy A g) := by
    apply Finset.sum_lt_sum
    · intro g _
      obtain ⟨a,fixed⟩ := hasFixedPoint g
      exact Fintype.card_pos_iff.mpr ⟨⟨a,fixed⟩⟩
    · refine ⟨1,Finset.mem_univ _,Fintype.one_lt_card_iff.mpr ?_⟩
      obtain ⟨a,b,distinct⟩ := exists_pair_ne A
      exact ⟨⟨a,one_smul _ _⟩,⟨b,one_smul _ _⟩,fun e => distinct (congrArg Subtype.val e)⟩
  rw [sum_card_fixedBy_eq_card_orbits_mul_card_group,Fintype.card_eq_one_iff.mpr
    ⟨Quotient.mk (orbitRel G A) (Classical.arbitrary A),fun _ => Subsingleton.elim _ _⟩] at strictCount
  simp at strictCount
abbrev TransitiveDerangement := p177_l09

theorem exercise_8_3_141 {B X : Type*} [TopologicalSpace B] [TopologicalSpace X]
    [PathConnectedSpace X] [PathConnectedSpace B] {p : X → B} (coveringMap : Covering p)
    (b : B) [Finite (Fiber p b)] (n : ℕ) (atLeastTwo : 2 ≤ n) (fiberSize : Nat.card (Fiber p b) = n) :
    ∃ γ : Path b b, ∀ (x : X) (l : Path x x), p ∘ l ≠ γ := by
  let sheetSet := Fiber p b
  letI := Fintype.ofFinite sheetSet
  letI : Nontrivial sheetSet := Fintype.one_lt_card_iff_nontrivial.mp
    (by rw [← Nat.card_eq_fintype_card,fiberSize]; exact atLeastTwo)
  let permutationImage := (coveringMap.monodromyPerm b).range
  letI : IsPretransitive permutationImage sheetSet := ⟨fun x y => by
    obtain ⟨g,transportWitness⟩ := (theorem_8_3_5_orbit coveringMap x y).mpr (PathConnectedSpace.joined _ _)
    exact ⟨⟨_,g,rfl⟩,transportWitness⟩⟩
  obtain ⟨⟨_,g,rfl⟩,noFixedPoint⟩ := p177_l09 permutationImage sheetSet
  obtain ⟨γ⟩ := g
  refine ⟨γ,fun x l projectsToLoop => ?_⟩
  have overBase : p x = b := by simpa using congrFun projectsToLoop 0
  let sheet : Fiber p b := ⟨x,overBase⟩
  apply noFixedPoint sheet
  change coveringMap.monodromy (.mk γ) sheet = sheet
  apply coveringMap.monodromy_eq_of_map_eq (.mk l)
  rw [← Path.Homotopic.Quotient.mk_cast]
  apply congrArg Path.Homotopic.Quotient.mk
  exact Path.ext projectsToLoop
abbrev NoClosedLiftAnywhere := @exercise_8_3_141
end Laures.ABasicCourseInTopology.Chapter08
