import Halmos.NaiveSetTheory.Section18.Recursion
import Mathlib.Order.Bounds.OrderIso
import Mathlib.Algebra.Ring.Parity

/-! Similarities are Mathlib order isomorphisms. -/
namespace Halmos.NaiveSetTheory.Section18
universe u v w
variable {α : Type u} {β : Type v} {γ : Type w}
variable [PartialOrder α] [PartialOrder β] [PartialOrder γ]

abbrev prose_candidate_P079L035 (α : Type u) (β : Type v)
    [PartialOrder α] [PartialOrder β] := Nonempty (α ≃o β)
abbrev SimilarPosets := prose_candidate_P079L035
abbrev prose_candidate_P079L041 (α : Type u) (β : Type v)
    [PartialOrder α] [PartialOrder β] := α ≃o β
abbrev Similarity := prose_candidate_P079L041

theorem SimilarityBridge : SimilarPosets α β ↔
    ∃ f : α ≃ β, ∀ a b, a ≤ b ↔ f a ≤ f b := by
  constructor
  · rintro ⟨f⟩
    exact ⟨f.toEquiv, fun _ _ => f.le_iff_le.symm⟩
  · rintro ⟨f,hf⟩
    exact ⟨{ f with map_rel_iff' := fun {a b} => (hf a b).symm }⟩

theorem exercise_P079L046 (f : α ≃o β) (a b : α) : a < b ↔ f a < f b :=
  f.lt_iff_lt.symm
abbrev SimilarityPreservesStrictOrder := @exercise_P079L046

theorem prose_candidate_P080L008 (f : α ≃ β) :
    (∀ a b, a ≤ b ↔ f a ≤ f b) ↔ (∀ a b, a < b ↔ f a < f b) := by
  constructor
  · intro h a b
    simp only [lt_iff_le_not_ge, ← h]
  · intro h a b
    simp only [le_iff_lt_or_eq, ← h, f.injective.eq_iff]
abbrev StrictOrderCharacterizesSimilarity := @prose_candidate_P080L008

theorem theorem_P080L009 (α : Type u) [PartialOrder α] : SimilarPosets α α :=
  ⟨OrderIso.refl α⟩
abbrev IdentityIsSimilarity := theorem_P080L009

theorem theorem_P080L012 (f : α ≃o β) : SimilarPosets β α := ⟨f.symm⟩
abbrev InverseIsSimilarity := @theorem_P080L012

theorem prose_candidate_P080L014 (f : α ≃o β) (g : β ≃o γ) : SimilarPosets α γ :=
  ⟨f.trans g⟩
abbrev CompositeIsSimilarity := @prose_candidate_P080L014

theorem theorem_P080L017 (E : Type u) :
    Equivalence (fun P Q : Σ A : Set E, PartialOrder A =>
      Nonempty (@OrderIso P.1 Q.1 P.2.toLE Q.2.toLE)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro P
    letI := P.2
    exact ⟨OrderIso.refl P.1⟩
  · intro P Q h
    letI := P.2
    letI := Q.2
    exact h.elim (fun f => ⟨f.symm⟩)
  · intro P Q R h k
    letI := P.2
    letI := Q.2
    letI := R.2
    exact h.elim (fun f => k.elim (fun g => ⟨f.trans g⟩))
abbrev BoundedPosetSimilarityEquivalence := theorem_P080L017

theorem theorem_P080L019 (E : Type u) :
    Equivalence (fun P Q : Section17.WellOrdersOnSubsets E =>
      Nonempty (P.2.val ≃r Q.2.val)) :=
  ⟨fun P => ⟨RelIso.refl P.2.val⟩,
    fun h => h.elim (fun f => ⟨f.symm⟩),
    fun h k => h.elim (fun f => k.elim (fun g => ⟨f.trans g⟩))⟩
abbrev BoundedWellOrderSimilarityEquivalence := theorem_P080L019

abbrev prose_candidate_P080L023 (m : ℕ) := Even m
abbrev EvenNatural := prose_candidate_P080L023

theorem EvenNaturalBridge (m : ℕ) : EvenNatural m ↔ ∃ n, m = 2 * n := by
  simp only [EvenNatural, prose_candidate_P080L023, even_iff_exists_two_mul]

theorem theorem_P080L025 :
    (∃ f : ℕ ≃o {m : ℕ | Even m}, ∀ n, (f n).val = 2*n) ∧
    {m : ℕ | Even m} ⊂ Set.univ := by
  refine ⟨?_, Set.ssubset_univ_iff.mpr ?_⟩
  · refine ⟨{
      toFun := fun n => ⟨2*n, (EvenNaturalBridge _).mpr ⟨n,rfl⟩⟩
      invFun := fun m => m.val / 2
      left_inv := fun n => by dsimp; omega
      right_inv := ?_
      map_rel_iff' := ?_ }, fun _ => rfl⟩
    · intro m
      apply Subtype.ext
      obtain ⟨n,hn⟩ := (EvenNaturalBridge _).mp m.property
      dsimp
      omega
    · intro a b
      change 2*a ≤ 2*b ↔ a ≤ b
      omega
  · intro h
    have h1 : 1 ∈ {m : ℕ | Even m} := h.symm ▸ Set.mem_univ 1
    obtain ⟨n,hn⟩ := (EvenNaturalBridge _).mp h1
    omega
abbrev DoublingSimilarityToEvens := theorem_P080L025

theorem theorem_P080L027 [IsWellOrder α (· < ·)] (f : α ↪o α) (a : α) : a ≤ f a := by
  apply wellFounded_lt.induction a
  intro a ih
  rcases trichotomous_of (· < ·) a (f a) with h | h | h
  · exact h.le
  · exact h.le
  · exact False.elim (not_lt_of_ge (ih (f a) h) (f.strictMono h))
abbrev WellOrderSelfEmbeddingInflationary := @theorem_P080L027

theorem theorem_P080L035 [IsWellOrder α (· < ·)] (f g : α ≃o β) : f = g := by
  apply DFunLike.ext
  intro a
  letI : IsWellOrder β (· < ·) := f.symm.toRelIsoLT.toRelEmbedding.isWellOrder
  exact InitialSeg.eq f.toInitialSeg g.toInitialSeg a
abbrev WellOrderSimilarityUnique := @theorem_P080L035

theorem theorem_P081L009 [IsWellOrder α (· < ·)] (a : α) :
    ¬ Nonempty (α ≃o Set.Iio a) := by
  rintro ⟨f⟩
  exact ((PrincipalSeg.ofElement (· < ·) a).relIsoTrans f.toRelIsoLT).irrefl
abbrev WellOrderNotSimilarToInitialSegment := @theorem_P081L009

end Halmos.NaiveSetTheory.Section18
