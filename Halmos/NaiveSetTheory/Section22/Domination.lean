import Halmos.NaiveSetTheory.Section22.Comparisons

namespace Halmos.NaiveSetTheory.Section22
universe u v w

def ZeroLastEquiv : ℕ ≃ ℕ ⊕ Unit where
  toFun n := match n with | 0 => Sum.inr Unit.unit | n+1 => Sum.inl n
  invFun z := match z with | Sum.inl n => n+1 | Sum.inr _ => 0
  left_inv n := by cases n <;> rfl
  right_inv z := by rcases z with n | ⟨⟩ <;> rfl

abbrev definition_P095L011 := InvImage (Sum.Lex ((· < ·) : ℕ → ℕ → Prop) (@emptyRelation Unit)) ZeroLastEquiv
abbrev NaturalsZeroLastOrder := definition_P095L011

theorem ZeroLastOrderBridge (m n : ℕ) :
    NaturalsZeroLastOrder m n ↔ (n=0 ∧ m≠0) ∨ (m≠0 ∧ n≠0 ∧ m<n) := by
  cases m <;> cases n <;> simp [NaturalsZeroLastOrder,definition_P095L011,InvImage,ZeroLastEquiv]

theorem theorem_P095L013 : ∃ h : IsWellOrder ℕ NaturalsZeroLastOrder,
    @Ordinal.type ℕ NaturalsZeroLastOrder h = Ordinal.omega0 + 1 := by
  let e := RelIso.preimage ZeroLastEquiv (Sum.Lex ((· < ·) : ℕ → ℕ → Prop) (@emptyRelation Unit))
  letI : IsWellOrder ℕ NaturalsZeroLastOrder := e.toRelEmbedding.isWellOrder
  exact ⟨inferInstance,e.ordinalType_congr.trans (by simp)⟩
abbrev NaturalsZeroLastHasSuccessorType := theorem_P095L013

theorem theorem_P095L016 {X Y : Type u} [LinearOrder X] [LinearOrder Y]
    [WellFoundedLT X] [WellFoundedLT Y] :
    Ordinal.type ((· < ·) : X → X → Prop) < Ordinal.type ((· < ·) : Y → Y → Prop) ↔
      ∃ y : Y, Nonempty (X ≃o Set.Iio y) := by
  rw [Ordinal.type_lt_iff]
  constructor
  · rintro ⟨p⟩
    exact ⟨p.top,⟨p.orderIsoIio⟩⟩
  · rintro ⟨y,⟨e⟩⟩
    exact ⟨PrincipalSeg.relIsoTrans e.toRelIsoLT (Set.principalSegIio y)⟩
abbrev OrderTypeLessIffInitialSegmentSimilarity := @theorem_P095L016

abbrev definition_P095L025 (X : Type u) (Y : Type v) := Nonempty (X ↪ Y)
abbrev DominatedBy := definition_P095L025

theorem DominationBridge (X : Type u) (Y : Type v) :
    DominatedBy X Y ↔ ∃ S : Set Y, Nonempty (X ≃ S) := by
  constructor
  · rintro ⟨e⟩
    exact ⟨Set.range e,⟨Equiv.ofInjective e e.injective⟩⟩
  · rintro ⟨S,⟨e⟩⟩
    exact ⟨e.toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩⟩

theorem theorem_P095L033 {α : Type u} (E : Set α) :
    ∃ R : Set (Set α × Set α), R ⊆ 𝒫 E ×ˢ 𝒫 E ∧
      ∀ A B, (A,B) ∈ R ↔ A ⊆ E ∧ B ⊆ E ∧ DominatedBy A B :=
  ⟨{p | p.1 ⊆ E ∧ p.2 ⊆ E ∧ DominatedBy p.1 p.2},fun _ h => ⟨h.1,h.2.1⟩,fun _ _ => Iff.rfl⟩
abbrev DominationRelationOnPowerSet := @theorem_P095L033

theorem prose_candidate_P095L038 (X : Type u) : DominatedBy X X := ⟨Function.Embedding.refl X⟩
abbrev DominationReflexive := prose_candidate_P095L038
theorem theorem_P096L008 {X : Type u} {Y : Type v} {Z : Type w}
    (h : DominatedBy X Y) (k : DominatedBy Y Z) : DominatedBy X Z := by
  obtain ⟨f⟩ := h
  obtain ⟨g⟩ := k
  exact ⟨f.trans g⟩
abbrev DominationTransitive := @theorem_P096L008

theorem theorem_P096L010 :
    ∃ A B : Set ℕ, A ≠ B ∧ DominatedBy A B ∧ DominatedBy B A := by
  refine ⟨{0},{1},?_,⟨(Equiv.ofUnique _ _).toEmbedding⟩,⟨(Equiv.ofUnique _ _).toEmbedding⟩⟩
  intro h
  have : (0 : ℕ) ∈ ({1} : Set ℕ) := h ▸ Set.mem_singleton 0
  simpa using this
abbrev DominationNotSetAntisymmetric := theorem_P096L010

theorem prose_candidate_P096L016 {X : Type u} {Y : Type v} (e : X ≃ Y) :
    DominatedBy X Y ∧ DominatedBy Y X := ⟨⟨e.toEmbedding⟩,⟨e.symm.toEmbedding⟩⟩
abbrev EquinumerousImpliesMutualDomination := @prose_candidate_P096L016

theorem theorem_P096L020 {X : Type u} {Y : Type v} (f : X ↪ Y) (g : Y ↪ X) :
    ∃ A B : Set (X ⊕ Y), Disjoint A B ∧
      ∃ e : X ≃ A, ∃ d : Y ≃ B, DominatedBy A B ∧ DominatedBy B A ∧
        (Nonempty (A ≃ B) → Nonempty (X ≃ Y)) := by
  let e := Equiv.ofInjective (@Sum.inl X Y) Sum.inl_injective
  let d := Equiv.ofInjective (@Sum.inr X Y) Sum.inr_injective
  refine ⟨Set.range Sum.inl,Set.range Sum.inr,?_,e,d,
    ⟨e.symm.toEmbedding.trans (f.trans d.toEmbedding)⟩,
    ⟨d.symm.toEmbedding.trans (g.trans e.toEmbedding)⟩,?_⟩
  · exact Set.disjoint_left.mpr (by rintro _ ⟨x,rfl⟩ ⟨y,h⟩; cases h)
  · rintro ⟨h⟩
    exact ⟨e.trans (h.trans d.symm)⟩
abbrev SchroderBernsteinDisjointReduction := @theorem_P096L020

end Halmos.NaiveSetTheory.Section22
