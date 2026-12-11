import Halmos.NaiveSetTheory.Section16.Towers

/-! Zorn's lemma and the maximal-chain formulations of choice. -/
namespace Halmos.NaiveSetTheory.Section16
universe u

theorem ChoiceExtensionTowerStep {α : Type u} (X : Set α) (K : Set (Set α))
    (hK : DownwardChainUnionClosedFamily X K)
    (f : {B : Set α // B ⊆ X ∧ B.Nonempty} → α) (hf : Section15.ChoiceFunction X f) :
    Tower K (ChoiceExtensionMap X K f) K ∧
      ∀ A ∈ K, A ⊆ ChoiceExtensionMap X K f A ∧ (ChoiceExtensionMap X K f A \ A).Subsingleton := by
  refine ⟨WholeFamilyIsTower X K hK _ (fun _ hA => ChoiceExtensionMapsFamily X K f hf hA), ?_⟩
  intro A _
  obtain ⟨hi,hs⟩ := ChoiceExtensionAddsAtMostOne X K f A
  refine ⟨hi, ?_⟩
  rcases hs with he | ⟨x,he⟩
  · rw [he]; exact Set.subsingleton_empty
  · rw [he]; exact Set.subsingleton_singleton
theorem theorem_P071L031O02 {α : Type u} (X : Set α) (K : Set (Set α))
    (hK : DownwardChainUnionClosedFamily X K) : ∃ A, Maximal (· ∈ K) A :=
  zorn_subset K (fun C hC hc => ⟨⋃₀ C,hK.2.2.2.2 C hC hc,fun _ h => Set.subset_sUnion_of_mem h⟩)
abbrev ClosedFamilyHasMaximalMember := @theorem_P071L031O02
theorem theorem_P070L009 {α : Type u} [PartialOrder α]
    (h : ∀ C : Set α, IsChain (· ≤ ·) C → BddAbove C) : ∃ m : α, IsMax m := zorn_le h
abbrev ZornsLemma := @theorem_P070L009

abbrev ZornStatement : Prop := ∀ (α : Type u) [PartialOrder α],
  (∀ C : Set α, IsChain (· ≤ ·) C → BddAbove C) → ∃ m : α, IsMax m
abbrev ChoiceStatement : Prop := ∀ (ι α : Type u) (A : ι → Set α),
  (∀ i, (A i).Nonempty) → ∃ f : ι → α, ∀ i, f i ∈ A i

theorem ZornSubsetFromStatement (hZ : ZornStatement.{u}) {α : Type u} [PartialOrder α]
    (S : Set α) (ih : ∀ C ⊆ S, IsChain (· ≤ ·) C → ∃ u ∈ S, ∀ z ∈ C, z ≤ u) :
    ∃ m, Maximal (· ∈ S) m := by
  obtain ⟨⟨m,hm⟩,hmax⟩ := hZ S (fun C hc => by
    obtain ⟨u,hu,hub⟩ := ih (Subtype.val '' C) (fun _ ⟨x,_,he⟩ => he ▸ x.property) (by
      rintro _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩ hpq
      exact hc hp hq (fun he => hpq (congrArg Subtype.val he)))
    exact ⟨⟨u,hu⟩,fun x hx => hub _ ⟨x,hx,rfl⟩⟩)
  exact ⟨m,hm,fun z hz hmz => @hmax ⟨z,hz⟩ hmz⟩

theorem ChoiceFromZornStatement (hZ : ZornStatement.{u}) : ChoiceStatement.{u} := by
  intro ι α A hA
  let S : Set (Set (ι × α)) := {R | R ⊆ {p | p.2 ∈ A p.1} ∧ ∃ f : PFun ι α, f.graph = R}
  have hfun {R : Set (ι × α)} (hR : R ∈ S) := (Section14.PartialFunctionsGraphBridge R).mp hR.2
  have hbound (C : Set (Set (ι × α))) (hC : C ⊆ S) (hc : IsChain (· ⊆ ·) C) :
      ∃ U ∈ S, ∀ R ∈ C, R ⊆ U := by
    refine ⟨⋃₀ C,⟨?_,?_⟩,fun _ h => Set.subset_sUnion_of_mem h⟩
    · intro p hp
      obtain ⟨R,hR,hp⟩ := Set.mem_sUnion.mp hp
      exact (hC hR).1 hp
    · apply (Section14.PartialFunctionsGraphBridge _).mpr
      intro i x y hx hy
      obtain ⟨R,hR,hx⟩ := Set.mem_sUnion.mp hx
      obtain ⟨T,hT,hy⟩ := Set.mem_sUnion.mp hy
      by_cases he : R = T
      · subst T; exact hfun (hC hR) i x y hx hy
      · rcases hc hR hT he with hrt | htr
        · exact hfun (hC hT) i x y (hrt hx) hy
        · exact hfun (hC hR) i x y hx (htr hy)
  obtain ⟨R,hR,hm⟩ := ZornSubsetFromStatement hZ S hbound
  have htotal (i : ι) : ∃ x, (i,x) ∈ R := by
    classical
    by_contra hn
    obtain ⟨a,ha⟩ := hA i
    have hnew : insert (i,a) R ∈ S := by
      refine ⟨Set.insert_subset ha hR.1, (Section14.PartialFunctionsGraphBridge _).mpr ?_⟩
      intro j x y hx hy
      rcases Set.mem_insert_iff.mp hx with he | hxR
      · have he' := Prod.mk.inj he
        rcases he' with ⟨rfl,rfl⟩
        rcases Set.mem_insert_iff.mp hy with he | hyR
        · exact (congrArg Prod.snd he).symm
        · exact (hn ⟨y,hyR⟩).elim
      · rcases Set.mem_insert_iff.mp hy with he | hyR
        · rcases Prod.mk.inj he with ⟨rfl,rfl⟩; exact (hn ⟨x,hxR⟩).elim
        · exact hfun hR j x y hxR hyR
    exact hn ⟨a,hm hnew (Set.subset_insert _ _) (Set.mem_insert _ _)⟩
  obtain ⟨f,hf⟩ := hR.2
  have hdom (i : ι) : (f i).Dom := by
    obtain ⟨x,hx⟩ := htotal i
    rw [← hf] at hx
    exact Part.dom_iff_mem.mpr ⟨x,hx⟩
  refine ⟨fun i => (f i).get (hdom i),fun i => ?_⟩
  have hm : (i,(f i).get (hdom i)) ∈ R := by
    rw [← hf]
    exact ⟨hdom i,rfl⟩
  exact hR.1 hm

theorem exercise_P073L017 : ZornStatement.{u} ↔ ChoiceStatement.{u} :=
  ⟨ChoiceFromZornStatement,fun _ _ _ h => zorn_le h⟩
abbrev ZornIffChoice := exercise_P073L017
abbrev definition_P073L024 {α : Type u} [PartialOrder α] (C : Set α) := IsMaxChain (· ≤ ·) C
abbrev MaximalChain := @definition_P073L024
theorem MaximalChainsGiveZorn
    (h : ∀ (α : Type u) [PartialOrder α], ∃ C : Set α, IsMaxChain (· ≤ ·) C) : ZornStatement.{u} := by
  intro α _ hb
  obtain ⟨C,hC⟩ := h α
  obtain ⟨u,hu⟩ := hb C hC.1
  exact ⟨u,(MaximalChainYieldsMaximalElement C hC hu).2⟩
theorem exercise_P073L023 :
    (∀ (α : Type u) [PartialOrder α], ∃ C : Set α, IsMaxChain (· ≤ ·) C) ↔ ChoiceStatement.{u} :=
  ⟨fun h => ChoiceFromZornStatement (MaximalChainsGiveZorn h),
    fun _ _ _ => ⟨_,maxChain_spec⟩⟩
abbrev MaximalChainPrincipleIffChoice := exercise_P073L023
theorem exercise_P073L025 :
    (∀ (α : Type u) [PartialOrder α] (C : Set α), IsChain (· ≤ ·) C →
      ∃ M : Set α, IsMaxChain (· ≤ ·) M ∧ C ⊆ M) ↔ ChoiceStatement.{u} :=
  ⟨fun h => exercise_P073L023.mp (fun α _ => by
    obtain ⟨M,hM,_⟩ := h α ∅ IsChain.empty; exact ⟨M,hM⟩),
    fun _ _ _ _ hc => hc.exists_maxChain⟩
abbrev ChainExtensionPrincipleIffChoice := exercise_P073L025
theorem exercise_P073L026 :
    (∀ (α : Type u) [PartialOrder α], (∀ C : Set α, IsChain (· ≤ ·) C → ∃ a, IsLUB C a) →
      ∃ m : α, IsMax m) ↔ ChoiceStatement.{u} := by
  constructor
  · intro h
    apply exercise_P073L023.mp
    intro α _
    let K := {C : Set α | IsChain (· ≤ ·) C}
    obtain ⟨⟨C,hC⟩,hm⟩ := h K (fun D hd => by
      let E : Set (Set α) := Subtype.val '' D
      have he : IsChain (· ⊆ ·) E := by
        rintro _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩ hpq
        exact hd hp hq (fun he => hpq (congrArg Subtype.val he))
      have hu : IsChain (· ≤ ·) (⋃₀ E) := UnionOfInclusionChainOfChains E
        (by rintro _ ⟨p,_,rfl⟩; exact p.property) he
      refine ⟨⟨⋃₀ E,hu⟩,?_,?_⟩
      · intro p hp; exact Set.subset_sUnion_of_mem ⟨p,hp,rfl⟩
      · intro p hp
        apply Set.sUnion_subset
        rintro _ ⟨q,hq,rfl⟩
        exact hp hq)
    refine ⟨C,hC,fun T hT hct => Set.Subset.antisymm hct ?_⟩
    exact @hm ⟨T,hT⟩ hct
  · intro _ α _ h
    exact zorn_le (fun C hc => let ⟨a,ha⟩ := h C hc; ⟨a,ha.1⟩)
abbrev ChainSupremumPrincipleIffChoice := exercise_P073L026

end Halmos.NaiveSetTheory.Section16
