import Halmos.NaiveSetTheory.Section24.Operations

namespace Halmos.NaiveSetTheory.Section24
open Set Function
open scoped Cardinal
universe u

def PartialBijectionGraphs {A B : Type u} (F : Set A → Set B) : Set (Set (B × A)) :=
  {R | InjOn Prod.fst R ∧ InjOn Prod.snd R ∧ Prod.fst '' R = F (Prod.snd '' R)}

theorem ChainUnionInjective {A B : Type u} (f : A → B) (C : Set (Set A))
    (hc : IsChain (· ⊆ ·) C) (h : ∀ R ∈ C, InjOn f R) : InjOn f (⋃₀ C) := by
  rintro x ⟨R,hR,hx⟩ y ⟨S,hS,hy⟩ he
  rcases hc.total hR hS with hrs | hsr
  · exact h S hS (hrs hx) hy he
  · exact h R hR hx (hsr hy) he

theorem ImageSUnionBridge {A B : Type u} (f : A → B) (C : Set (Set A)) :
    f '' (⋃₀ C) = ⋃₀ ((fun S => f '' S) '' C) := by
  ext b
  constructor
  · rintro ⟨a,⟨S,hS,ha⟩,rfl⟩
    exact ⟨f '' S,⟨S,hS,rfl⟩,⟨a,ha,rfl⟩⟩
  · rintro ⟨_,⟨S,hS,rfl⟩,a,ha,rfl⟩
    exact ⟨a,⟨S,hS,ha⟩,rfl⟩

theorem PartialGraphsChainUnion {A B : Type u} (F : Set A → Set B)
    (hF : ∀ C : Set (Set A), IsChain (· ⊆ ·) C → F (⋃₀ C) = ⋃₀ (F '' C))
    (C : Set (Set (B × A))) (hC : C ⊆ PartialBijectionGraphs F) (hc : IsChain (· ⊆ ·) C) :
    ⋃₀ C ∈ PartialBijectionGraphs F := by
  refine ⟨ChainUnionInjective _ _ hc (fun R hR => (hC hR).1),
    ChainUnionInjective _ _ hc (fun R hR => (hC hR).2.1),?_⟩
  rw [ImageSUnionBridge,ImageSUnionBridge,hF _ (Monotone.isChain_image (fun _ _ h => image_mono h) hc)]
  congr 1
  ext S
  constructor
  · rintro ⟨R,hR,rfl⟩
    exact ⟨Prod.snd '' R,⟨R,hR,rfl⟩,(hC hR).2.2.symm⟩
  · rintro ⟨_,⟨R,hR,rfl⟩,rfl⟩
    exact ⟨R,hR,(hC hR).2.2⟩

theorem MaximalPartialGraphs {A B : Type u} (F : Set A → Set B)
    (hF : ∀ C : Set (Set A), IsChain (· ⊆ ·) C → F (⋃₀ C) = ⋃₀ (F '' C)) :
    ∃ R, Maximal (· ∈ PartialBijectionGraphs F) R :=
  zorn_subset _ (fun C hC hc => ⟨⋃₀ C,PartialGraphsChainUnion F hF C hC hc,
    fun _ h => subset_sUnion_of_mem h⟩)

def EquivalenceGraph {A B : Type u} {S : Set B} {T : Set A} (e : S ≃ T) : Set (B × A) :=
  range (fun x : S => (x.val,(e x).val))

theorem EquivalenceGraphProjections {A B : Type u} {S : Set B} {T : Set A} (e : S ≃ T) :
    Prod.fst '' EquivalenceGraph e = S ∧ Prod.snd '' EquivalenceGraph e = T := by
  constructor
  · ext b
    constructor
    · rintro ⟨_,⟨x,rfl⟩,rfl⟩
      exact x.property
    · intro hb
      exact ⟨(b,(e ⟨b,hb⟩).val),⟨⟨b,hb⟩,rfl⟩,rfl⟩
  · ext a
    constructor
    · rintro ⟨_,⟨x,rfl⟩,rfl⟩
      exact (e x).property
    · intro ha
      obtain ⟨x,hx⟩ := e.surjective ⟨a,ha⟩
      exact ⟨(x.val,(e x).val),⟨x,rfl⟩,congrArg Subtype.val hx⟩

theorem EquivalenceGraphInjective {A B : Type u} {S : Set B} {T : Set A} (e : S ≃ T) :
    InjOn Prod.fst (EquivalenceGraph e) ∧ InjOn Prod.snd (EquivalenceGraph e) := by
  constructor
  · rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ he
    have : x=y := Subtype.ext he
    rw [this]
  · rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ he
    have : x=y := e.injective (Subtype.ext he)
    rw [this]

theorem PartialGraphEquivalence {A B : Type u} (F : Set A → Set B)
    (R : Set (B × A)) (hR : R ∈ PartialBijectionGraphs F) :
    Nonempty (F (Prod.snd '' R) ≃ (Prod.snd '' R)) := by
  have hf : BijOn Prod.fst R (F (Prod.snd '' R)) := by
    rw [← hR.2.2]
    exact hR.1.bijOn_image
  exact ⟨(hf.equiv _).symm.trans ((hR.2.1.bijOn_image).equiv _)⟩

theorem InjectiveUnionOfDisjointImages {A B : Type u} (f : A → B) (R Q : Set A)
    (hR : InjOn f R) (hQ : InjOn f Q) (hd : Disjoint (f '' R) (f '' Q)) :
    InjOn f (R ∪ Q) := by
  intro x hx y hy he
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · exact hR hx hy he
  · exact False.elim (disjoint_left.mp hd ⟨x,hx,rfl⟩ ⟨y,hy,he.symm⟩)
  · exact False.elim (disjoint_left.mp hd ⟨y,hy,he.symm⟩ ⟨x,hx,rfl⟩)
  · exact hQ hx hy he

theorem ExtendPartialGraph {A B : Type u} (F : Set A → Set B) (hF : F univ=univ)
    (R : Set (B × A)) (hR : R ∈ PartialBijectionGraphs F)
    (e : ((F (Prod.snd '' R))ᶜ : Set B) ≃ ((Prod.snd '' R)ᶜ : Set A)) :
    ∃ Q ∈ PartialBijectionGraphs F, R ⊆ Q ∧ Prod.snd '' Q = univ := by
  let Q := EquivalenceGraph e
  have hp := EquivalenceGraphProjections e
  have hi := EquivalenceGraphInjective e
  have hs : Prod.snd '' (R ∪ Q) = univ := by rw [image_union,hp.2,union_compl_self]
  refine ⟨R ∪ Q,⟨?_,?_,?_⟩,subset_union_left,hs⟩
  · apply InjectiveUnionOfDisjointImages _ _ _ hR.1 hi.1
    rw [hp.1,hR.2.2]
    exact disjoint_compl_right
  · apply InjectiveUnionOfDisjointImages _ _ _ hR.2.1 hi.2
    rw [hp.2]
    exact disjoint_compl_right
  · rw [hs,hF,image_union,hp.1,hR.2.2,union_compl_self]

abbrev DoublingDomain {A : Type u} (S : Set A) := S ×ˢ (univ : Set (ULift.{u} Bool))

theorem DoublingPreservesChainUnions {A : Type u} (C : Set (Set A)) :
    DoublingDomain (⋃₀ C) = ⋃₀ (DoublingDomain '' C) := by
  ext p
  constructor
  · rintro ⟨⟨S,hS,hx⟩,_⟩
    exact ⟨DoublingDomain S,⟨S,hS,rfl⟩,hx,mem_univ _⟩
  · rintro ⟨_,⟨S,hS,rfl⟩,hx,_⟩
    exact ⟨⟨S,hS,hx⟩,mem_univ _⟩

def definition_P104L048 (A : Type u) := @PartialBijectionGraphs A (A × ULift.{u} Bool) DoublingDomain
abbrev PartialDoublingBijections := definition_P104L048

theorem PartialDoublingBridge {A : Type u} (R : Set ((A × ULift.{u} Bool) × A))
    (h : R ∈ PartialDoublingBijections A) :
    Nonempty (DoublingDomain (Prod.snd '' R) ≃ (Prod.snd '' R)) ∧
    R ∈ 𝒫 (univ : Set ((A × ULift.{u} Bool) × A)) :=
  ⟨PartialGraphEquivalence DoublingDomain R h,subset_univ R⟩

theorem prose_candidate_P105L007 (A : Type u) :
    ∃ R, Maximal (· ∈ PartialDoublingBijections A) R :=
  MaximalPartialGraphs DoublingDomain (fun C _ => DoublingPreservesChainUnions C)
abbrev PartialDoublingBijectionsHaveMaximalMember := prose_candidate_P105L007

theorem DoublingComplementCard {A : Type u} (S : Set A) (hS : Sᶜ.Infinite) :
    #((DoublingDomain S)ᶜ : Set (A × ULift.{u} Bool)) = #(Sᶜ : Set A) := by
  have he : (DoublingDomain S)ᶜ = DoublingDomain Sᶜ := by ext p; simp [DoublingDomain]
  haveI : Infinite (Sᶜ : Set A) := hS.to_subtype
  rw [he,Cardinal.mk_setProd,Cardinal.mk_univ]
  simp only [Cardinal.mk_uLift,Cardinal.mk_bool,Cardinal.lift_two,mul_two]
  exact Cardinal.add_eq_self (Cardinal.aleph0_le_mk _)

theorem theorem_P105L009 {A : Type u} [Infinite A]
    (R : Set ((A × ULift.{u} Bool) × A)) (hR : Maximal (· ∈ PartialDoublingBijections A) R) :
    (Prod.snd '' R)ᶜ.Finite ∧ (Prod.snd '' R).Infinite := by
  have hf : (Prod.snd '' R)ᶜ.Finite := by
    by_contra hi
    obtain ⟨e⟩ := Cardinal.eq.mp (DoublingComplementCard (Prod.snd '' R) hi)
    obtain ⟨Q,hQ,hRQ,hsQ⟩ := ExtendPartialGraph DoublingDomain
      (by ext p; simp [DoublingDomain]) R hR.1 e
    have hall : univ ⊆ Prod.snd '' R := by
      rw [← hsQ]
      exact image_mono (hR.2 hQ hRQ)
    obtain ⟨x,hx⟩ := Set.Infinite.nonempty hi
    exact hx (hall (mem_univ x))
  refine ⟨hf,?_⟩
  intro hfin
  have hall := hfin.union hf
  rw [union_compl_self] at hall
  exact Set.infinite_univ hall
abbrev MaximalDoublingHasFiniteComplement := @theorem_P105L009

theorem theorem_P104L036 {a : Cardinal.{u}} (ha : ℵ₀≤a) : a+a=a := Cardinal.add_eq_self ha
abbrev InfiniteCardinalDoublesToItself := @theorem_P104L036

theorem theorem_P105L016 {a b : Cardinal.{u}} (h : ℵ₀≤a ∨ ℵ₀≤b) : a+b=max a b :=
  h.elim Cardinal.add_eq_max Cardinal.add_eq_max'
abbrev InfiniteCardinalSumIsMaximum := @theorem_P105L016

abbrev SquaringDomain {A : Type u} (S : Set A) := S ×ˢ S

theorem SquaringPreservesChainUnions {A : Type u} (C : Set (Set A)) (hc : IsChain (· ⊆ ·) C) :
    SquaringDomain (⋃₀ C) = ⋃₀ (SquaringDomain '' C) := by
  ext p
  constructor
  · rintro ⟨⟨S,hS,hx⟩,⟨T,hT,hy⟩⟩
    rcases hc.total hS hT with hst | hts
    · exact ⟨SquaringDomain T,⟨T,hT,rfl⟩,hst hx,hy⟩
    · exact ⟨SquaringDomain S,⟨S,hS,rfl⟩,hx,hts hy⟩
  · rintro ⟨_,⟨S,hS,rfl⟩,hx,hy⟩
    exact ⟨⟨S,hS,hx⟩,⟨S,hS,hy⟩⟩

def definition_P105L039 (A : Type u) := @PartialBijectionGraphs A (A × A) SquaringDomain
abbrev PartialSquaringBijections := definition_P105L039

theorem PartialSquaringBridge {A : Type u} (R : Set ((A × A) × A))
    (h : R ∈ PartialSquaringBijections A) :
    Nonempty (SquaringDomain (Prod.snd '' R) ≃ (Prod.snd '' R)) ∧
    R ∈ 𝒫 (univ : Set ((A × A) × A)) :=
  ⟨PartialGraphEquivalence SquaringDomain R h,subset_univ R⟩

theorem theorem_P105L041 (A : Type u) :
    ∃ R, Maximal (· ∈ PartialSquaringBijections A) R :=
  MaximalPartialGraphs SquaringDomain SquaringPreservesChainUnions
abbrev PartialSquaringBijectionsHaveMaximalMember := theorem_P105L041

theorem SquaringComplementCard {A : Type u} [Infinite A] (S : Set A) (hS : #S < #A) :
    #((SquaringDomain S)ᶜ : Set (A × A)) = #(Sᶜ : Set A) := by
  have ha := Cardinal.aleph0_le_mk A
  have hp : #((SquaringDomain S) : Set (A × A)) < #(A × A) := by
    rw [Cardinal.mk_setProd,Cardinal.mk_prod,Cardinal.lift_id,Cardinal.mul_eq_self ha]
    exact Cardinal.mul_lt_of_lt ha hS hS
  rw [Cardinal.mk_compl_of_infinite _ hp,Cardinal.mk_compl_of_infinite S hS,
    Cardinal.mk_prod,Cardinal.lift_id,Cardinal.mul_eq_self ha]

theorem theorem_P106L007 {A : Type u} [Infinite A]
    (R : Set ((A × A) × A)) (hR : Maximal (· ∈ PartialSquaringBijections A) R) :
    (Prod.snd '' R).Infinite ∧ Nonempty ((Prod.snd '' R) ≃ A) := by
  have he : #(Prod.snd '' R) = #A := by
    apply le_antisymm (Cardinal.mk_set_le _)
    apply le_of_not_gt
    intro hs
    obtain ⟨e⟩ := Cardinal.eq.mp (SquaringComplementCard (Prod.snd '' R) hs)
    obtain ⟨Q,hQ,hRQ,hsQ⟩ := ExtendPartialGraph SquaringDomain
      (by ext p; simp [SquaringDomain]) R hR.1 e
    have hall : univ ⊆ Prod.snd '' R := by
      rw [← hsQ]
      exact image_mono (hR.2 hQ hRQ)
    have hu : Prod.snd '' R = univ := eq_univ_of_univ_subset hall
    rw [hu,Cardinal.mk_univ] at hs
    exact lt_irrefl _ hs
  have hi : Infinite (Prod.snd '' R) := Cardinal.infinite_iff.mpr (by rw [he]; exact Cardinal.aleph0_le_mk A)
  exact ⟨Set.infinite_coe_iff.mp hi,Cardinal.eq.mp he⟩
abbrev MaximalSquaringDomainEquinumerousCarrier := @theorem_P106L007

theorem theorem_P105L029 {a : Cardinal.{u}} (ha : ℵ₀≤a) : a*a=a := Cardinal.mul_eq_self ha
abbrev InfiniteCardinalSquaresToItself := @theorem_P105L029

theorem exercise_P106L014 {a b : Cardinal.{u}} (ha : a ≠ 0) (hb : b ≠ 0)
    (hi : ℵ₀≤a ∨ ℵ₀≤b) : a+b=a*b ∧ a*b=max a b := by
  have hm : a*b=max a b := hi.elim (fun h => Cardinal.mul_eq_max_of_aleph0_le_left h hb)
    (fun h => Cardinal.mul_eq_max_of_aleph0_le_right ha h)
  exact ⟨(InfiniteCardinalSumIsMaximum hi).trans hm.symm,hm⟩
abbrev InfiniteCardinalSumEqualsProduct := @exercise_P106L014

theorem prose_candidate_P106L015 {a : Cardinal.{u}} (ha : ℵ₀≤a) (n : ℕ) (hn : 0<n) :
    a^(n : Cardinal.{u})=a := Cardinal.power_nat_eq ha hn
abbrev InfiniteCardinalPositiveFinitePower := @prose_candidate_P106L015

theorem prose_candidate_P104L014 {a b c : Cardinal.{u}}
    (ha : FiniteCardinal a) (hb : FiniteCardinal b) (h1a : 1<a) (h1b : 1<b) (hc : ℵ₀≤c) :
    a^c=b^c := by
  have h2a : 2≤a := Cardinal.two_le_iff_one_lt.mpr h1a
  have h2b : 2≤b := Cardinal.two_le_iff_one_lt.mpr h1b
  exact (Cardinal.power_eq_two_power hc h2a (ha.le.trans hc)).trans
    (Cardinal.power_eq_two_power hc h2b (hb.le.trans hc)).symm
abbrev FiniteBasesInfiniteExponentEqual := @prose_candidate_P104L014

end Halmos.NaiveSetTheory.Section24
