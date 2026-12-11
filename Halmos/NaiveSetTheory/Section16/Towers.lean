import Halmos.NaiveSetTheory.Section16.Extension

/-! The least tower and its comparability argument, for an inflationary one-point extension. -/
namespace Halmos.NaiveSetTheory.Section16
universe u
variable {α : Type u}

def definition_P072L012 (K : Set (Set α)) (g : Set α → Set α) (T : Set (Set α)) : Prop :=
  T ⊆ K ∧ ∅ ∈ T ∧ (∀ A ∈ T, g A ∈ T) ∧
    ∀ C ⊆ T, IsChain (· ⊆ ·) C → ⋃₀ C ∈ T
abbrev Tower := @definition_P072L012
theorem prose_candidate_P072L017 (X : Set α) (K : Set (Set α))
    (hK : DownwardChainUnionClosedFamily X K) (g : Set α → Set α)
    (hg : ∀ A ∈ K, g A ∈ K) : Tower K g K :=
  ⟨Set.Subset.rfl,ClosedFamilyContainsEmpty K hK.2.1 hK.2.2.2.1,hg,hK.2.2.2.2⟩
abbrev WholeFamilyIsTower := @prose_candidate_P072L017
theorem theorem_P072L017O02 (K : Set (Set α)) (g : Set α → Set α)
    (C : Set (Set (Set α))) (hne : C.Nonempty) (hC : ∀ T ∈ C, Tower K g T) : Tower K g (⋂₀ C) := by
  obtain ⟨T,hT⟩ := hne
  refine ⟨fun A hA => (hC T hT).1 (Set.mem_sInter.mp hA T hT),
    Set.mem_sInter.mpr (fun T hT => (hC T hT).2.1), ?_, ?_⟩
  · intro A hA
    exact Set.mem_sInter.mpr fun T hT => (hC T hT).2.2.1 A (Set.mem_sInter.mp hA T hT)
  · intro D hD hd
    exact Set.mem_sInter.mpr fun T hT => (hC T hT).2.2.2 D
      (fun A hA => Set.mem_sInter.mp (hD hA) T hT) hd
abbrev IntersectionOfTowers := @theorem_P072L017O02
def definition_P072L018 (K : Set (Set α)) (g : Set α → Set α) : Set (Set α) :=
  ⋂₀ {T | Tower K g T}
abbrev LeastTower := @definition_P072L018
theorem theorem_P072L018O02 (K : Set (Set α)) (g : Set α → Set α) (hK : Tower K g K) :
    Tower K g (LeastTower K g) ∧ ∀ T, Tower K g T → LeastTower K g ⊆ T :=
  ⟨theorem_P072L017O02 K g _ ⟨K,hK⟩ (fun _ h => h),
    fun T hT _ hA => Set.mem_sInter.mp hA T hT⟩
abbrev LeastTowerMinimal := @theorem_P072L018O02
abbrev definition_P072L020 (T : Set (Set α)) (C : Set α) :=
  C ∈ T ∧ ∀ A ∈ T, Relation.SymmGen (· ⊆ ·) A C
abbrev TowerComparableMember := @definition_P072L020
theorem theorem_P072L023 (K : Set (Set α)) (g : Set α → Set α) (hK : Tower K g K) :
    TowerComparableMember (LeastTower K g) ∅ :=
  ⟨(LeastTowerMinimal K g hK).1.2.1,fun _ _ => Or.inr (Set.empty_subset _)⟩
abbrev EmptyTowerMemberComparable := @theorem_P072L023
theorem theorem_P072L026 (K : Set (Set α)) (g : Set α → Set α) (hK : Tower K g K)
    (hs : ∀ A ∈ K, (g A \ A).Subsingleton) {C A : Set α}
    (hC : TowerComparableMember (LeastTower K g) C) (hA : A ∈ LeastTower K g) (hac : A ⊂ C) : g A ⊆ C := by
  have hT := (LeastTowerMinimal K g hK).1
  rcases hC.2 (g A) (hT.2.2.1 A hA) with h | h
  · exact h
  · obtain ⟨x,hxC,hxA⟩ := Set.exists_of_ssubset hac
    intro y hy
    by_cases hyA : y ∈ A
    · exact hac.subset hyA
    · have he := hs A (hT.1 hA) ⟨hy,hyA⟩ ⟨h hxC,hxA⟩
      exact he ▸ hxC
abbrev ExtensionBelowComparableMember := @theorem_P072L026
def definition_P072L031 (T : Set (Set α)) (g : Set α → Set α) (C : Set α) : Set (Set α) :=
  {A ∈ T | A ⊆ C ∨ g C ⊆ A}
abbrev ComparableMemberAuxiliaryFamily := @definition_P072L031
theorem theorem_P072L033 (K : Set (Set α)) (g : Set α → Set α) (hK : Tower K g K)
    (hi : ∀ A ∈ K, A ⊆ g A) (hs : ∀ A ∈ K, (g A \ A).Subsingleton)
    {C : Set α} (hC : TowerComparableMember (LeastTower K g) C) :
    Tower K g (ComparableMemberAuxiliaryFamily (LeastTower K g) g C) := by
  classical
  have hT := (LeastTowerMinimal K g hK).1
  refine ⟨fun A hA => hT.1 hA.1, ⟨hT.2.1,Or.inl (Set.empty_subset _)⟩, ?_, ?_⟩
  · rintro A ⟨hA,hAC⟩
    refine ⟨hT.2.2.1 A hA, ?_⟩
    rcases hAC with hac | hca
    · by_cases he : A = C
      · subst A; exact Or.inr Set.Subset.rfl
      · exact Or.inl (theorem_P072L026 K g hK hs hC hA (Set.ssubset_iff_subset_ne.mpr ⟨hac,he⟩))
    · exact Or.inr (hca.trans (hi A (hT.1 hA)))
  · intro D hD hd
    refine ⟨hT.2.2.2 D (fun A hA => (hD hA).1) hd, ?_⟩
    by_cases h : ∀ A ∈ D, A ⊆ C
    · exact Or.inl (Set.sUnion_subset h)
    · push Not at h
      obtain ⟨A,hA,hnot⟩ := h
      exact Or.inr (((hD hA).2.resolve_left hnot).trans (Set.subset_sUnion_of_mem hA))
abbrev ComparableAuxiliaryFamilyIsTower := @theorem_P072L033
theorem theorem_P072L041 (K : Set (Set α)) (g : Set α → Set α) (hK : Tower K g K)
    (hi : ∀ A ∈ K, A ⊆ g A) (hs : ∀ A ∈ K, (g A \ A).Subsingleton)
    {C : Set α} (hC : TowerComparableMember (LeastTower K g) C) :
    ComparableMemberAuxiliaryFamily (LeastTower K g) g C = LeastTower K g :=
  Set.Subset.antisymm (fun _ h => h.1)
    ((LeastTowerMinimal K g hK).2 _ (theorem_P072L033 K g hK hi hs hC))
abbrev ComparableAuxiliaryFamilyEqualsLeastTower := @theorem_P072L041
theorem theorem_P072L043 (K : Set (Set α)) (g : Set α → Set α) (hK : Tower K g K)
    (hi : ∀ A ∈ K, A ⊆ g A) (hs : ∀ A ∈ K, (g A \ A).Subsingleton)
    {C : Set α} (hC : TowerComparableMember (LeastTower K g) C) :
    TowerComparableMember (LeastTower K g) (g C) := by
  have hT := (LeastTowerMinimal K g hK).1
  refine ⟨hT.2.2.1 C hC.1,fun A hA => ?_⟩
  have hU : A ∈ ComparableMemberAuxiliaryFamily (LeastTower K g) g C :=
    (theorem_P072L041 K g hK hi hs hC).symm ▸ hA
  exact hU.2.imp (fun h => h.trans (hi C (hT.1 hC.1))) id
abbrev ChoiceExtensionPreservesComparability := @theorem_P072L043
theorem theorem_P073L010 (K : Set (Set α)) (g : Set α → Set α) (hK : Tower K g K)
    (D : Set (Set α)) (hD : ∀ C ∈ D, TowerComparableMember (LeastTower K g) C)
    (hd : IsChain (· ⊆ ·) D) : TowerComparableMember (LeastTower K g) (⋃₀ D) := by
  classical
  have hT := (LeastTowerMinimal K g hK).1
  refine ⟨hT.2.2.2 D (fun C hC => (hD C hC).1) hd,fun A hA => ?_⟩
  by_cases h : ∀ C ∈ D, C ⊆ A
  · exact Or.inr (Set.sUnion_subset h)
  · push Not at h
    obtain ⟨C,hC,hn⟩ := h
    exact Or.inl (((hD C hC).2 A hA).resolve_right hn |>.trans (Set.subset_sUnion_of_mem hC))
abbrev UnionOfComparableTowerChainComparable := @theorem_P073L010
theorem prose_candidate_P073L011 (K : Set (Set α)) (g : Set α → Set α) (hK : Tower K g K)
    (hi : ∀ A ∈ K, A ⊆ g A) (hs : ∀ A ∈ K, (g A \ A).Subsingleton) :
    Tower K g {C | TowerComparableMember (LeastTower K g) C} :=
  ⟨fun _ h => (LeastTowerMinimal K g hK).1.1 h.1, theorem_P072L023 K g hK,
    fun _ h => theorem_P072L043 K g hK hi hs h,
    fun D hD hd => theorem_P073L010 K g hK D (fun _ h => hD h) hd⟩
abbrev ComparableMembersFormTower := @prose_candidate_P073L011
theorem prose_candidate_P073L012 (K : Set (Set α)) (g : Set α → Set α) (hK : Tower K g K)
    (hi : ∀ A ∈ K, A ⊆ g A) (hs : ∀ A ∈ K, (g A \ A).Subsingleton) :
    IsChain (· ⊆ ·) (LeastTower K g) := by
  have hsub := (LeastTowerMinimal K g hK).2 _ (prose_candidate_P073L011 K g hK hi hs)
  intro A hA B hB _
  exact (hsub hB).2 A hA
abbrev LeastTowerIsChain := @prose_candidate_P073L012
theorem theorem_P073L013 (K : Set (Set α)) (g : Set α → Set α) (hK : Tower K g K)
    (hi : ∀ A ∈ K, A ⊆ g A) (hs : ∀ A ∈ K, (g A \ A).Subsingleton) :
    ⋃₀ LeastTower K g ∈ LeastTower K g ∧ g (⋃₀ LeastTower K g) = ⋃₀ LeastTower K g := by
  have hT := (LeastTowerMinimal K g hK).1
  have hU := hT.2.2.2 _ Set.Subset.rfl (prose_candidate_P073L012 K g hK hi hs)
  exact ⟨hU,Set.Subset.antisymm (Set.subset_sUnion_of_mem (hT.2.2.1 _ hU)) (hi _ (hT.1 hU))⟩
abbrev UnionOfLeastTowerFixed := @theorem_P073L013

end Halmos.NaiveSetTheory.Section16
