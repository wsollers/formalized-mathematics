import Halmos.NaiveSetTheory.Section16.Chains
import Mathlib.Order.UpperLower.Basic

/-! The source's closed families and choice extension map. -/
namespace Halmos.NaiveSetTheory.Section16
universe u
variable {α : Type u}

def definition_P071L029 (X : Set α) (K : Set (Set α)) : Prop :=
  X.Nonempty ∧ K.Nonempty ∧ K ⊆ 𝒫 X ∧ IsLowerSet K ∧
    ∀ C ⊆ K, IsChain (· ⊆ ·) C → ⋃₀ C ∈ K
abbrev DownwardChainUnionClosedFamily := @definition_P071L029
theorem prose_candidate_P071L031 (K : Set (Set α)) (hne : K.Nonempty) (hd : IsLowerSet K) : ∅ ∈ K := by
  obtain ⟨A,hA⟩ := hne
  exact hd (Set.empty_subset A) hA
abbrev ClosedFamilyContainsEmpty := @prose_candidate_P071L031
def definition_P071L034 (X : Set α) (K : Set (Set α)) (A : Set α) : Set α :=
  {x ∈ X | insert x A ∈ K}
abbrev AdmissibleAdjunctionSet := @definition_P071L034
noncomputable def prose_candidate_P071L036 (X : Set α) (K : Set (Set α))
    (f : {B : Set α // B ⊆ X ∧ B.Nonempty} → α) (A : Set α) : Set α := by
  classical
  exact if h : (AdmissibleAdjunctionSet X K A \ A).Nonempty then
    insert (f ⟨AdmissibleAdjunctionSet X K A \ A, fun _ hx => hx.1.1, h⟩) A else A
noncomputable abbrev ChoiceExtensionMap := @prose_candidate_P071L036
theorem ChoiceExtensionMapsFamily (X : Set α) (K : Set (Set α))
    (f : {B : Set α // B ⊆ X ∧ B.Nonempty} → α) (hf : Section15.ChoiceFunction X f)
    {A : Set α} (hA : A ∈ K) : ChoiceExtensionMap X K f A ∈ K := by
  classical
  unfold ChoiceExtensionMap prose_candidate_P071L036
  split_ifs with h
  · exact (hf ⟨_, fun _ hx => hx.1.1,h⟩).1.2
  · exact hA
theorem prose_candidate_P071L037 (X : Set α) (K : Set (Set α))
    (hK : K ⊆ 𝒫 X) (hd : IsLowerSet K) {A : Set α} (hA : A ∈ K) :
    AdmissibleAdjunctionSet X K A \ A = ∅ ↔ Maximal (· ∈ K) A := by
  constructor
  · intro he
    refine ⟨hA,fun B hB hab x hx => ?_⟩
    by_contra hn
    have hm : x ∈ AdmissibleAdjunctionSet X K A \ A :=
      ⟨⟨hK hB hx,hd (Set.insert_subset hx hab) hB⟩,hn⟩
    simp [he] at hm
  · intro hm
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro x ⟨⟨_,hx⟩,hn⟩
    exact hn (hm.2 hx (Set.subset_insert x A) (Set.mem_insert x A))
abbrev NoAdmissibleNewPointIffMaximal := @prose_candidate_P071L037
theorem theorem_P071L039 (X : Set α) (K : Set (Set α))
    (hK : K ⊆ 𝒫 X) (hd : IsLowerSet K)
    (f : {B : Set α // B ⊆ X ∧ B.Nonempty} → α) (hf : Section15.ChoiceFunction X f)
    {A : Set α} (hA : A ∈ K) : ChoiceExtensionMap X K f A = A ↔ Maximal (· ∈ K) A := by
  classical
  rw [← prose_candidate_P071L037 X K hK hd hA]
  unfold ChoiceExtensionMap prose_candidate_P071L036
  split_ifs with h
  · have hn := (hf ⟨_,fun _ hx => hx.1.1,h⟩).2
    simp only [Set.insert_eq_self, hn, false_iff]
    exact h.ne_empty
  · simp [Set.not_nonempty_iff_eq_empty.mp h]
abbrev ChoiceExtensionFixedIffMaximal := @theorem_P071L039
theorem theorem_P072L009 (X : Set α) (K : Set (Set α))
    (f : {B : Set α // B ⊆ X ∧ B.Nonempty} → α) (A : Set α) :
    A ⊆ ChoiceExtensionMap X K f A ∧
      ((ChoiceExtensionMap X K f A \ A) = ∅ ∨ ∃ x, ChoiceExtensionMap X K f A \ A = {x}) := by
  classical
  unfold ChoiceExtensionMap prose_candidate_P071L036
  split_ifs with h
  · refine ⟨Set.subset_insert _ _, ?_⟩
    by_cases hx : f ⟨_,fun _ hx => hx.1.1,h⟩ ∈ A
    · left; simp [Set.insert_eq_of_mem hx]
    · right; exact ⟨_, by ext x; simp [hx]; tauto⟩
  · exact ⟨Set.Subset.rfl,Or.inl Set.sdiff_self⟩
abbrev ChoiceExtensionAddsAtMostOne := @theorem_P072L009

end Halmos.NaiveSetTheory.Section16
