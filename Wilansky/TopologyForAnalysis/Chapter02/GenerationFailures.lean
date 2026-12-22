import Wilansky.TopologyForAnalysis.Chapter02.BaseProblems

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter02
open Set Topology TopologicalSpace

def threeCandidates : Set (Set (Fin 4)) := {{0,1,2},{1,2,3},{1}}

theorem problem_2_6_112_hint : ⋃₀ threeCandidates = univ ∧
    ∀ U ∈ threeCandidates, ∀ V ∈ threeCandidates, ∀ x ∈ U ∩ V,
      ∃ W ∈ threeCandidates, W ⊆ U ∩ V := by
  have inEvery (U) (member : U ∈ threeCandidates) : (1 : Fin 4) ∈ U := by
    simp only [threeCandidates,mem_insert_iff,mem_singleton_iff] at member
    rcases member with rfl | rfl | rfl <;> simp
  constructor
  · apply eq_univ_of_forall
    intro x
    have cases : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by omega
    rcases cases with rfl | rfl | rfl | rfl <;> simp [threeCandidates]
  · exact fun U first V second _ _ => ⟨{1},by simp [threeCandidates],
      singleton_subset_iff.2 ⟨inEvery _ first,inEvery _ second⟩⟩
abbrev WeakenedIntersectionCondition := problem_2_6_112_hint

theorem problem_2_6_112 (t : TopologicalSpace (Fin 4)) :
    ¬ IsTopologicalBasis (t := t) threeCandidates := by
  letI := t
  intro basis
  obtain ⟨W,member,inside,included⟩ := basis.exists_subset_inter
    {0,1,2} (by simp [threeCandidates]) {1,2,3} (by simp [threeCandidates]) 2 (by simp)
  simp only [threeCandidates,mem_insert_iff,mem_singleton_iff] at member
  rcases member with rfl | rfl | rfl
  · simpa using included (show (0 : Fin 4) ∈ ({0,1,2} : Set (Fin 4)) by simp)
  · simpa using included (show (3 : Fin 4) ∈ ({1,2,3} : Set (Fin 4)) by simp)
  · simpa using inside
abbrev IntersectionMustKeepPoint := problem_2_6_112

def initialStage (n : ℕ) : TopologicalSpace ℕ where
  IsOpen U := U = univ ∨ U ⊆ Iic n
  isOpen_univ := .inl rfl
  isOpen_inter _ _ first second := by
    rcases first with rfl | small
    · rwa [univ_inter]
    exact .inr (inter_subset_left.trans small)
  isOpen_sUnion parts members := by
    by_cases whole : univ ∈ parts
    · exact .inl (eq_univ_of_univ_subset (subset_sUnion_of_mem whole))
    · exact .inr (sUnion_subset fun U member =>
        (members U member).resolve_left (fun full => whole (full ▸ member)))

theorem problem_2_6_204 :
    (∀ m n : ℕ, m ≤ n → initialStage n ≤ initialStage m) ∧
    ¬ IsTopology (⋃ n, {U | IsOpen[initialStage n] U}) := by
  constructor
  · intro m n order U opened
    exact opened.imp_right fun small _ inside => (small inside).trans order
  · intro topology
    let parts := range fun n : ℕ => ({n+1} : Set ℕ)
    have included : parts ⊆ ⋃ n, {U | IsOpen[initialStage n] U} := by
      rintro _ ⟨n,rfl⟩
      exact mem_iUnion.2 ⟨n+1,.inr (singleton_subset_iff.2 self_mem_Iic)⟩
    have contains (n : ℕ) : n+1 ∈ ⋃₀ parts := ⟨_,⟨n,rfl⟩,rfl⟩
    obtain ⟨n,opened⟩ := mem_iUnion.1 (topology.2.2.2 parts included (range_nonempty _))
    rcases opened with whole | bounded
    · obtain ⟨_,⟨m,rfl⟩,zero⟩ := (show (0:ℕ) ∈ ⋃₀ parts by rw [whole]; trivial)
      exact Nat.succ_ne_zero _ (mem_singleton_iff.1 zero).symm
    · exact (Nat.lt_succ_self n).not_ge (bounded (contains n))
abbrev IncreasingUnionFailsTopology := problem_2_6_204

end Wilansky.TopologyForAnalysis.Chapter02
