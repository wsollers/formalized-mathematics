import Halmos.NaiveSetTheory.Section17.Dyadic

/-! Transfinite induction and the first limit example. -/
namespace Halmos.NaiveSetTheory.Section17
universe u
variable {α : Type u} [PartialOrder α]

theorem theorem_P074L024 : WellOrderedSet (ℕ ×ₗ ℕ) := inferInstance
abbrev LexicographicNaturalPairsWellOrdered := theorem_P074L024
theorem theorem_P074L029 [WellOrderedSet α] (S : Set α)
    (h : ∀ x, Set.Iio x ⊆ S → x ∈ S) : S = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  exact wellFounded_lt.induction x (fun x ih => h x (fun y hy => ih y (Set.mem_Iio.mp hy)))
abbrev TransfiniteInduction := @theorem_P074L029
theorem theorem_P075L014 (S : Set ℕ) :
    (∀ n, Set.Iio n ⊆ S → n ∈ S) ↔ 0 ∈ S ∧ ∀ n ∈ S, n+1 ∈ S := by
  constructor
  · intro h
    have he := theorem_P074L029 S h
    simp [he]
  · rintro ⟨h0,hs⟩ n _
    exact Nat.rec h0 hs n
abbrev NaturalAndTransfiniteInductionAgree := theorem_P075L014
abbrev prose_candidate_P075L019 := WithTop ℕ
abbrev OmegaWithTopOrder := prose_candidate_P075L019
theorem theorem_P075L021 : WellOrderedSet (WithTop ℕ) := inferInstance
abbrev OmegaWithTopWellOrdered := theorem_P075L021
theorem theorem_P075L022 :
    Set.range (fun n : ℕ => (n : WithTop ℕ)) ⊂ Set.univ ∧
      (0 : WithTop ℕ) ∈ Set.range (fun n : ℕ => (n : WithTop ℕ)) ∧
      (∀ n : ℕ, ((n : WithTop ℕ) ∈ Set.range (fun n : ℕ => (n : WithTop ℕ))) →
        ((n+1 : ℕ) : WithTop ℕ) ∈ Set.range (fun n : ℕ => (n : WithTop ℕ))) ∧
      (⊤ : WithTop ℕ) ∉ Set.range (fun n : ℕ => (n : WithTop ℕ)) := by
  refine ⟨Set.ssubset_univ_iff.mpr ?_,⟨0,rfl⟩,fun n _ => ⟨n+1,rfl⟩,?_⟩
  · intro he
    have hm : (⊤ : WithTop ℕ) ∈ Set.range (fun n : ℕ => (n : WithTop ℕ)) := he.symm ▸ Set.mem_univ _
    simp at hm
  · simp
abbrev SuccessorInductionInsufficientAtLimit := theorem_P075L022
theorem theorem_P075L025 {a : α} (ha : IsLeast Set.univ a) : Set.Iio a = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro x hx
  exact (not_lt_of_ge (ha.2 (Set.mem_univ x))) hx
abbrev LeastElementHasEmptyInitialSegment := @theorem_P075L025

end Halmos.NaiveSetTheory.Section17
