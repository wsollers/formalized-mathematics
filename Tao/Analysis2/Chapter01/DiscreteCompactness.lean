import Tao.Analysis2.Chapter01.HeineBorel

/-! PDF 34, 37. Discrete counterexample to unrestricted Heine–Borel,
and the compactness criterion for discrete spaces. -/

namespace Tao.Analysis2.Chapter01

noncomputable section

open Set
open scoped Classical

theorem exercise_1_5_12_a (X : Type*) : CompleteIn (discreteDistance (X := X)) := by
  intro u hu
  obtain ⟨N, hN⟩ := hu 1 zero_lt_one
  refine ⟨u N, proposition_1_1_19.mpr ⟨N, by omega, fun k hk => ?_⟩⟩
  by_contra hne
  have h := hN k hk N le_rfl
  simp [discreteDistance, hne] at h

abbrev DiscreteComplete := exercise_1_5_12_a

lemma discreteBounded (X : Type*) : BoundedIn (discreteDistance (X := X)) univ := by
  intro x
  refine ⟨2, by norm_num, fun y _ => ?_⟩
  change discreteDistance y x < 2
  unfold discreteDistance
  split <;> norm_num

lemma noDiscreteSubsequence {X : Type*} {u : ℕ → X} (hu : Function.Injective u) :
    ¬ ∃ v x, Subsequence v u ∧ ConvergesIn discreteDistance 0 v x := by
  rintro ⟨v, x, ⟨φ, hφ, hv⟩, hx⟩
  obtain ⟨N, _, hN⟩ := proposition_1_1_19.mp hx
  have heq := (hN N le_rfl).trans (hN (N + 1) (Nat.le_succ _)).symm
  rw [hv, hv] at heq
  exact (hφ (Nat.lt_succ_self N)).ne (hu heq)

theorem p034_l05 :
    CompleteIn (discreteDistance (X := ℤ)) ∧
    ClosedIn (discreteDistance (X := ℤ)) univ ∧
    BoundedIn (discreteDistance (X := ℤ)) univ ∧
    ¬ CompactIn (discreteDistance (X := ℤ)) ∧
    ¬ ∃ v x, Subsequence v (fun k : ℕ => (k : ℤ) + 1) ∧ ConvergesIn discreteDistance 0 v x := by
  have h := noDiscreteSubsequence (u := fun k : ℕ => (k : ℤ) + 1)
    (fun i j hij => by dsimp only at hij; omega)
  exact ⟨exercise_1_5_12_a _, (remark_1_2_14 (example_1_1_11 ℤ)).2.1.2.2,
    discreteBounded _, fun hc => h (hc _), h⟩

abbrev DiscreteIntegersNotCompact := p034_l05

theorem exercise_1_5_12_b (X : Type*) : CompactIn (discreteDistance (X := X)) ↔ Finite X := by
  constructor
  · intro h
    by_contra hn
    letI : Infinite X := not_finite_iff_infinite.mp hn
    exact noDiscreteSubsequence (Infinite.natEmbedding X).injective (h _)
  · intro h
    letI := asMetricSpace (example_1_1_11 X)
    have hc : CompactSubset discreteDistance (univ : Set X) :=
      (compactBridge _).mpr (Set.finite_univ.isCompact)
    intro u
    obtain ⟨x, _, φ, hφ, hx⟩ := (compactSubsetCriterion _ _).mp hc u (fun _ => mem_univ _)
    exact ⟨u ∘ φ, x, ⟨φ, hφ, fun _ => rfl⟩, hx⟩

abbrev DiscreteCompactIffFinite := exercise_1_5_12_b

end
end Tao.Analysis2.Chapter01
