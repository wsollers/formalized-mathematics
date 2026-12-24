import Mathlib.Analysis.Complex.Cardinality
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Topology.Algebra.Module.Basic

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Set Cardinal

-- PDF 58:14–16. The n coordinate vectors are a basis.
theorem example_10_1_1 (n : ℕ) :
    Module.finrank ℝ (Fin n → ℝ) = n ∧ Module.finrank ℂ (Fin n → ℂ) = n :=
  ⟨Module.finrank_fin_fun ℝ, Module.finrank_fin_fun ℂ⟩

variable (K : Type) [Field K]

-- PDF 58:17–21. The same pointwise rules work with any index set.
theorem example_10_1_2 (ι : Type*) (x y : ι → K) (c : K) (i : ι) :
    (x+y) i = x i + y i ∧ (c • x) i = c * x i := ⟨rfl, rfl⟩

open Classical in
def coordinateVector {ι : Type*} (i j : ι) : K := if j = i then 1 else 0

-- Evaluate a finite relation at each of its indices.
theorem p058_l22 (ι : Type*) : LinearIndependent K (coordinateVector K (ι := ι)) := by
  classical
  apply linearIndependent_iff'.mpr
  intro indices coefficient relation i inside
  have value := congrFun relation i
  simpa [Finset.sum_apply, coordinateVector, inside] using value

-- PDF 58:21–25. The countable independent family proves the lower
-- bound on dimension. A continuum of geometric sequences gives more.
theorem p058_l23 :
    (∀ s : Finset ℕ, LinearIndependent K (fun i : s => coordinateVector K i.val)) ∧
    ℵ₀ ≤ Module.rank K (ℕ → K) := by
  refine ⟨fun _ => (p058_l22 K ℕ).comp _ Subtype.val_injective, ?_⟩
  simpa using (p058_l22 K ℕ).cardinal_le_rank

private def shift : Module.End K (ℕ → K) where
  toFun x n := x (n+1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

-- The first coordinate is 1, including for the sequence with ratio 0.
-- Shifting multiplies each sequence by its own ratio.
theorem p058_l24 (K : Type) [Field K] :
    LinearIndependent K (fun t : K => fun n : ℕ => t^n) := by
  apply (shift K).eigenvectors_linearIndependent' id Function.injective_id
  intro t
  constructor
  · apply Module.End.mem_eigenspace_iff.mpr
    funext n
    exact pow_succ' t n
  intro zero
  have initial := congrFun zero 0
  simp at initial

-- The upper bound counts all sequences before choosing a basis.
private theorem sequenceRank (size : #K = 𝔠) : Module.rank K (ℕ → K) = 𝔠 := by
  apply le_antisymm
  · refine (rank_le_card K (ℕ → K)).trans_eq ?_
    rw [mk_arrow, lift_id, lift_id, size, mk_nat, continuum_power_aleph0]
  exact size.symm.trans_le (p058_l24 K).cardinal_le_rank

theorem p058_l25_corrected :
    Module.rank ℝ (ℕ → ℝ) = 𝔠 ∧ Module.rank ℂ (ℕ → ℂ) = 𝔠 :=
  ⟨sequenceRank ℝ mk_real, sequenceRank ℂ mk_complex⟩

theorem p058_l25_obstruction :
    ¬ Module.rank ℝ (ℕ → ℝ) ≤ ℵ₀ ∧ ¬ Module.rank ℂ (ℕ → ℂ) ≤ ℵ₀ := by
  rw [p058_l25_corrected.1, p058_l25_corrected.2]
  exact ⟨aleph0_lt_continuum.not_ge, aleph0_lt_continuum.not_ge⟩

-- PDF 58:26–28. Finite linear combinations give precisely those
-- sequences which vanish from some point on.
def p058_l26 : Submodule K (ℕ → K) :=
  Submodule.span K (range (coordinateVector K))

theorem p058_l27 (x : ℕ → K) :
    x ∈ p058_l26 K ↔ ∃ N, ∀ n ≥ N, x n = 0 := by
  constructor
  · intro hx
    refine Submodule.span_induction (p := fun y _ => ∃ N, ∀ n ≥ N, y n = 0)
      ?_ ⟨0, fun _ _ => rfl⟩ ?_ ?_ hx
    · rintro _ ⟨i, rfl⟩
      exact ⟨i+1, fun n large => by simp [coordinateVector, show n ≠ i by omega]⟩
    · rintro u v _ _ ⟨M, left⟩ ⟨N, right⟩
      refine ⟨max M N, fun n large => ?_⟩
      simp [left n (le_trans (le_max_left _ _) large), right n (le_trans (le_max_right _ _) large)]
    rintro c u _ ⟨N, tail⟩
    exact ⟨N, fun n large => by simp [tail n large]⟩
  rintro ⟨N, tail⟩
  have expansion : x = ∑ i ∈ Finset.range N, x i • coordinateVector K i := by
    funext n
    by_cases early : n < N
    · simp [Finset.sum_apply, coordinateVector, early]
    simp [Finset.sum_apply, coordinateVector, early, tail n (not_lt.mp early)]
  rw [expansion]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
    (Submodule.subset_span (mem_range_self i))

theorem p058_l28 : Module.rank K (p058_l26 K) = ℵ₀ := by
  have basis := Module.Basis.span (p058_l22 K ℕ)
  exact basis.mk_eq_rank''.symm.trans mk_nat

-- PDF 58:29–59:9. Point masses on the interval have the same
-- independence proof, now with a whole continuum of indices.
theorem example_10_1_3 (a b : ℝ) (x y : Icc a b → K) (c : K) (t : Icc a b) :
    (x+y) t = x t + y t ∧ (c • x) t = c * x t := example_10_1_2 K _ x y c t

theorem p059_l03 {a b : ℝ} (nondegenerate : a < b) :
    LinearIndependent K (coordinateVector K (ι := Icc a b)) ∧ #(Icc a b) = 𝔠 :=
  ⟨p058_l22 K _, mk_Icc_real nondegenerate⟩

-- PDF 59:10–11. Closure of the continuous functions is algebraic.
def p059_l10 (K : Type) [NormedField K] (a b : ℝ) : Submodule K (Icc a b → K) where
  carrier := {f | Continuous f}
  zero_mem' := continuous_const
  add_mem' := fun hf hg => Continuous.add hf hg
  smul_mem' := fun _ _ hf => continuous_const.smul hf

-- PDF 59:12–18. Operations in binary and finite products.
theorem example_10_1_4 {V W : Type*} [AddCommGroup V] [AddCommGroup W]
    [Module K V] [Module K W] (x y : V × W) (c : K) :
    x + y = (x.1 + y.1, x.2 + y.2) ∧ c • x = (c • x.1, c • x.2) := ⟨rfl, rfl⟩

theorem p059_l16 {n : ℕ} {V : Fin n → Type*} [∀ i, AddCommGroup (V i)]
    [∀ i, Module K (V i)] (x y : ∀ i, V i) (c : K) (i : Fin n) :
    (x+y) i = x i + y i ∧ (c • x) i = c • x i := ⟨rfl, rfl⟩

abbrev RealAndComplexCoordinateDimensions := example_10_1_1
abbrev PointwiseVectorOperations := @example_10_1_2
abbrev IndependentCoordinateVectors := @p058_l22
abbrev CountablyManyIndependentSequences := @p058_l23
abbrev IndependentGeometricSequences := @p058_l24
abbrev DimensionOfAllSequences := p058_l25_corrected
abbrev AllSequencesHaveUncountableDimension := p058_l25_obstruction
abbrev FiniteSequenceSubspace := @p058_l26
abbrev CoordinateSpanIsEventuallyZero := @p058_l27
abbrev DimensionOfFiniteSequences := @p058_l28
abbrev IntervalFunctionSpace := @example_10_1_3
abbrev IndependentPointMasses := @p059_l03
abbrev ContinuousFunctionSubspace := @p059_l10
abbrev BinaryProductOperations := @example_10_1_4
abbrev FiniteProductOperations := @p059_l16

end
end Zorich.MathematicalAnalysis2.Chapter10
