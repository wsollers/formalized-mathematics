import OSearcoid.MetricSpaces.Chapter07.Subspaces
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension

noncomputable section
namespace OSearcoid.MetricSpaces.Chapter07

open Set Metric Filter Bornology Chapter06
open scoped Topology Pointwise

variable {K E : Type*} [NormedField K] [NormedAddCommGroup E] [NormedSpace K E]
  {V : Submodule K E} {a : E}

theorem p301_l48 (outside : a ∉ V) (x : E)
    (covered : x ∈ Submodule.span K (insert a (V : Set E))) :
    ∃! pair : K × V, x = pair.1 • a + (pair.2 : E) := by
  obtain ⟨scalar, rest, member, expression⟩ := Submodule.mem_span_insert.mp covered
  rw [Submodule.span_eq] at member
  refine ⟨(scalar, ⟨rest, member⟩), expression, ?_⟩
  rintro ⟨c, v⟩ same
  change x = c • a + (v : E) at same
  have equal : c = scalar := by
    by_contra different
    have difference : (c - scalar) • a = rest - v.val := by
      rw [sub_smul]
      exact sub_eq_sub_iff_add_eq_add.mpr (by rw [← same, add_comm rest, ← expression])
    have inSpan := V.smul_mem (c - scalar)⁻¹ (V.sub_mem member v.property)
    rw [← difference, inv_smul_smul₀ (sub_ne_zero.mpr different)] at inSpan
    exact outside inSpan
  subst c
  exact Prod.ext rfl (Subtype.ext (add_left_cancel (same.symm.trans expression)))
abbrev AdjoiningOneIndependentVectorGivesUniqueCoordinates := @p301_l48

theorem p301_l50 (closed : IsClosed (V : Set E)) (outside : a ∉ V) :
    0 < infDist a (V : Set E) :=
  (closed.notMem_iff_infDist_pos ⟨0, V.zero_mem⟩).mp outside
abbrev ClosedSubspaceHasPositiveGapToAnOutsideGenerator := @p301_l50

theorem p301_l52 (c : K) {v : E} (member : v ∈ V) :
    ‖c‖ * infDist a (V : Set E) = infDist (c • a) (V : Set E) ∧
    infDist (c • a) (V : Set E) ≤ ‖c • a + v‖ := by
  constructor
  · by_cases zero : c = 0
    · simp [zero, infDist_zero_of_mem (show (0 : E) ∈ (V : Set E) from V.zero_mem)]
    have invariant : c • (V : Set E) = (V : Set E) := by
      apply Subset.antisymm
      · rintro _ ⟨y, member, rfl⟩
        exact V.smul_mem c member
      intro y member
      exact ⟨c⁻¹ • y, V.smul_mem c⁻¹ member, smul_inv_smul₀ zero y⟩
    have scaled := infDist_smul₀ zero (V : Set E) a
    rw [invariant] at scaled
    exact scaled.symm
  simpa [dist_eq_norm] using infDist_le_dist_of_mem
    (x := c • a) (s := (V : Set E)) (V.neg_mem member)
abbrev DistanceToASubspaceScalesAndBoundsTheCoefficient := @p301_l52

theorem p301_l51 (closed : IsClosed (V : Set E)) (outside : a ∉ V)
    (c : ℕ → K) (v : ℕ → E) (inside : ∀ n, v n ∈ V)
    (bound : IsBounded (range fun n => c n • a + v n)) :
    IsBounded (range c) ∧ IsBounded (range v) := by
  obtain ⟨R, majorant⟩ := isBounded_iff_forall_norm_le.mp bound
  have scalarBound (n : ℕ) : ‖c n‖ ≤ R / infDist a (V : Set E) := by
    obtain ⟨scaled, estimate⟩ := p301_l52 (a := a) (c n) (inside n)
    exact (le_div_iff₀ (p301_l50 closed outside)).mpr
      (scaled.le.trans (estimate.trans (majorant _ (mem_range_self n))))
  refine ⟨isBounded_iff_forall_norm_le.mpr ⟨_, forall_mem_range.mpr scalarBound⟩,
    isBounded_iff_forall_norm_le.mpr ⟨R + (R / infDist a (V : Set E)) * ‖a‖, ?_⟩⟩
  rintro _ ⟨n, rfl⟩
  calc
    ‖v n‖ = ‖(c n • a + v n) - c n • a‖ := by rw [add_sub_cancel_left]
    _ ≤ ‖c n • a + v n‖ + ‖c n • a‖ := norm_sub_le _ _
    _ ≤ _ := by
      rw [norm_smul]
      exact add_le_add (majorant _ (mem_range_self n))
        (mul_le_mul_of_nonneg_right (scalarBound n) (norm_nonneg _))
abbrev BoundedDecompositionsHaveBoundedComponents := @p301_l51

theorem p302_l03 (a : E) (c d : K) (v w : E) :
    ‖(c • a + v) - (d • a + w)‖ ≤ ‖c - d‖ * ‖a‖ + ‖v - w‖ := by
  rw [add_sub_add_comm, ← sub_smul, ← norm_smul]
  exact norm_add_le _ _
abbrev RecombinationErrorIsControlledByBothCoordinateErrors := @p302_l03

def extractsIn (S : Set E) : Prop :=
  ∀ x : ℕ → E, (∀ n, x n ∈ S) → IsBounded (range x) → ∃ z ∈ S, subsequenceLimit x z

theorem closedFromExtraction {S : Set E} (extract : extractsIn S) : IsClosed S := by
  apply isSeqClosed_iff_isClosed.mp
  intro x z inside limit
  obtain ⟨y, member, selection, increasing, selected⟩ :=
    extract x inside (theorem_7_6_1_ii limit)
  exact (tendsto_nhds_unique selected (limit.comp increasing.tendsto_atTop)) ▸ member

theorem p301_l45 : extractsIn ((⊥ : Submodule K E) : Set E) := by
  intro x inside _
  have zero : x = fun _ => 0 := funext fun n => (Submodule.mem_bot K).mp (inside n)
  subst x
  exact ⟨0, Submodule.zero_mem _, id, strictMono_id, tendsto_const_nhds⟩
abbrev ZeroSubspaceAlreadyAdmitsBoundedExtraction := @p301_l45

variable [ProperSpace K]

theorem p301_l54 (extract : extractsIn (V : Set E)) (outside : a ∉ V)
    (c : ℕ → K) (v : ℕ → E) (inside : ∀ n, v n ∈ V)
    (bound : IsBounded (range fun n => c n • a + v n)) :
    ∃ d : K, ∃ w ∈ V, subsequenceLimit (fun n => c n • a + v n) (d • a + w) := by
  obtain ⟨scalars, vectors⟩ := p301_l51 (closedFromExtraction extract) outside c v inside bound
  obtain ⟨d, first, increasing, converges⟩ :=
    theorem_7_11_1_iv.mp (theorem_7_11_1_i.mpr (inferInstance : ProperSpace K)) c scalars
  obtain ⟨w, member, second, strict, limit⟩ := extract (v ∘ first)
    (fun n => inside _) (vectors.subset (by rintro _ ⟨n, rfl⟩; exact mem_range_self _))
  exact ⟨d, w, member, first ∘ second, increasing.comp strict,
    ((converges.comp strict.tendsto_atTop).smul (tendsto_const_nhds (x := a))).add limit⟩
abbrev NestedSubsequencesConvergeAfterRecombination := @p301_l54

theorem finiteSpanExtraction (K : Type*) [NormedField K] [ProperSpace K] [NormedSpace K E]
    (generators : Finset E) : extractsIn ((Submodule.span K (generators : Set E)) : Set E) := by
  classical
  induction generators using Finset.induction_on with
  | empty => simpa using (p301_l45 (K := K) (E := E))
  | @insert a rest _ previous =>
    rw [Finset.coe_insert]
    by_cases dependent : a ∈ Submodule.span K (rest : Set E)
    · rw [Submodule.span_insert_eq_span dependent]
      exact previous
    intro x inside bounded
    choose c v member expression using fun n => Submodule.mem_span_insert.mp (inside n)
    have decomposition : x = fun n => c n • a + v n := funext expression
    rw [decomposition] at bounded ⊢
    obtain ⟨d, w, belongs, limit⟩ := p301_l54 previous dependent c v member bounded
    exact ⟨_, Submodule.mem_span_insert.mpr ⟨d, w, belongs, rfl⟩, limit⟩

theorem exercise_7_23 (K : Type*) [NormedField K] [ProperSpace K] [NormedSpace K E]
    [FiniteDimensional K E] : definition_7_11_2 E := by
  obtain ⟨generators, spans⟩ := (Module.finite_def.mp (inferInstance : Module.Finite K E))
  have extract := finiteSpanExtraction K generators
  rw [spans] at extract
  apply theorem_7_11_1_iv.mpr
  intro x bounded
  obtain ⟨z, _, limit⟩ := extract x (fun _ => Submodule.mem_top) bounded
  exact ⟨z, limit⟩
abbrev UniversalNearestPointsByInductionOnAFiniteSpanningFamily := @exercise_7_23

theorem example_7_13_5 [NormedSpace ℝ E] [FiniteDimensional ℝ E] : definition_7_11_2 E :=
  exercise_7_23 ℝ
abbrev FiniteDimensionalRealNormedSpacesHaveUniversalNearestPoints := @example_7_13_5

theorem p140_l05 [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    Nonempty (E ≃L[ℝ] (Fin (Module.finrank ℝ E) → ℝ)) :=
  ⟨ContinuousLinearEquiv.ofFinrankEq (Module.finrank_fin_fun ℝ).symm⟩
abbrev FiniteRealCoordinatesGiveATopologicalLinearIsomorphism := @p140_l05

theorem p140_l06 [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (coordinates : E ≃ₗ[ℝ] F) :
    Continuous coordinates ∧ Continuous coordinates.symm :=
  ⟨coordinates.toContinuousLinearEquiv.continuous,
    coordinates.toContinuousLinearEquiv.symm.continuous⟩
abbrev FiniteDimensionalLinearIdentificationsPreserveBothNormTopologies := @p140_l06

theorem p301_l44 [NormedSpace ℂ E] [FiniteDimensional ℂ E] : definition_7_11_2 E :=
  exercise_7_23 ℂ
abbrev TheSameInductionWorksForComplexNormedSpaces := @p301_l44

end OSearcoid.MetricSpaces.Chapter07
