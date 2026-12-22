import Laures.ABasicCourseInTopology.Chapter05.Actions
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.Algebra.Star.Unitary
import Mathlib.RepresentationTheory.Basic

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter05
open Matrix Set Topology
open scoped Matrix ContDiff Manifold

abbrev Mat (n : ℕ) (K : Type*) := Matrix (Fin n) (Fin n) K

open scoped Matrix.Norms.Operator in
theorem example_5_1_2_gl_two :
    IsOpenEmbedding (Units.val : (Mat 2 ℝ)ˣ → Mat 2 ℝ) ∧
    ∀ a b c d : ℝ, IsUnit !![a,b;c,d] ↔ a*d-b*c ≠ 0 := by
  refine ⟨Units.isOpenEmbedding_val, fun a b c d => ?_⟩
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, det_fin_two_of]
abbrev OpenMatrixChart := example_5_1_2_gl_two

theorem p094_l04 (a b c d e f g h : ℝ) :
    !![a,b;c,d] * !![e,f;g,h] = !![a*e+b*g,a*f+b*h;c*e+d*g,c*f+d*h] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
abbrev TwoByTwoProduct := p094_l04

theorem p094_l15 (a b c d : ℝ) (h : a*d-b*c ≠ 0) :
    (!![a,b;c,d] : Mat 2 ℝ)⁻¹ = (a*d-b*c)⁻¹ • !![d,-b;-c,a] := by
  rw [Matrix.inv_def, adjugate_fin_two_of, det_fin_two_of, Ring.inverse_eq_inv]
abbrev TwoByTwoInverse := p094_l15

variable (n : ℕ) (K : Type*) [RCLike K]

theorem example_5_1_2_gl : IsTopologicalGroup (Mat n K)ˣ := by infer_instance
abbrev GeneralLinearTopology := example_5_1_2_gl

theorem example_5_1_2_sl :
    IsTopologicalGroup (SpecialLinearGroup (Fin n) K) ∧
    IsClosedEmbedding (SpecialLinearGroup.toGL : SpecialLinearGroup (Fin n) K → (Mat n K)ˣ) ∧
    range (SpecialLinearGroup.toGL : SpecialLinearGroup (Fin n) K → (Mat n K)ˣ) =
      GeneralLinearGroup.det ⁻¹' {1} :=
  ⟨inferInstance, SpecialLinearGroup.isClosedEmbedding_toGL, SpecialLinearGroup.range_toGL⟩
abbrev DeterminantOneSubgroup := example_5_1_2_sl

private theorem closedUnitary : IsClosed (unitaryGroup (Fin n) K : Set (Mat n K)) :=
  isClosed_unitary

open scoped Matrix.Norms.Elementwise in
theorem example_5_1_2_unitary :
    IsTopologicalGroup (unitaryGroup (Fin n) K) ∧ CompactSpace (unitaryGroup (Fin n) K) := by
  refine ⟨inferInstance, isCompact_iff_compactSpace.mp ?_⟩
  apply (isCompact_closedBall (0 : Mat n K) 1).of_isClosed_subset (closedUnitary n K)
  intro A hA
  simpa [Metric.mem_closedBall] using entrywise_sup_norm_bound_of_unitary hA
abbrev OrthogonalAndUnitaryCompact := example_5_1_2_unitary

theorem example_5_1_2_special :
    IsTopologicalGroup (specialUnitaryGroup (Fin n) K) ∧
      CompactSpace (specialUnitaryGroup (Fin n) K) := by
  constructor
  · exact { continuous_mul := continuous_induced_rng.mpr
              ((continuous_subtype_val.comp continuous_fst).mul
                (continuous_subtype_val.comp continuous_snd))
            continuous_inv := continuous_induced_rng.mpr continuous_subtype_val.star }
  · have hu := isCompact_iff_compactSpace.mpr (example_5_1_2_unitary n K).2
    exact isCompact_iff_compactSpace.mp
      (hu.inter_right (isClosed_singleton.preimage continuous_id.matrix_det))
abbrev SpecialOrthogonalAndUnitaryCompact := example_5_1_2_special

private lemma rankOne (A : Mat 1 ℂ) :
    A ∈ unitaryGroup (Fin 1) ℂ ↔ ‖A 0 0‖ = 1 := by
  rw [mem_unitaryGroup_iff]
  have h : (A * star A) 0 0 = (‖A 0 0‖ ^ 2 : ℝ) := by
    simp [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Fin.sum_univ_one,
      Complex.mul_conj, Complex.normSq_eq_norm_sq]
  constructor
  · intro ha
    rw [ha, Matrix.one_apply_eq] at h
    have he : (1 : ℝ) = ‖A 0 0‖ ^ 2 := by exact_mod_cast h
    nlinarith [norm_nonneg (A 0 0)]
  · intro ha
    ext i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0, h, ha]
    simp

def example_5_1_2_circle : unitaryGroup (Fin 1) ℂ ≃ₜ Circle where
  toFun A := ⟨A.val 0 0, mem_sphere_zero_iff_norm.mpr ((rankOne _).mp A.property)⟩
  invFun z := ⟨Matrix.of (fun _ _ => (z : ℂ)), (rankOne _).mpr (Circle.norm_coe z)⟩
  left_inv A := Subtype.ext (Matrix.ext fun i j => by
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; rfl)
  right_inv _ := rfl
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_subtype_val.matrix_elem (0 : Fin 1) (0 : Fin 1)
  continuous_invFun := (continuous_matrix fun _ _ => continuous_subtype_val).subtype_mk _
abbrev RankOneUnitaryCircle := example_5_1_2_circle

abbrev remark_5_1_3 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (G : Type*) [Group G] [TopologicalSpace G] [ChartedSpace E G] :=
  ContMDiffMul 𝓘(ℝ,E) ∞ G
abbrev SmoothMultiplicationGroup := @remark_5_1_3

variable {n K} {G : Type*} [Group G] [TopologicalSpace G]

theorem example_5_1_6_matrix (A : G →* Mat n K) (hc : Continuous A) :
    definition_5_1_4_left (fun g v => A g *ᵥ v) :=
  ⟨(hc.comp continuous_fst).matrix_mulVec continuous_snd, by simp,
    fun g h v => by
      change A g *ᵥ (A h *ᵥ v) = A (g * h) *ᵥ v
      rw [mulVec_mulVec, map_mul]⟩
abbrev MatrixAction := @example_5_1_6_matrix

def p097_l08 (k : Type*) [Field k] (G V : Type*) [Group G] [TopologicalSpace G]
    [AddCommGroup V] [Module k V] [TopologicalSpace V] :=
  {ρ : Representation k G V // Continuous (fun p : G × V => ρ p.1 p.2)}
abbrev ContinuousRepresentation := p097_l08

private def asMatrices (ρ : Representation ℂ G (Fin n → ℂ)) : G →* (Mat n ℂ)ˣ where
  toFun g :=
    ⟨LinearMap.toMatrix' (ρ g), LinearMap.toMatrix' (ρ g⁻¹),
      by rw [← LinearMap.toMatrix'_mul, ← map_mul, mul_inv_cancel, map_one,
        LinearMap.toMatrix'_one],
      by rw [← LinearMap.toMatrix'_mul, ← map_mul, inv_mul_cancel, map_one,
        LinearMap.toMatrix'_one]⟩
  map_one' := Units.ext (by change LinearMap.toMatrix' (ρ 1) = 1; simp)
  map_mul' g h := Units.ext (by
    change LinearMap.toMatrix' (ρ (g*h)) = LinearMap.toMatrix' (ρ g) * LinearMap.toMatrix' (ρ h)
    rw [map_mul, LinearMap.toMatrix'_mul])

open scoped Matrix.Norms.Operator in
def p097_l11 (G : Type*) [Group G] [TopologicalSpace G] (n : ℕ) :
    p097_l08 ℂ G (Fin n → ℂ) ≃ {A : G →* (Mat n ℂ)ˣ // Continuous A} where
  toFun ρ := ⟨asMatrices ρ.val, by
    have h : Continuous (fun g => (asMatrices ρ.val g).val) := by
      refine continuous_matrix fun i j => ?_
      change Continuous (fun g => LinearMap.toMatrix' (ρ.val g) i j)
      simp_rw [LinearMap.toMatrix'_apply]
      exact (continuous_apply i).comp (ρ.property.comp (continuous_id.prodMk continuous_const))
    exact Units.isOpenEmbedding_val.isInducing.continuous_iff.mpr h⟩
  invFun A := ⟨{
    toFun := fun g => Matrix.toLin' (A.val g).val
    map_one' := by simp; rfl
    map_mul' := fun g h => by rw [map_mul, Units.val_mul, Matrix.toLin'_mul, Module.End.mul_eq_comp]
    }, (Units.continuous_val.comp (A.property.comp continuous_fst)).matrix_mulVec continuous_snd⟩
  left_inv ρ := Subtype.ext (MonoidHom.ext fun g => Matrix.toLin'_toMatrix' (ρ.val g))
  right_inv A := Subtype.ext (MonoidHom.ext fun g =>
    Units.ext (LinearMap.toMatrix'_toLin' (A.val g).val))
abbrev CoordinatesOfRepresentation := p097_l11

abbrev p097_l14 (A : G →* (Mat n ℂ)ˣ) := Function.Injective A
abbrev FaithfulMatrixRepresentation := @p097_l14

theorem p097_l18 [CompactSpace G] (A : G →* (Mat n ℂ)ˣ) (h : Continuous A)
    (ha : p097_l14 A) : IsClosedEmbedding A := h.isClosedEmbedding ha
abbrev FaithfulCompactImage := @p097_l18

end Laures.ABasicCourseInTopology.Chapter05
