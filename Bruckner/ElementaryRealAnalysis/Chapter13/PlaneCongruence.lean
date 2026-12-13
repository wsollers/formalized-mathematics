import Bruckner.ElementaryRealAnalysis.Chapter11.Coordinates
import Bruckner.ElementaryRealAnalysis.Chapter13.PlaneCongruenceAngle
import Bruckner.ElementaryRealAnalysis.Chapter13.PlaneCongruenceOrbit
import Mathlib.Algebra.AlgebraicCard
import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.MetricSpace.IsometricSMul

/-! §13.15.15, PDF 949:25–950:9 (printed 927–928).
Transport the complex formulas by the real orthonormal basis `(1, I)`.
All three congruences act on the entire Euclidean plane. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter13

open Chapter11 Metric Set

-- This independent choice argument does not identify any particular angle.
theorem exercise_13_15_15_unit : ∃ u : ℂ, ‖u‖ = 1 ∧ Transcendental ℤ u := by
  by_contra h
  let f : ℝ → ℂ := fun t => Circle.exp t
  have hf : MapsTo f (Icc 0 Real.pi) {z : ℂ | IsAlgebraic ℤ z} := by
    intro t _
    change IsAlgebraic ℤ (f t)
    by_contra ht
    exact h ⟨f t, Circle.norm_coe (Circle.exp t), ht⟩
  have hinj : InjOn f (Icc 0 Real.pi) := by
    have hlen : Real.pi - 0 < 2 * Real.pi := by
      rw [sub_zero, two_mul]
      exact lt_add_of_pos_right _ Real.pi_pos
    intro t ht s hs he
    exact Circle.exp_injOn_Icc hlen ht hs (Circle.coe_injective he)
  have hc := hf.countable_of_injOn hinj (Algebraic.countable ℤ ℂ)
  rw [← Cardinal.le_aleph0_iff_set_countable, Cardinal.mk_Icc_real Real.pi_pos] at hc
  exact Cardinal.aleph0_lt_continuum.not_ge hc

abbrev UnitCircleContainsATranscendentalNumber := exercise_13_15_15_unit

def exercise_13_15_15_congruences (u : ℂ) : Prop :=
  let E : ℂ ≃ᵢ Rn 2 := Complex.orthonormalBasisOneI.repr.toIsometryEquiv
  let S := E '' TranslationRotationOrbit u
  let R := E '' ZeroConstantOrbitPart u
  let T := E '' RemainingOrbitPart u
  R.Nonempty ∧ T.Nonempty ∧ Disjoint R T ∧ S = R ∪ T ∧
    ∃ t r : Rn 2 ≃ᵢ Rn 2,
      (∀ z : ℂ, t (E z) = E (z + 1)) ∧ (∀ z : ℂ, r (E z) = E (u * z)) ∧
      t '' S = T ∧ r '' S = R ∧ (r.symm.trans t) '' R = T

abbrev AmbientPlaneOrbitCongruences := exercise_13_15_15_congruences

theorem exercise_13_15_15_general {u : ℂ} (hn : ‖u‖ = 1) (hu : Transcendental ℤ u) :
    AmbientPlaneOrbitCongruences u := by
  let E : ℂ ≃ᵢ Rn 2 := Complex.orthonormalBasisOneI.repr.toIsometryEquiv
  let v : Circle := ⟨u, mem_sphere_zero_iff_norm.mpr hn⟩
  let t := (E.symm.trans (IsometryEquiv.addRight (1 : ℂ))).trans E
  let r := (E.symm.trans (rotation v).toIsometryEquiv).trans E
  have ht (z : ℂ) : t (E z) = E (z + 1) := by
    change E (E.symm (E z) + 1) = _
    rw [E.symm_apply_apply]
  have hr (z : ℂ) : r (E z) = E (u * z) := by
    change E (u * E.symm (E z)) = _
    rw [E.symm_apply_apply]
  obtain ⟨hT, hR, hd, hU⟩ := exercise_13_15_15_images hu
  have htS : t '' (E '' TranslationRotationOrbit u) = E '' RemainingOrbitPart u := by
    rw [← hT, image_image, image_image]
    simp only [ht]
  have hrS : r '' (E '' TranslationRotationOrbit u) = E '' ZeroConstantOrbitPart u := by
    rw [← hR, image_image, image_image]
    simp only [hr]
  have hS : (E '' TranslationRotationOrbit u).Nonempty :=
    ⟨E 0, 0, Relation.ReflTransGen.refl, rfl⟩
  refine ⟨?_, ?_, disjoint_image_of_injective E.injective hd, ?_, t, r, ht, hr, htS, hrS, ?_⟩
  · rw [← hrS]
    exact hS.image r
  · rw [← htS]
    exact hS.image t
  · rw [hU, image_union]
  · have hcomp : (fun x : Rn 2 => (r.symm.trans t) (r x)) = t := by
      funext x
      rw [IsometryEquiv.trans_apply, IsometryEquiv.symm_apply_apply]
    rw [← hrS, image_image, hcomp]
    exact htS

abbrev EveryTranscendentalUnitGivesPlaneCongruences := @exercise_13_15_15_general

theorem exercise_13_15_15 :
    let u := Complex.exp Complex.I
    (fun z : ℂ => z + 1) '' TranslationRotationOrbit u = RemainingOrbitPart u ∧
    (fun z : ℂ => u * z) '' TranslationRotationOrbit u = ZeroConstantOrbitPart u ∧
    AmbientPlaneOrbitCongruences u := by
  obtain ⟨ht, hr, _, _⟩ := exercise_13_15_15_images exercise_13_15_15_transcendental
  have hn : ‖Complex.exp Complex.I‖ = 1 := by
    rw [Complex.norm_exp, Complex.I_re, Real.exp_zero]
  exact ⟨ht, hr, exercise_13_15_15_general hn exercise_13_15_15_transcendental⟩

abbrev DisjointPlaneSetsCongruentToEachOtherAndTheirUnion := exercise_13_15_15

end Bruckner.ElementaryRealAnalysis.Chapter13
