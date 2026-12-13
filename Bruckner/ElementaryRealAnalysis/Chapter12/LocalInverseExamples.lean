import Bruckner.ElementaryRealAnalysis.Chapter12.LocalInverse
import Bruckner.ElementaryRealAnalysis.Chapter12.ChainExamples
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Ring

/-! §12.6.4. The polar map is locally invertible even at negative
radii. At the origin we disprove local injectivity directly, not by
inferring it from a zero determinant. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter12

open Chapter11 Real Set
open scoped Topology Matrix

namespace PlanarInverse

abbrev radial (r : ℝ → ℝ) (z : Rn 2) : Rn 2 :=
  !₂[r (z 0) * cos (z 1), r (z 0) * sin (z 1)]

theorem radialRegular {r : ℝ → ℝ} (h : ContDiff ℝ 1 r) :
    Regular (radial r) univ := by
  apply (regular_iff isOpen_univ).mpr
  apply ContDiff.contDiffOn
  apply (contDiff_piLp 2).mpr
  have hc (i : Fin 2) : ContDiff ℝ 1 (fun z : Rn 2 => z i) :=
    (EuclideanSpace.proj i : Rn 2 →L[ℝ] ℝ).contDiff
  intro i
  fin_cases i
  · exact (h.comp (hc 0)).mul (hc 1).cos
  · exact (h.comp (hc 0)).mul (hc 1).sin

theorem radialJacPair {r : ℝ → ℝ} {u d : ℝ} (h : HasDerivAt r d u) (v : ℝ) :
    Jac (radial r) !₂[u, v] =
      !![d * cos v, r u * (-sin v); d * sin v, r u * cos v] := by
  ext i j
  fin_cases i <;> fin_cases j
  · change Partial (fun z : Rn 2 => r (z 0) * cos (z 1)) 0 !₂[u, v] = d * cos v
    apply p713_l18
    apply ChainExamples.sliceX.mpr
    exact h.mul_const (cos v)
  · change Partial (fun z : Rn 2 => r (z 0) * cos (z 1)) 1 !₂[u, v] = r u * (-sin v)
    apply p713_l18
    apply ChainExamples.sliceY.mpr
    exact (Real.hasDerivAt_cos v).const_mul (r u)
  · change Partial (fun z : Rn 2 => r (z 0) * sin (z 1)) 0 !₂[u, v] = d * sin v
    apply p713_l18
    apply ChainExamples.sliceX.mpr
    exact h.mul_const (sin v)
  · change Partial (fun z : Rn 2 => r (z 0) * sin (z 1)) 1 !₂[u, v] = r u * cos v
    apply p713_l18
    apply ChainExamples.sliceY.mpr
    exact (Real.hasDerivAt_sin v).const_mul (r u)

theorem radialJac {r : ℝ → ℝ} (z : Rn 2) {d : ℝ} (h : HasDerivAt r d (z 0)) :
    Jac (radial r) z =
      !![d * cos (z 1), r (z 0) * (-sin (z 1)); d * sin (z 1), r (z 0) * cos (z 1)] := by
  have hz : (!₂[z 0, z 1] : Rn 2) = z := by
    ext i
    fin_cases i <;> rfl
  simpa only [hz] using radialJacPair h (z 1)

theorem radialDet {r : ℝ → ℝ} (z : Rn 2) {d : ℝ} (h : HasDerivAt r d (z 0)) :
    (Jac (radial r) z).det = d * r (z 0) := by
  rw [radialJac z h, Matrix.det_fin_two_of]
  calc
    _ = d * r (z 0) * (cos (z 1) ^ 2 + sin (z 1) ^ 2) := by ring
    _ = _ := by rw [Real.cos_sq_add_sin_sq, mul_one]

theorem afterOneTurn (r : ℝ → ℝ) (u : ℝ) :
    radial r !₂[u, 0] = !₂[r u, 0] ∧ radial r !₂[u, 2 * π] = !₂[r u, 0] ∧
    (!₂[u, 0] : Rn 2) ≠ !₂[u, 2 * π] := by
  refine ⟨?_, ?_, ?_⟩
  · simp [radial]
  · simp [radial, Real.cos_two_pi, Real.sin_two_pi]
  · intro he
    have h : (0 : ℝ) = 2 * π := congrArg (fun z : Rn 2 => z 1) he
    exact (ne_of_lt (mul_pos zero_lt_two Real.pi_pos)) h

abbrev complexSquare (z : Rn 2) : Rn 2 := !₂[z 0 ^ 2 - z 1 ^ 2, 2 * z 0 * z 1]

theorem oppositeAxisCollision (F : Rn 2 → Rn 2) (i : Fin 2)
    (he : ∀ t : ℝ, F (t • Axis i) = F ((-t) • Axis i)) :
    ∀ U ∈ 𝓝 (0 : Rn 2), ¬ InjOn F U ∧ ¬ ∃ S, LeftInvOn S F U := by
  intro U hU
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp hU
  have hv : ‖Axis i‖ = 1 := by simp [Axis, p713_l04, EuclideanSpace.norm_single]
  have hm (t : ℝ) (ht : |t| < r) : t • Axis i ∈ U := by
    apply hsub
    rw [Metric.mem_ball, dist_zero_right, norm_smul, hv, mul_one, Real.norm_eq_abs]
    exact ht
  have ht : |r / 2| < r := by rw [abs_of_pos (half_pos hr)]; exact half_lt_self hr
  have hn : ¬ InjOn F U := by
    intro h
    have hh := h (hm (r / 2) ht) (hm (-(r / 2)) (by rw [abs_neg]; exact ht)) (he (r / 2))
    have hcoord := congrArg (fun z : Rn 2 => z i) hh
    have hbad : r / 2 = -(r / 2) := by
      simpa [p667_l09, Axis, p713_l04, EuclideanSpace.single_apply] using hcoord
    exact (ne_of_gt (lt_trans (neg_lt_zero.mpr (half_pos hr)) (half_pos hr))) hbad
  exact ⟨hn, fun ⟨_, h⟩ => hn h.injOn⟩

end PlanarInverse

open PlanarInverse

theorem example_12_51 (z : Rn 2) :
    Jac (radial id) z = !![cos (z 1), -z 0 * sin (z 1); sin (z 1), z 0 * cos (z 1)] ∧
    (Jac (radial id) z).det = z 0 ∧
    (z 0 ≠ 0 → ∃ I J S, Chart (radial id) univ z I J S) := by
  have hd : (Jac (radial id) z).det = z 0 := by
    simpa only [id_eq, one_mul] using radialDet z (hasDerivAt_id (z 0))
  refine ⟨?_, hd, fun hz =>
    theorem_12_50_existence isOpen_univ (mem_univ z) (radialRegular contDiff_id)
      (by rwa [hd])⟩
  simpa only [id_eq, one_mul, neg_mul, mul_neg] using radialJac z (hasDerivAt_id (z 0))

abbrev PolarJacobianAndLocalInverseAtEveryNonzeroRadius := example_12_51

theorem example_12_51_global (D : Set (Rn 2)) (ha : !₂[4, 0] ∈ D)
    (hb : !₂[4, 2 * π] ∈ D) :
    radial id !₂[4, 0] = !₂[4, 0] ∧
    radial id !₂[4, 2 * π] = !₂[4, 0] ∧
    (Jac (radial id) !₂[4, 0]).det = 4 ∧
    (Jac (radial id) !₂[4, 2 * π]).det = 4 ∧
    ¬ InjOn (radial id) D ∧ ¬ ∃ S, LeftInvOn S (radial id) D := by
  obtain ⟨h₀, h₁, hne⟩ := afterOneTurn id 4
  have hn : ¬ InjOn (radial id) D := fun h => hne (h ha hb (h₀.trans h₁.symm))
  exact ⟨h₀, h₁, (example_12_51 !₂[4, 0]).2.1, (example_12_51 !₂[4, 2 * π]).2.1,
    hn, fun ⟨_, h⟩ => hn h.injOn⟩

abbrev AFullTurnDefeatsEverySingleValuedPolarInverse := example_12_51_global

theorem exercise_12_6_11 :
    ∀ U ∈ 𝓝 (0 : Rn 2), ¬ InjOn complexSquare U ∧ ¬ ∃ S, LeftInvOn S complexSquare U := by
  apply oppositeAxisCollision complexSquare 0
  intro t
  ext i
  fin_cases i <;> simp [complexSquare, p667_l09, Axis, p713_l04, EuclideanSpace.single_apply,
    neg_sq]

abbrev ComplexSquaringHasNoLocalInverseAtTheOrigin := exercise_12_6_11

theorem exercise_12_6_12 :
    ∀ U ∈ 𝓝 (0 : Rn 2), ¬ InjOn (radial id) U ∧ ¬ ∃ S, LeftInvOn S (radial id) U := by
  apply oppositeAxisCollision (radial id) 1
  intro t
  ext i
  fin_cases i <;> simp [radial, p667_l09, Axis, p713_l04, EuclideanSpace.single_apply]

abbrev ZeroRadiusCollapsesEveryNearbyAngle := exercise_12_6_12

theorem exercise_12_6_13 :
    Regular (radial exp) univ ∧
    (∀ z : Rn 2, (Jac (radial exp) z).det = exp (z 0) ^ 2 ∧
      (Jac (radial exp) z).det ≠ 0) ∧ ¬ Function.Injective (radial exp) := by
  refine ⟨radialRegular contDiff_id.exp, fun z => ?_, ?_⟩
  · rw [radialDet z (Real.hasDerivAt_exp (z 0)), sq]
    exact ⟨rfl, mul_ne_zero (Real.exp_ne_zero _) (Real.exp_ne_zero _)⟩
  · obtain ⟨h₀, h₁, hne⟩ := afterOneTurn exp 0
    exact fun h => hne (h (h₀.trans h₁.symm))

abbrev ExponentialPolarMapIsRegularEverywhereButNotInjective := exercise_12_6_13

end Bruckner.ElementaryRealAnalysis.Chapter12
