import Bruckner.ElementaryRealAnalysis.Chapter11.Norms
import Bruckner.ElementaryRealAnalysis.Chapter12.ParameterElliptic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.FinCases

/-! §12.3, Exercise 5. Length is the supremum of lengths of inscribed
polygons, not defined to be the desired integral. A continuous velocity
controls the error between a short chord and the corresponding tangent
displacement; the estimates add over an arbitrary fine partition. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter12

open Chapter04 Chapter08 Chapter11 MeasureTheory Real Set

def p730_l12 (γ : ℝ → Rn 2) (s t : ℝ) : Set ℝ :=
  {L | ∃ (n : ℕ) (x : ℕ → ℝ), IntervalPartition s t n x ∧
    L = ∑ i ∈ Finset.range n, ‖γ (x (i + 1)) - γ (x i)‖}

abbrev InscribedPolygonLengths := p730_l12

private theorem speedLength {γ v : ℝ → Rn 2} {s t : ℝ} (hst : s < t)
    (hv : Continuous v) (hd : ∀ u, HasDerivAt γ (v u) u) :
    IsLUB (InscribedPolygonLengths γ s t) (∫ u in s..t, ‖v u‖) := by
  have step (a b : ℝ) : (∫ u in a..b, v u) = γ b - γ a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u) (hv.intervalIntegrable a b)
  constructor
  · rintro L ⟨n, x, hp, rfl⟩
    have hi (i : ℕ) (_ : i < n) :
        IntervalIntegrable (fun u => ‖v u‖) volume (x i) (x (i + 1)) :=
      hv.norm.intervalIntegrable _ _
    have he := intervalIntegral.sum_integral_adjacent_intervals hi
    rw [hp.2.1, hp.2.2.1] at he
    rw [← he]
    apply Finset.sum_le_sum
    intro i hi'
    rw [← step]
    exact intervalIntegral.norm_integral_le_integral_norm
      (hp.2.2.2 i (Finset.mem_range.mp hi')).le
  · intro M hM
    by_contra! hlt
    let ε := ((∫ u in s..t, ‖v u‖) - M) / 2
    have hε : 0 < ε := half_pos (sub_pos.mpr hlt)
    let η := ε / (t - s)
    have hη : 0 < η := div_pos hε (sub_pos.mpr hst)
    have hR := continuous_hasRiemannIntegral hst hv.norm.continuousOn
    obtain ⟨δ, hδ, hsum⟩ := hR.2 ε hε
    obtain ⟨ρ, hρ, hu⟩ := Metric.uniformContinuousOn_iff.mp
      ((isCompact_Icc (a := s) (b := t)).uniformContinuousOn_of_continuous hv.continuousOn) η hη
    obtain ⟨n, x, hp, hm⟩ := Chapter05.p344_l24 hst (lt_min hδ hρ)
    have htag := hsum n x x hp (fun i hi => (lt_min_iff.mp (hm i hi)).1) (leftTags hp)
    have cell (i : ℕ) (hi : i < n) :
        (x (i + 1) - x i) * ‖v (x i)‖ - ‖γ (x (i + 1)) - γ (x i)‖ ≤
          η * (x (i + 1) - x i) := by
      have hle := (hp.2.2.2 i hi).le
      have he := intervalIntegral.norm_integral_le_of_norm_le_const
        (a := x i) (b := x (i + 1)) (C := η) (f := fun u => v (x i) - v u) (by
          rw [uIoc_of_le hle]
          intro u hu'
          have hsub := cellSubset hp hi
          rw [← dist_eq_norm]
          apply (hu _ (hsub (left_mem_Icc.mpr hle)) _ (hsub (Ioc_subset_Icc_self hu')) ?_).le
          rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr hu'.1)]
          exact (sub_le_sub hu'.2 le_rfl).trans_lt (lt_min_iff.mp (hm i hi)).2)
      rw [intervalIntegral.integral_sub intervalIntegrable_const (hv.intervalIntegrable _ _),
        intervalIntegral.integral_const, step, abs_of_nonneg (sub_nonneg.mpr hle)] at he
      have hnorm := (norm_sub_norm_le _ _).trans he
      rwa [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hle)] at hnorm
    have herr : TaggedSum (fun u => ‖v u‖) n x x -
        (∑ i ∈ Finset.range n, ‖γ (x (i + 1)) - γ (x i)‖) ≤ ε := by
      have he := Finset.sum_le_sum (s := Finset.range n)
        (fun i hi => cell i (Finset.mem_range.mp hi))
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sumWidths hp,
        show η * (t - s) = ε from div_mul_cancel₀ ε (sub_pos.mpr hst).ne'] at he
      exact he
    have hm' : (∑ i ∈ Finset.range n, ‖γ (x (i + 1)) - γ (x i)‖) ≤ M :=
      hM ⟨n, x, hp, rfl⟩
    have hlow := (abs_lt.mp htag).1
    dsimp only [ε] at hlow herr
    linarith

abbrev p730_l13 (a b t : ℝ) : Rn 2 := !₂[a * cos t, b * sin t]

abbrev ParametrizedEllipse := p730_l13

private abbrev velocity (a b t : ℝ) : Rn 2 := !₂[a * (-sin t), b * cos t]

private theorem ellipseVelocity (a b t : ℝ) :
    HasDerivAt (ParametrizedEllipse a b) (velocity a b t) t := by
  have h : HasDerivAt (fun u => ![a * cos u, b * sin u]) ![a * (-sin t), b * cos t] t := by
    refine hasDerivAt_pi.mpr fun i => ?_
    fin_cases i
    · exact (Real.hasDerivAt_cos t).const_mul a
    · exact (Real.hasDerivAt_sin t).const_mul b
  let L := (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap
  exact L.hasFDerivAt.comp_hasDerivAt t h

private theorem velocityContinuous (a b : ℝ) : Continuous (velocity a b) := by
  have hp : Continuous (fun u : ℝ => ![a * (-sin u), b * cos u]) := by
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact continuous_const.mul continuous_sin.neg
    · exact continuous_const.mul continuous_cos
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp hp

theorem p730_l20 {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ k ∈ Ioo (0 : ℝ) 1, k ^ 2 = (b ^ 2 - a ^ 2) / b ^ 2 := by
  have hb := ha.trans hab
  have hp : 0 < (b ^ 2 - a ^ 2) / b ^ 2 := div_pos (by nlinarith) (sq_pos_of_pos hb)
  have hlt : (b ^ 2 - a ^ 2) / b ^ 2 < 1 :=
    (div_lt_one (sq_pos_of_pos hb)).mpr (sub_lt_self _ (sq_pos_of_pos ha))
  exact ⟨_, ⟨Real.sqrt_pos.mpr hp, (Real.sqrt_lt' zero_lt_one).mpr (by simpa using hlt)⟩,
    Real.sq_sqrt hp.le⟩

abbrev EllipseModulusIsStrictlyBetweenZeroAndOne := @p730_l20

theorem p730_l10 {a b k T : ℝ} (ha : 0 < a) (hab : a < b)
    (hk : k ^ 2 = (b ^ 2 - a ^ 2) / b ^ 2) (hT : 0 < T) :
    HasRiemannIntegral (fun t => √(1 - k ^ 2 * sin t ^ 2)) 0 T (p730_l04 k T) ∧
    IsLUB (InscribedPolygonLengths (ParametrizedEllipse a b) 0 T) (b * p730_l04 k T) := by
  have hb := ha.trans hab
  have hs (t : ℝ) : ‖velocity a b t‖ = b * √(1 - k ^ 2 * sin t ^ 2) := by
    have h : (a * (-sin t)) ^ 2 + (b * cos t) ^ 2 = b ^ 2 * (1 - k ^ 2 * sin t ^ 2) := by
      rw [hk, mul_pow b, Real.cos_sq']
      field_simp
      <;> ring
    rw [velocity, p669_l28, h, Real.sqrt_mul (sq_nonneg b), Real.sqrt_sq hb.le]
  have hc : Continuous (fun t : ℝ => √(1 - k ^ 2 * sin t ^ 2)) := by fun_prop
  refine ⟨continuous_hasRiemannIntegral hT hc.continuousOn, ?_⟩
  have hlen := speedLength hT (velocityContinuous a b) (ellipseVelocity a b)
  simp_rw [hs, intervalIntegral.integral_const_mul] at hlen
  exact hlen

abbrev SecondKindIntegralGivesEllipseArcLengths := @p730_l10

theorem exercise_12_3_5 {a b k : ℝ} (ha : 0 < a) (hab : a < b)
    (hk : k ^ 2 = (b ^ 2 - a ^ 2) / b ^ 2) :
    HasRiemannIntegral (fun t => √(1 - k ^ 2 * sin t ^ 2)) 0 (2 * π)
      (∫ t in (0 : ℝ)..2 * π, √(1 - k ^ 2 * sin t ^ 2)) ∧
    IsLUB (InscribedPolygonLengths (ParametrizedEllipse a b) 0 (2 * π))
      (b * ∫ t in (0 : ℝ)..2 * π, √(1 - k ^ 2 * sin t ^ 2)) :=
  p730_l10 ha hab hk Real.two_pi_pos

abbrev PerimeterOfAnEllipseByElementaryCalculus := @exercise_12_3_5

end Bruckner.ElementaryRealAnalysis.Chapter12
