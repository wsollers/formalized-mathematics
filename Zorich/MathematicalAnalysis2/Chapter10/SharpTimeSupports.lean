import Zorich.MathematicalAnalysis2.Chapter10.BrachistochroneSupport

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Set Real Filter Topology

variable {g X B M : ℝ}

-- PDF 113:25. The bounds are sharp. For a vertical fall
-- use θ ↓ 0 and θ cot θ → 1. For equal heights use θ ↑ π.
theorem supportOnAxes (gravity : 0 < g) (depth : 0 ≤ X) (horizontal : 0 ≤ B)
    (axis : X = 0 ∨ B = 0)
    (support : ∀ θ ∈ Ioo 0 π, 2 * θ * (B + X * phaseCotangent θ) ≤ M) :
    g * brachistochroneDistance g X B ^ 2 ≤ M := by
  by_cases vertical : B = 0
  · subst B
    have time : brachistochroneDistance g X 0 = √(2 * X / g) := by
      rcases depth.eq_or_lt with same | down
      · subst X
        simp [coincidentDescent]
      exact freeFallDistance gravity down
    rw [time, sq_sqrt (by positivity), mul_div_cancel₀ _ gravity.ne']
    have limit : Tendsto (fun θ => 2 * X * (cos θ / (sin θ / θ))) (𝓝[>] 0) (𝓝 (2 * X)) := by
      simpa using (tendsto_const_nhds (x := 2 * X)).mul phaseCotangentLimit
    apply le_of_tendsto limit
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds pi_pos)]
      with θ positive small
    refine le_trans (le_of_eq ?_) (support θ ⟨positive, small⟩)
    rw [phaseCotangent, div_div_eq_mul_div, zero_add]
    ring
  have level := axis.resolve_right vertical
  subst X
  have across := horizontal.lt_of_ne (Ne.symm vertical)
  have time := firstArchDistance gravity (show 0 < B / (2 * π) by positivity)
    ⟨by positivity, le_rfl⟩ (levelCycloidEndpoint B)
  rw [time, mul_pow, sq_sqrt (by positivity)]
  have value : g * ((2 * π) ^ 2 * (B / (2 * π) / g)) = 2 * π * B := by field_simp
  rw [value]
  have limit := ((continuous_const.mul continuous_id).mul continuous_const :
    Continuous (fun θ : ℝ => 2 * θ * B)).tendsto π
  apply le_of_tendsto (limit.mono_left (nhdsWithin_le_nhds : 𝓝[<] π ≤ 𝓝 π))
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds pi_pos)]
    with θ small positive
  simpa using support θ ⟨positive, small⟩

-- Off the axes take θ to be half the terminal parameter of
-- the actual minimizing arch. Its supporting line gives equality.
theorem timeFromSupports (gravity : 0 < g) (depth : 0 ≤ X) (horizontal : 0 ≤ B)
    (support : ∀ θ ∈ Ioo 0 π, 2 * θ * (B + X * phaseCotangent θ) ≤ M) :
    g * brachistochroneDistance g X B ^ 2 ≤ M := by
  by_cases axis : X = 0 ∨ B = 0
  · exact supportOnAxes gravity depth horizontal axis support
  push Not at axis
  obtain ⟨T, early, r, radius, finish⟩ :=
    firstArchCandidate (depth.lt_of_ne axis.1.symm) (horizontal.lt_of_ne axis.2.symm)
  have inside : T / 2 ∈ Ioo 0 π := ⟨by linarith [early.1], by linarith [early.2]⟩
  have contact := differenceOnFirstArch r inside
  rw [show 2 * (T / 2) = T by ring, finish, cycloidDifference] at contact
  change 2 * r * (T / 2) - X * phaseCotangent (T / 2) - B = 0 at contact
  have line : B + X * phaseCotangent (T / 2) = r * T := by linarith
  refine le_trans (le_of_eq ?_) (support (T / 2) inside)
  rw [firstArchDistance gravity radius (Ioo_subset_Ioc_self early) finish,
    mul_pow, sq_sqrt (by positivity), line]
  field_simp

end
end Zorich.MathematicalAnalysis2.Chapter10
