import Tao.Analysis2.Chapter05.SquareWaveApproximation

/-! Exercise 5.2.5 and Remark 5.2.10 (PDF 112–113).
The squared distance of the ramps from the periodic step tends to
zero. A continuous limit would have zero squared error as well,
which fails on at least one side of the jump. -/

namespace Tao.Analysis2.Chapter05

noncomputable section

open Chapter01 Filter Topology Set Tao.Analysis1.Chapter06 Tao.Analysis1.Chapter11

def smallWidth (n : ℕ) := unitFrac (n+3)

theorem widthBounds (n : ℕ) : 0 < smallWidth n ∧ smallWidth n ≤ 1/4 := by
  unfold smallWidth unitFrac
  constructor
  · positivity
  · apply one_div_le_one_div_of_le (by norm_num)
    push_cast
    linarith [(Nat.cast_nonneg (α := ℝ) n)]

theorem widthLimit : Tendsto smallWidth atTop (𝓝 0) :=
  proposition_6_1_11.comp (tendsto_atTop_mono (f := fun n : ℕ => n)
    (fun n => show n ≤ n+3 by omega) tendsto_id)

def continuousRamps (n : ℕ) : PeriodicMap :=
  asPeriodic (rampPeriodic (widthBounds n).1)

theorem rampConvergence :
    Tendsto (fun n => waveError (values (continuousRamps n))) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (show Tendsto (fun n => 2 * smallWidth n) atTop (𝓝 0) by
      simpa using widthLimit.const_mul 2)
  · exact fun n => (waveErrorPositive (continuousRamps n).property.2).le
  · exact fun n => rampErrorBound (widthBounds n).1 (widthBounds n).2

theorem exercise_5_2_5 :
    Periodic 1 squareWave ∧ ¬Continuous squareWave ∧
    ∃ (F : ℕ → PeriodicMap) (e : ℕ → ℝ),
      (∀ n, RI (Icc 0 1) (squaredError (values (F n)) squareWave) (e n)) ∧
      Tendsto e atTop (𝓝 0) := by
  refine ⟨example_5_1_4_square.1,fun h => p109_l18_square.1 h.continuousAt,
    continuousRamps,_,fun n => waveErrorIntegral (continuousRamps n).property.2,rampConvergence⟩

abbrev MeanSquareLimitDiscontinuous := exercise_5_2_5

theorem rampsCauchy : CauchyIn MeanSquareDistance continuousRamps := by
  intro ε hε
  obtain ⟨N,hN⟩ := eventually_atTop.mp (rampConvergence.eventually
    (gt_mem_nhds (show 0 < ε^2 / 4 by positivity)))
  refine ⟨N,fun j hj k hk => ?_⟩
  have h := (compareWaveErrors (continuousRamps j) (continuousRamps k)).1
  nlinarith [hN j hj,hN k hk]

theorem remark_5_2_10 : ¬CompleteIn MeanSquareDistance ∧ CompleteIn PeriodicDistance := by
  refine ⟨fun h => ?_,exercise_5_1_3.2⟩
  obtain ⟨g,hg⟩ := h _ rampsCauchy
  have ht := ((p020_l06 exercise_5_2_4 ..).mp hg).pow 2
  have hu := (ht.const_mul 2).add (rampConvergence.const_mul 2)
  have he : waveError (values g) ≤ 2 * (0:ℝ)^2 + 2*0 :=
    ge_of_tendsto hu (.of_forall fun n => (compareWaveErrors (continuousRamps n) g).2)
  have hp : 0 < waveError (values g) := waveErrorPositive g.property.2
  linarith

abbrev UniformCompleteMeanSquareIncomplete := remark_5_2_10

end

end Tao.Analysis2.Chapter05
