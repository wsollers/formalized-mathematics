import Zorich.MathematicalAnalysis2.Chapter10.ElapsedDescentTime

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Set MeasureTheory

variable {g u T x₁ : ℝ} {x y vx vy : ℝ → ℝ}

-- PDF 112:47–49. The pipe exerts only a normal reaction.
-- As in (10.83), the energy is constant. Its initial value now
-- includes the kinetic energy of speed u > 0.
def releaseHeight (g u : ℝ) := u ^ 2 / (2 * g)

theorem releaseHeightPositive (gravity : 0 < g) (moving : 0 < u) :
    0 < releaseHeight g u :=
  div_pos (sq_pos_of_pos moving) (mul_pos (by norm_num) gravity)

theorem shiftedDepthIdentity (gravity : 0 < g) (u x : ℝ) :
    u ^ 2 + 2 * g * x = 2 * g * (x + releaseHeight g u) := by
  rw [mul_add, releaseHeight, mul_div_cancel₀ _ (by positivity : 2 * g ≠ 0), add_comm]

theorem movingDescentSpeed (gravity : 0 < g) (moving : 0 < u)
    (motion : FrictionlessMotion g T x y vx vy) (start : x 0 = 0)
    (initial : Real.sqrt (vx 0 ^ 2 + vy 0 ^ 2) = u)
    {t : ℝ} (member : t ∈ Icc 0 T) :
    0 < releaseHeight g u ∧ -releaseHeight g u ≤ x t ∧
    Real.sqrt (vx t ^ 2 + vy t ^ 2) = Real.sqrt (u ^ 2 + 2 * g * x t) := by
  have balance := motion.energy member
  rw [start] at balance
  have initialSquare : vx 0 ^ 2 + vy 0 ^ 2 = u ^ 2 := by
    rw [← initial, Real.sq_sqrt (by positivity)]
  have energy : vx t ^ 2 + vy t ^ 2 = u ^ 2 + 2 * g * x t := by linarith
  refine ⟨releaseHeightPositive gravity moving, ?_, congrArg Real.sqrt energy⟩
  rw [shiftedDepthIdentity gravity] at energy
  have nonnegative : 0 ≤ x t + releaseHeight g u :=
    nonneg_of_mul_nonneg_right (energy ▸ add_nonneg (sq_nonneg _) (sq_nonneg _))
      (by positivity : 0 < 2 * g)
  exact neg_le_iff_add_nonneg.mpr nonnegative

def movingTimeWeight (g u x : ℝ) := (Real.sqrt (u ^ 2 + 2 * g * x))⁻¹

-- A translation through the height u²/(2g) changes the time
-- element to precisely that of (10.85) in the translated frame.
-- This pointwise identity does not require a graph parametrization.
theorem translatedTimeElement (gravity : 0 < g) (u x ds : ℝ) :
    movingTimeWeight g u x * ds =
      (Real.sqrt (2 * g))⁻¹ * (ds / Real.sqrt (x + releaseHeight g u)) := by
  rw [movingTimeWeight, shiftedDepthIdentity gravity, Real.sqrt_mul (by positivity)]
  simp only [div_eq_mul_inv, mul_inv]
  ring

def movingTravelTime (g u : ℝ) (f : differentiableCurves 0 x₁) :=
  ∫ x in (0 : ℝ)..x₁, movingTimeWeight g u x * graphSpeed (curveIntegrand f.val.2 x)

theorem movingWeightContinuous (gravity : 0 < g) (moving : 0 < u) (x₁ : ℝ) :
    ContinuousOn (movingTimeWeight g u) (Icc 0 x₁) := by
  unfold movingTimeWeight
  apply ContinuousOn.inv₀ (continuousOn_const.add (continuousOn_const.mul continuousOn_id)).sqrt
  intro x member
  have depth := member.1
  change Real.sqrt (u ^ 2 + 2 * g * x) ≠ 0
  positivity

-- Verify elapsed time along each forward graph trajectory as
-- in (10.85). The integrand is now continuous even at release.
theorem movingElapsedTime (gravity : 0 < g) (moving : 0 < u)
    (down : 0 < x₁) (duration : 0 < T) {f : differentiableCurves 0 x₁}
    (motion : FrictionlessMotion g T x y vx vy) (start : x 0 = 0) (finish : x T = x₁)
    (initial : Real.sqrt (vx 0 ^ 2 + vy 0 ^ 2) = u) (forward : StrictMonoOn x (Icc 0 T))
    (graph : EqOn y (curveIntegrand f.val.1 ∘ x) (Icc 0 T)) :
    T = movingTravelTime g u f := by
  let F := fun s => movingTimeWeight g u s * graphSpeed (curveIntegrand f.val.2 s)
  let time := fun r => ∫ s in (0 : ℝ)..r, F s
  have integrand : ContinuousOn F (Icc 0 x₁) :=
    (movingWeightContinuous gravity moving _).mul
      (continuousOn_const.add ((curveIntegrandContinuous f.val.2).pow 2)).sqrt
  have continuous : ContinuousOn time (Icc 0 x₁) := by
    have primitive := intervalIntegral.continuousOn_primitive_interval'
      (integrand.intervalIntegrable_of_Icc down.le (μ := volume)) left_mem_uIcc
    rwa [uIcc_of_le down.le] at primitive
  have left := left_mem_Icc.mpr duration.le
  have right := right_mem_Icc.mpr duration.le
  have image : MapsTo x (Icc 0 T) (Icc 0 x₁) := fun t member =>
    ⟨start ▸ forward.monotoneOn left member member.1,
      finish ▸ forward.monotoneOn member right member.2⟩
  have unitRate (t : ℝ) (interior : t ∈ Ioo 0 T) : HasDerivAt (time ∘ x) 1 t := by
    have member := Ioo_subset_Icc_self interior
    have depth : x t ∈ Ioo 0 x₁ :=
      ⟨start ▸ forward left member interior.1, finish ▸ forward member right interior.2⟩
    have speed := (movingDescentSpeed gravity moving motion start initial member).2.2
    rw [speedAlongGraph motion graph forward interior depth] at speed
    have localTime : HasDerivAt time (F (x t)) (x t) := by
      have regular := integrand.mono Ioo_subset_Icc_self
      exact intervalIntegral.integral_hasDerivAt_right
        ((integrand.mono (Icc_subset_Icc_right depth.2.le)).intervalIntegrable_of_Icc depth.1.le)
        (regular.stronglyMeasurableAtFilter isOpen_Ioo _ depth)
        (regular.continuousAt (isOpen_Ioo.mem_nhds depth))
    have rate := localTime.comp t (motion.velocity t interior).1
    have positive := depth.1
    have nonzero : Real.sqrt (u ^ 2 + 2 * g * x t) ≠ 0 := by positivity
    dsimp only [F, movingTimeWeight] at rate
    rw [mul_assoc, speed, inv_mul_cancel₀ nonzero] at rate
    exact rate
  have elapsed := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f' := fun _ => 1)
    duration.le (continuous.comp motion.depthContinuous image) unitRate intervalIntegrable_const
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one, Function.comp_apply,
    start, finish, time, intervalIntegral.integral_same] at elapsed
  exact elapsed

end
end Zorich.MathematicalAnalysis2.Chapter10
