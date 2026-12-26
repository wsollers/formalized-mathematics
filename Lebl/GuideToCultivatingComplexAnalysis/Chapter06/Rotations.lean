import Lebl.GuideToCultivatingComplexAnalysis.Chapter06.Selection
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import Mathlib.Topology.Algebra.Group.SubmonoidClosure
import Mathlib.Analysis.Real.Pi.Irrational
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter06
open Set Metric Filter Topology
open scoped Real

/-- The point at angle θ on the unit circle. -/
def unitPhase (θ : ℝ) : ℂ := Complex.exp (θ * Complex.I)

lemma unitPhase_norm (θ : ℝ) : ‖unitPhase θ‖ = 1 := by
  simp [unitPhase]

/-- The wave in Exercise 6.1.13 with a real phase parameter. -/
def rotatingWave (θ : ℝ) (t : Icc (0 : ℝ) 1) : ℂ :=
  unitPhase (2 * π * t.val + θ)

lemma rotatingWave_factor (θ : ℝ) (t : Icc (0 : ℝ) 1) :
    rotatingWave θ t = unitPhase (2 * π * t.val) * unitPhase θ := by
  rw [rotatingWave, unitPhase, Complex.ofReal_add, add_mul, Complex.exp_add]
  rfl

/-- Supplied solution of Exercise 6.1.13(a), p. 153. Multiplication by
a phase preserves both the norm and the distance between any two values.
Thus the modulus of continuity of the original wave works for every n. -/
theorem exercise_6_1_13_a :
    UniformEquicontinuous (fun n : ℕ => rotatingWave (n+1 : ℕ)) ∧
    JointBound (fun n : ℕ => rotatingWave (n+1 : ℕ)) := by
  constructor
  · let base (t : Icc (0 : ℝ) 1) := unitPhase (2 * π * t.val)
    have continuous : Continuous base := by
      unfold base unitPhase
      fun_prop
    have uniform := CompactSpace.uniformContinuous_of_continuous continuous
    apply Metric.uniformEquicontinuous_iff.mpr
    intro ε positive
    obtain ⟨δ, radius, close⟩ := Metric.uniformContinuous_iff.mp uniform ε positive
    refine ⟨δ, radius, fun x y near n => ?_⟩
    rw [dist_eq_norm, rotatingWave_factor, rotatingWave_factor, ← sub_mul, norm_mul,
      unitPhase_norm, mul_one]
    exact (dist_eq_norm (base x) (base y)) ▸ close near
  · refine ⟨1, fun n x => ?_⟩
    exact (unitPhase_norm _).le
abbrev RotatingWaveBounds := exercise_6_1_13_a

/-- Apply the circle form of Kronecker's density theorem to one radian.
In the compact angle group each point in the closure of the integer
orbit is a cluster point of the forward sequence. Drop the first term
of the resulting subsequence to ensure all indices are positive. -/
private lemma selectIntegerAngles (δ : ℝ) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ (∀ n, 0 < s n) ∧
      Tendsto (fun i => unitPhase (s i)) atTop (𝓝 (unitPhase δ)) := by
  have ratio : Irrational (1 / (2 * π)) := by
    simpa [one_div] using (irrational_pi.natCast_mul (m := 2) (by decide)).inv
  letI : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩
  letI : CompactSpace Real.Angle := inferInstanceAs (CompactSpace (AddCircle (2 * π)))
  let step : Real.Angle := (1 : ℝ)
  have dense : DenseRange (fun m : ℤ => m • step) :=
    (AddCircle.denseRange_zsmul_coe_iff (p := 2 * π) (a := 1)).mpr ratio
  have cluster : MapClusterPt (δ : Real.Angle) atTop (fun n : ℕ => n • step) :=
    ((mapClusterPt_atTop_nsmul_tfae (δ : Real.Angle) step).out 0 3).mpr (dense _)
  obtain ⟨indices, increasing, converges⟩ := cluster.tendsto_subseq
  have continuous : Continuous (fun θ : Real.Angle => (θ.toCircle : ℂ)) := by
    simp only [Real.Angle.coe_toCircle]
    exact (Complex.continuous_ofReal.comp Real.Angle.continuous_cos).add
      ((Complex.continuous_ofReal.comp Real.Angle.continuous_sin).mul continuous_const)
  have tends : Tendsto (fun n => unitPhase (indices n)) atTop (𝓝 (unitPhase δ)) := by
    have mapped := (continuous.tendsto (δ : Real.Angle)).comp converges
    simpa only [Function.comp_def, step, ← Real.Angle.coe_nsmul, nsmul_eq_mul,
      mul_one, Real.Angle.toCircle_coe, Circle.coe_exp, unitPhase] using mapped
  exact ⟨fun n => indices (n+1), fun _ _ h => increasing (Nat.succ_lt_succ h),
    fun n => (Nat.succ_pos n).trans_le (increasing.id_le _),
    tends.comp (tendsto_add_atTop_nat 1)⟩

/-- The density assertion in Lebl's hint on p. 153, together with
the subsequences needed to approximate a prescribed phase. -/
theorem exercise_6_1_13_hint :
    closure ((fun n : ℕ => unitPhase (n : ℝ)) '' {n : ℕ | 0 < n}) = sphere (0 : ℂ) 1 ∧
    ∀ δ : ℝ, ∃ s : ℕ → ℕ, StrictMono s ∧ (∀ n, 0 < s n) ∧
      Tendsto (fun i => unitPhase (s i)) atTop (𝓝 (unitPhase δ)) := by
  refine ⟨Subset.antisymm (closure_minimal ?_ isClosed_sphere) ?_, selectIntegerAngles⟩
  · rintro _ ⟨n, _, rfl⟩
    simpa [mem_sphere] using unitPhase_norm (n : ℝ)
  intro z hz
  have norm : ‖z‖ = 1 := by simpa [mem_sphere] using hz
  have argument : unitPhase z.arg = z := by
    simpa [norm, unitPhase] using Complex.norm_mul_exp_arg_mul_I z
  obtain ⟨s, _, positive, tends⟩ := selectIntegerAngles z.arg
  rw [argument] at tends
  exact mem_closure_of_tendsto tends (Eventually.of_forall fun i => ⟨s i, positive i, rfl⟩)
abbrev IntegerAngleSelection := exercise_6_1_13_hint

/-- Supplied solution of Exercise 6.1.13(b), p. 153. Choose the
integer phases by the printed hint. The error at every t equals the
distance between the two phases, so one cutoff works on all of [0, 1]. -/
theorem exercise_6_1_13_b (δ : ℝ) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ (∀ i, 0 < s i) ∧
      TendstoUniformly (fun i => rotatingWave (s i)) (rotatingWave δ) atTop := by
  obtain ⟨s, increasing, positive, tends⟩ := exercise_6_1_13_hint.2 δ
  refine ⟨s, increasing, positive, Metric.tendstoUniformly_iff.mpr fun ε hε => ?_⟩
  filter_upwards [Metric.tendsto_nhds.mp tends ε hε] with i close t
  rw [dist_comm, dist_eq_norm, rotatingWave_factor, rotatingWave_factor,
    ← mul_sub, norm_mul, unitPhase_norm, one_mul, ← dist_eq_norm]
  exact close
abbrev PrescribedRotation := exercise_6_1_13_b

end Lebl.GuideToCultivatingComplexAnalysis.Chapter06
