import Tao.Analysis2.Chapter05.HalfWaveGrowth
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas

/-! Remark 5.5.2 (PDF 121). Supplied proof by Baire category.
If the partial sums at zero were bounded separately for every input,
one common bound would hold throughout an open ball. Perturb the
center by the uniformly bounded odd half-waves to contradict their
harmonic growth. -/

namespace Tao.Analysis2.Chapter05

noncomputable section

open Chapter01 Chapter03 Filter Topology Set

def periodicInput (f : PeriodicMap) : ContinuousPeriodicFunction :=
  ⟨values f, f.property⟩

theorem continuousCoefficientDifference (f g : PeriodicMap) (n : ℤ) :
    dist (ContinuousFourierTransform (periodicInput f) n)
      (ContinuousFourierTransform (periodicInput g) n) ≤ PeriodicDistance f g := by
  let difference := periodicDifference (periodicInput f) (periodicInput g)
  rw [dist_eq_norm, ContinuousFourierTransform, ContinuousFourierTransform,
    ← continuousInnerDifferenceLeft]
  have bound : ‖ContinuousPeriodicInner difference (characterFunction n)‖ ≤
      ContinuousPeriodicNorm difference * ContinuousPeriodicNorm (characterFunction n) :=
    lemma_5_2_7_b difference.property (p113_l29 n)
  rw [(lemma_5_3_5 n n).2, mul_one] at bound
  rw [p109_l35]
  exact bound.trans (p111_l70 difference.property).2

private def UniformPeriodicDomain := PeriodicMap

/-- If the sums at zero are bounded for each input separately,
the closed sets defined by common integer bounds cover the space.
Baire gives one of these sets with nonempty interior. -/
theorem commonBall (bounded : ∀ f : PeriodicMap, ∃ M : ℝ, ∀ N,
    ‖continuousFourierSum N (periodicInput f) 0‖ ≤ M) :
    ∃ (f : PeriodicMap) (r M : ℝ), 0 < r ∧ ∀ g : PeriodicMap, PeriodicDistance g f < r →
      ∀ N, ‖continuousFourierSum N (periodicInput g) 0‖ ≤ M := by
  letI : MetricSpace UniformPeriodicDomain :=
    asMetricSpace (X := UniformPeriodicDomain) exercise_5_1_3.1
  letI : CompleteSpace UniformPeriodicDomain :=
    (completeBridge (X := UniformPeriodicDomain)).mp exercise_5_1_3.2
  letI : Nonempty UniformPeriodicDomain := ⟨periodicZero⟩
  have coefficient (n : ℤ) : Continuous (fun f : UniformPeriodicDomain =>
      ContinuousFourierTransform (periodicInput f) n) := by
    apply Metric.continuous_iff.mpr
    intro f ε positive
    exact ⟨ε, positive, fun g close => (continuousCoefficientDifference g f n).trans_lt close⟩
  have partialSum (N : ℕ) : Continuous (fun f : UniformPeriodicDomain =>
      continuousFourierSum N (periodicInput f) 0) := by
    simp_rw [partialSumAtZero]
    exact continuous_finsetSum _ (fun n _ => coefficient n)
  let E (m : ℕ) := ⋂ N : ℕ, {g : UniformPeriodicDomain |
    ‖continuousFourierSum N (periodicInput g) 0‖ ≤ (m : ℝ)}
  have closed (m : ℕ) : IsClosed (E m) :=
    isClosed_iInter (fun N => isClosed_le (partialSum N).norm continuous_const)
  have cover : (⋃ m, E m) = univ := by
    apply eq_univ_of_forall
    intro f
    obtain ⟨M, bound⟩ := bounded f
    obtain ⟨m, large⟩ := exists_nat_gt M
    exact mem_iUnion.mpr ⟨m, mem_iInter.mpr fun N => (bound N).trans large.le⟩
  obtain ⟨m, f, inside⟩ := nonempty_interior_of_iUnion_of_closed closed cover
  obtain ⟨r, positive, subset⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp inside)
  refine ⟨f, r, m, positive, fun g close N => ?_⟩
  have member := subset (show (g : UniformPeriodicDomain) ∈ Metric.ball f r from close)
  unfold E at member
  exact mem_iInter.mp member N

def perturbInput (f g : ContinuousPeriodicFunction) (a : ℂ) : ContinuousPeriodicFunction :=
  ⟨f.val + fun t => a * g.val t, sumPeriodic f.property (scalePeriodic a g.property)⟩

theorem perturbPartialSum (f g : ContinuousPeriodicFunction) (a : ℂ) (N : ℕ) :
    continuousFourierSum N (perturbInput f g a) 0 =
      continuousFourierSum N f 0 + a * continuousFourierSum N g 0 := by
  rw [partialSumAtZero, partialSumAtZero, partialSumAtZero, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro n _
  have add := (lemma_5_2_5_c f.property (scalePeriodic a g.property) (p113_l29 n) a).1
  have scale := (lemma_5_2_5_c g.property (p113_l29 n) g.property a).2
  exact add.trans (congrArg (fun z => ContinuousFourierTransform f n + z) scale)

/-- The unit bound on each odd half-wave allows a perturbation of
size r/2 inside the common ball. Linearity would then bound all
of their partial sums at zero, contradicting harmonic growth. -/
theorem remark_5_5_2_divergence :
    ∃ f : ContinuousPeriodicFunction, ¬ ∃ M : ℝ, ∀ N, ‖continuousFourierSum N f 0‖ ≤ M := by
  by_contra none
  have bounded (f : PeriodicMap) : ∃ M : ℝ, ∀ N,
      ‖continuousFourierSum N (periodicInput f) 0‖ ≤ M :=
    Classical.byContradiction fun unbounded => none ⟨periodicInput f, unbounded⟩
  obtain ⟨f, r, M, positive, bound⟩ := commonBall bounded
  have center := bound f ((exercise_5_1_3.1.self f).trans_lt positive)
  let a : ℂ := (r / 2 : ℝ)
  have size : ‖a‖ = r / 2 := Complex.norm_of_nonneg (half_pos positive).le
  apply oddWaveUnbounded
  refine ⟨(M + M) / (r / 2), fun N => ?_⟩
  let perturbed := perturbInput (periodicInput f) (continuousOddWave N) a
  let g := asPeriodic perturbed.property
  have close : PeriodicDistance g f < r := by
    rw [p109_l35]
    change PeriodicSup (values g - values f) < r
    apply lt_of_le_of_lt _ (half_lt_self positive)
    apply periodicSupLe
    intro x
    change ‖values f x + a * oddWave N x - values f x‖ ≤ r / 2
    rw [add_sub_cancel_left, norm_mul, size]
    exact mul_le_of_le_one_right (half_pos positive).le (oddWaveBound N x)
  have estimate := (norm_sub_le _ _).trans (add_le_add (bound g close N) (center N))
  change ‖continuousFourierSum N (perturbInput (periodicInput f) (continuousOddWave N) a) 0 -
    continuousFourierSum N (periodicInput f) 0‖ ≤ M + M at estimate
  rw [perturbPartialSum, add_sub_cancel_left, norm_mul, size, mul_comm] at estimate
  exact (le_div_iff₀ (half_pos positive)).mpr estimate

abbrev ContinuousInputUnboundedFourierSums := remark_5_5_2_divergence

end

end Tao.Analysis2.Chapter05
