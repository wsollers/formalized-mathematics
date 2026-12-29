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

theorem coefficientDifference (f g : PeriodicMap) (n : ℤ) :
    dist (FourierTransform (values f) n) (FourierTransform (values g) n) ≤
    PeriodicDistance f g := by
  have h := differenceContinuous f g
  rw [dist_eq_norm]
  unfold FourierTransform definition_5_3_7
  rw [← innerDifferenceLeft (f := values f) (g := values g) f.property g.property (p113_l29 n)]
  have hu := extendedCauchySchwarz h (p113_l29 n)
  rw [(extendedCharacterOrthonormal n n).2,mul_one] at hu
  rw [p109_l35]
  exact hu.trans (extendedNormLeSup h).2

private def UniformPeriodicDomain := PeriodicMap

theorem commonBall (hb : ∀ f : PeriodicMap, ∃ M : ℝ, ∀ N, ‖fourierSum N (values f) 0‖ ≤ M) :
    ∃ (f : PeriodicMap) (r M : ℝ), 0 < r ∧ ∀ g : PeriodicMap, PeriodicDistance g f < r →
      ∀ N, ‖fourierSum N (values g) 0‖ ≤ M := by
  letI : MetricSpace UniformPeriodicDomain := asMetricSpace (X := UniformPeriodicDomain) exercise_5_1_3.1
  letI : CompleteSpace UniformPeriodicDomain := (completeBridge (X := UniformPeriodicDomain)).mp exercise_5_1_3.2
  letI : Nonempty UniformPeriodicDomain := ⟨periodicZero⟩
  have hc (n : ℤ) : Continuous (fun f : UniformPeriodicDomain => FourierTransform (values f) n) := by
    apply Metric.continuous_iff.mpr
    intro f ε hε
    exact ⟨ε,hε,fun g hg => (coefficientDifference g f n).trans_lt hg⟩
  have hs (N : ℕ) : Continuous (fun f : UniformPeriodicDomain => fourierSum N (values f) 0) := by
    simp_rw [partialSumAtZero]
    exact continuous_finsetSum _ (fun n _ => hc n)
  let E (m : ℕ) := ⋂ N : ℕ, {g : UniformPeriodicDomain | ‖fourierSum N (values g) 0‖ ≤ (m:ℝ)}
  have he (m : ℕ) : IsClosed (E m) :=
    isClosed_iInter (fun N => isClosed_le (hs N).norm continuous_const)
  have huv : (⋃ m, E m) = univ := by
    apply eq_univ_of_forall
    intro f
    obtain ⟨M,hM⟩ := hb f
    obtain ⟨m,hm⟩ := exists_nat_gt M
    exact mem_iUnion.mpr ⟨m,mem_iInter.mpr fun N => (hM N).trans hm.le⟩
  obtain ⟨m,f,hf⟩ := nonempty_interior_of_iUnion_of_closed he huv
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hf)
  refine ⟨f,r,m,hr,fun g hg N => ?_⟩
  have hv := h (show (g : UniformPeriodicDomain) ∈ Metric.ball f r from hg)
  unfold E at hv
  exact mem_iInter.mp hv N

theorem perturbPartialSum {f g : ℝ → ℂ} (hf : ContinuousPeriodic f)
    (hg : ContinuousPeriodic g) (a : ℂ) (N : ℕ) :
    fourierSum N (f + fun t => a * g t) 0 =
      fourierSum N f 0 + a * fourierSum N g 0 := by
  rw [partialSumAtZero,partialSumAtZero,partialSumAtZero,Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro n _
  exact (innerSumLeft hf (scalePeriodic a hg) (p113_l29 n)).trans
    (congrArg (fun z => PeriodicInner f (character n) + z) (innerScaleLeft hg (p113_l29 n) a))

theorem remark_5_5_2_divergence :
    ∃ f, ContinuousPeriodic f ∧ ¬ ∃ M : ℝ, ∀ N, ‖fourierSum N f 0‖ ≤ M := by
  by_contra he
  have hb (f : PeriodicMap) : ∃ M : ℝ, ∀ N, ‖fourierSum N (values f) 0‖ ≤ M :=
    Classical.byContradiction fun h => he ⟨values f,f.property,h⟩
  obtain ⟨f,r,M,hr,h⟩ := commonBall hb
  have hf : ContinuousPeriodic (values f) := f.property
  have hm := h f ((exercise_5_1_3.1.self f).trans_lt hr)
  let a : ℂ := (r/2:ℝ)
  have ha : ‖a‖ = r/2 := Complex.norm_of_nonneg (half_pos hr).le
  apply oddWaveUnbounded
  refine ⟨(M+M)/(r/2),fun N => ?_⟩
  have hg := oddWavePeriodic N
  let g := asPeriodic (sumPeriodic hf (scalePeriodic a hg))
  have hd : PeriodicDistance g f < r := by
    rw [p109_l35]
    change PeriodicSup (values g - values f) < r
    apply lt_of_le_of_lt _ (half_lt_self hr)
    apply periodicSupLe
    intro x
    change ‖values f x + a * oddWave N x - values f x‖ ≤ r/2
    rw [add_sub_cancel_left,norm_mul,ha]
    exact mul_le_of_le_one_right (half_pos hr).le (oddWaveBound N x)
  have ht := (norm_sub_le _ _).trans (add_le_add (h g hd N) (hm N))
  change ‖fourierSum N (values f + fun t => a * oddWave N t) 0 -
    fourierSum N (values f) 0‖ ≤ M+M at ht
  rw [perturbPartialSum hf hg,add_sub_cancel_left,norm_mul,ha,mul_comm] at ht
  exact (le_div_iff₀ (half_pos hr)).mpr ht

abbrev ContinuousInputUnboundedFourierSums := remark_5_5_2_divergence

theorem remark_5_5_2 :
    ∃ f, ContinuousPeriodic f ∧
      (¬∃ g, PointwiseIn dist (fun N => fourierSum N f) g) ∧
      (¬∃ g, UniformLimitIn dist (fun N => fourierSum N f) g) := by
  obtain ⟨f,hf,he⟩ := remark_5_5_2_divergence
  have hn : ¬∃ g, PointwiseIn dist (fun N => fourierSum N f) g := by
    rintro ⟨g,hg⟩
    obtain ⟨M,hM⟩ := (convergenceBridge.mp (hg 0)).norm.bddAbove_range
    exact he ⟨M,fun N => hM ⟨N,rfl⟩⟩
  exact ⟨f,hf,hn,fun ⟨g,hg⟩ => hn ⟨g,exercise_3_2_2_a (distLaws ℂ) hg⟩⟩

abbrev FourierConvergenceModesFail := remark_5_5_2

end

end Tao.Analysis2.Chapter05
