import Lebl.GuideToCultivatingComplexAnalysis.Chapter07.Families
import Lebl.GuideToCultivatingComplexAnalysis.Chapter07.Charts
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.MetricSpace.HausdorffDistance

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter07
open Set Metric Filter Complex MeasureTheory
open scoped Real
open scoped Topology
variable {u : ℂ → ℝ} {M : ℝ} {S : Set ℂ}

private def cut (S : Set ℂ) (n : ℕ) (w : ℂ) :=
  max 0 (min 1 ((n:ℝ)*infDist w S - 1))

private def lower (S : Set ℂ) (M : ℝ) (u : ℂ → ℝ) (n : ℕ) (w : ℂ) :=
  cut S n w * (u w + M) - M

private lemma lowerContinuous (s : S.Finite) (k : ContinuousOn u (sphere 0 1 \ S)) (n : ℕ) :
    ContinuousOn (lower S M u n) (sphere 0 1) := by
  have c : Continuous (fun w => (n:ℝ)*infDist w S - 1) :=
    (continuous_const.mul (continuous_infDist_pt S)).sub continuous_const
  intro w hw
  by_cases e : w ∈ S
  · have t : (n:ℝ)*infDist w S - 1 < 0 := by simp [infDist_zero_of_mem e]
    apply ContinuousAt.continuousWithinAt
    apply (show ContinuousAt (fun _ : ℂ => -M) w from continuousAt_const).congr_of_eventuallyEq
    filter_upwards [c.continuousAt.eventually (gt_mem_nhds t)] with z hz
    simp [lower,cut,max_eq_left ((min_le_right _ _).trans hz.le)]
  have j : ContinuousWithinAt u (sphere 0 1) w := by
    have q := k w ⟨hw,e⟩
    rw [show sphere (0:ℂ) 1 \ S = sphere 0 1 ∩ Sᶜ from rfl,
      continuousWithinAt_inter (s.isClosed.isOpen_compl.mem_nhds e)] at q
    exact q
  have l : Continuous (cut S n) := continuous_const.max (continuous_const.min c)
  exact (l.continuousWithinAt.mul (j.add_const M)).sub_const M

private lemma lowerBounds (n : ℕ) {z : ℂ} (b : |u z| ≤ M) :
    |lower S M u n z| ≤ M ∧ lower S M u n z ≤ u z := by
  have l : 0 ≤ cut S n z := le_max_left _ _
  have h : cut S n z ≤ 1 := max_le zero_le_one (min_le_left _ _)
  have m := abs_le.mp b
  have t : 0 ≤ u z + M := by linarith
  unfold lower
  have e := mul_nonneg l t
  have v := mul_le_of_le_one_left t h
  exact ⟨abs_le.mpr ⟨by linarith,by linarith⟩,by linarith⟩

private lemma lowerLimit (s : S.Finite) (j : S.Nonempty)
    (k : ContinuousOn u (sphere 0 1 \ S)) (b : ∀ z ∈ sphere (0:ℂ) 1, |u z| ≤ M)
    (z : ℂ) (hz : z ∈ ball 0 1) :
    Tendsto (fun n => extension 0 1 (lower S M u n) z) atTop (𝓝 (extension 0 1 u z)) := by
  let w := circleMap 0 1
  let P := fun x => poissonKernel 0 z (w x)
  have c : Continuous P := (kernelCont hz).comp_continuous
    (continuous_circleMap 0 1) (circleMap_mem_sphere 0 zero_le_one)
  have E : ∀ᵐ x ∂(volume : Measure ℝ), w x ∉ S :=
    ae_iff.mpr (by simpa [w] using!
      (s.countable.preimage_circleMap 0 one_ne_zero).measure_zero (volume : Measure ℝ))
  simp only [extension,if_pos hz,Real.circleAverage_def,smul_eq_mul,Pi.smul_apply]
  apply Tendsto.const_mul
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun x => ‖P x‖*M) (Eventually.of_forall fun n => ?_) (Eventually.of_forall fun n => ?_)
    ((c.norm.mul continuous_const).intervalIntegrable _ _) ?_
  · exact (c.mul ((lowerContinuous s k n).comp_continuous (continuous_circleMap 0 1)
      (circleMap_mem_sphere 0 zero_le_one))).aestronglyMeasurable
  · refine Eventually.of_forall fun x _ => ?_
    rw [Pi.mul_apply,norm_mul,Real.norm_eq_abs (lower _ _ _ _ _)]
    exact mul_le_mul_of_nonneg_left (lowerBounds n (b _ (circleMap_mem_sphere 0 zero_le_one x))).1
      (norm_nonneg _)
  filter_upwards [E] with x hx
  intro _
  have l := (s.isClosed.notMem_iff_infDist_pos j).mp hx
  apply tendsto_const_nhds.congr'
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop (2/infDist (w x) S))] with n hn
  have H : 1 ≤ (n:ℝ)*infDist (w x) S - 1 := by linarith [(div_le_iff₀ l).mp hn]
  unfold w at H
  simp [lower,cut,min_eq_left H]

private lemma boundedPoisson (s : S.Finite) (k : ContinuousOn u (sphere 0 1 \ S))
    (b : ∀ z ∈ sphere (0:ℂ) 1, |u z| ≤ M) :
    Harmonic (extension 0 1 u) (ball 0 1) ∧ ∀ z ∈ ball (0:ℂ) 1, ∀ v : ℂ → ℝ,
      ContinuousOn v (sphere 0 1) → (∀ y ∈ sphere (0:ℂ) 1, u y ≤ v y) →
      extension 0 1 u z ≤ extension 0 1 v z := by
  rcases S.eq_empty_or_nonempty with rfl|j
  · rw [sdiff_empty] at k
    exact ⟨(theorem_7_2_3 k).1,fun _ hz _ => poissonMono one_pos hz k⟩
  let F := fun n => extension 0 1 (lower S M u n)
  have c (n) : ContinuousOn (lower S M u n) (sphere 0 1) := lowerContinuous s k n
  have l := lowerLimit s j k b
  refine ⟨?_,fun z hz v d e => le_of_tendsto (l z hz)
    (Eventually.of_forall fun n => poissonMono one_pos hz (c n) d
      (fun w hw => (lowerBounds n (b w hw)).2.trans (e w hw)))⟩
  have a (z) (hz : z ∈ ball (0:ℂ) 1) : Monotone (fun n => F n z) := by
    intro i n h
    apply poissonMono one_pos hz (c i) (c n)
    intro w hw
    have q := (abs_le.mp (b w hw)).1
    unfold lower cut
    exact sub_le_sub (mul_le_mul_of_nonneg_right
      (max_le_max le_rfl (min_le_min le_rfl
        (sub_le_sub (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) infDist_nonneg) le_rfl)))
      (show 0 ≤ u w+M by linarith)) le_rfl
  rcases theorem_7_2_9 isOpen_ball (convex_ball (0:ℂ) 1 |>.isConnected
    ⟨0,mem_ball_self one_pos⟩) (F := F) (fun n => (theorem_7_2_3 (c n)).1) a with d|⟨g,h,t⟩
  · have e : (0:ℂ) ∈ ball 0 1 := mem_ball_self one_pos
    have p := d {0} (singleton_subset_iff.mpr e) isCompact_singleton (extension 0 1 u 0+1)
    obtain ⟨n,q,r⟩ := (p.and ((l 0 e).eventually (gt_mem_nhds (lt_add_one _)))).exists
    exact False.elim (r.not_ge (q 0 rfl))
  apply harmCongr isOpen_ball h
  exact fun z hz => tendsto_nhds_unique
    ((t {z} (singleton_subset_iff.mpr hz) isCompact_singleton).tendsto_at rfl) (l z hz)

theorem exercise_7_2_4 (s : S.Finite) (k : ContinuousOn u (sphere 0 1 \ S))
    (b : ∀ z ∈ sphere (0:ℂ) 1, |u z| ≤ M) :
    Harmonic (extension 0 1 u) (ball 0 1) ∧
    (∀ z ∈ closedBall (0:ℂ) 1, |extension 0 1 u z| ≤ M) ∧
    ∀ z ∈ sphere (0:ℂ) 1, ContinuousWithinAt u (sphere 0 1) z →
      Tendsto (extension 0 1 u) (𝓝[closedBall 0 1] z) (𝓝 (u z)) := by
  have m := boundedPoisson s k b
  have B : ∀ z ∈ sphere (0:ℂ) 1, |(-u) z| ≤ M := by simpa using b
  have n := boundedPoisson s k.neg B
  have N (w) : extension 0 1 (-u) w = -extension 0 1 u w := by
    have f : poissonKernel 0 w • (-u) = (-1:ℝ) • (poissonKernel 0 w • u) := by ext; simp
    unfold extension; split
    · rw [f,Real.circleAverage_smul,neg_one_smul]
    · rfl
  have top {f : ℂ → ℝ} (d : ∀ z ∈ sphere (0:ℂ) 1, |f z| ≤ M) :
      BddAbove (f '' sphere 0 1) := by
    refine ⟨M,?_⟩
    rintro _ ⟨z,hz,rfl⟩
    exact (abs_le.mp (d z hz)).2
  refine ⟨m.1,fun z hz => ?_,fun z hz q => Metric.tendsto_nhds.mpr ?_⟩
  · rcases (mem_closedBall.mp hz).eq_or_lt with e|e
    · rw [extension,if_neg (mt mem_ball.mp e.not_lt)]
      exact b _ (mem_sphere.mpr e)
    have a := m.2 z (mem_ball.mpr e) (fun _ => M) continuousOn_const
      (fun x hx => (abs_le.mp (b x hx)).2)
    have t := n.2 z (mem_ball.mpr e) (fun _ => M) continuousOn_const
      (fun x hx => (abs_le.mp (B x hx)).2)
    have p := p175_l04 (hc M) continuousOn_const hz
    rw [N,p] at t
    exact abs_le.mpr ⟨neg_le.mp t,a.trans_eq p⟩
  intro ε he
  filter_upwards [boundaryUpper one_pos q (top b) m.2 hz he,
    boundaryUpper one_pos q.neg (top B) n.2 hz he] with w a t
  rw [N,Pi.neg_apply] at t
  rw [Real.dist_eq,abs_lt]; constructor <;> linarith
abbrev PoissonAtContinuityPoints := @exercise_7_2_4

theorem p187_l23 (s : S.Finite)
    (k : ContinuousOn u (sphere 0 1 \ S)) (b : ∀ z ∈ sphere (0:ℂ) 1 \ S, |u z| ≤ M) :
    ∃ g : ℂ → ℝ, ContinuousOn g (closedBall 0 1 \ S) ∧ Harmonic g (ball 0 1) ∧
      EqOn g u (sphere 0 1 \ S) ∧ ∀ z ∈ closedBall (0:ℂ) 1 \ S, |g z| ≤ |M| := by
  classical
  let v := fun z => if z ∈ S then 0 else u z
  have e : EqOn v u (sphere 0 1 \ S) := fun _ hz => if_neg hz.2
  have K : ContinuousOn v (sphere 0 1 \ S) := k.congr e
  have B : ∀ z ∈ sphere (0:ℂ) 1, |v z| ≤ |M| := by
    intro z hz
    by_cases j : z ∈ S
    · simp [v,j]
    rw [e ⟨hz,j⟩]
    exact (b z ⟨hz,j⟩).trans (le_abs_self _)
  obtain ⟨h,m,t⟩ := exercise_7_2_4 s K B
  have E : EqOn (extension 0 1 v) v (sphere 0 1) := by
    intro z hz
    exact if_neg (fun i => (mem_ball.mp i).ne (mem_sphere.mp hz))
  refine ⟨_,fun z hz => ?_,h,fun z hz => (E hz.1).trans (e hz),fun z hz => m z hz.1⟩
  rcases (mem_closedBall.mp hz.1).eq_or_lt with a|a
  · have j := mem_sphere.mpr a
    have l := K z ⟨j,hz.2⟩
    rw [show sphere (0:ℂ) 1 \ S = sphere 0 1 ∩ Sᶜ from rfl,
      continuousWithinAt_inter (s.isClosed.isOpen_compl.mem_nhds hz.2)] at l
    apply ContinuousWithinAt.mono _ sdiff_subset
    rw [ContinuousWithinAt,E j]
    exact t z j l
  exact (h z (mem_ball.mpr a)).1.continuousAt.continuousWithinAt
abbrev FiniteTraceDiscExistence := @p187_l23

end Lebl.GuideToCultivatingComplexAnalysis.Chapter07
