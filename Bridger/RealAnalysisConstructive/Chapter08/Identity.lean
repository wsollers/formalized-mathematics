import Bridger.RealAnalysisConstructive.Chapter08.Mass

namespace Bridger.RealAnalysisConstructive.Chapter08
noncomputable section
open Real Set Filter Topology MeasureTheory intervalIntegral Chapter04 Chapter05

local instance circlePeriod : Fact (0 < 2*π) := ⟨by positivity⟩
def wrap (f : ℝ → ℝ) (x : ℝ) := AddCircle.liftIco (2*π) (-π) f (x : AddCircle (2*π))
lemma wrapPeriodic (f : ℝ → ℝ) : Function.Periodic (wrap f) (2*π) :=
  fun x => by simp [wrap,AddCircle.coe_add_period]
lemma wrapEq {f : ℝ → ℝ} (p : Function.Periodic f (2*π)) : wrap f = f := by
  funext x
  let y := AddCircle.equivIco (2*π) (-π) (x : AddCircle (2*π))
  change f y = f x
  rw [← p.lift_coe (y : ℝ),← p.lift_coe x]
  simp [y]
lemma wrapCont {f : ℝ → ℝ} (h : ContinuousOn f D) (m : f (-π) = f π) :
    Continuous (wrap f) := by
  have t : -π+2*π = π := by ring
  exact (AddCircle.liftIco_continuous (p := 2*π) (a := -π) (f := f)
    (by rw [t]; exact m) (by rw [t]; exact h)).comp (AddCircle.continuous_mk' _)
lemma periodCont {f : ℝ → ℝ} (h : UC f D) (p : Function.Periodic f (2*π)) :
    Continuous f := by
  have t := wrapCont (ucCont h) (by simpa [show -π+2*π = π by ring] using (p (-π)).symm)
  rwa [wrapEq p] at t

def exercise_8_3_3_a (g : ℝ → ℝ) := ∀ t, 0 ≤ g t
def exercise_8_3_3_b (g : ℝ → ℝ) := (∫ t in -π..π, g t) = 1
def exercise_8_3_3_c {ι : Type} (l : Filter ι) (g : ι → ℝ → ℝ) :=
  ∀ d > 0, Tendsto (fun i => ∫ t in d..π, g i t) l (𝓝 0)

def tails (g : ℝ → ℝ) (d : ℝ) := (∫ t in -π..-d, g t)+(∫ t in d..π, g t)
def Approx {ι : Type} (l : Filter ι) (g : ι → ℝ → ℝ) :=
  (∀ᶠ i in l, Regular (g i) ∧ exercise_8_3_3_a (g i) ∧ exercise_8_3_3_b (g i)) ∧
    ∀ d > 0, d ≤ π → Tendsto (fun i => tails (g i) d) l (𝓝 0)

variable {f g : ℝ → ℝ} {x d e M : ℝ}
theorem p305_l39 (u : Continuous f) (h : Regular g) (m : exercise_8_3_3_b g) (x : ℝ) :
    conv f g x-f x = ∫ t in -π..π, (f (x-t)-f x)*g t := by
  simp_rw [sub_mul]
  rw [integral_sub (h.continuousOn_mul (by fun_prop)) (h.const_mul _),intervalIntegral.integral_const_mul,m,mul_one]
  rfl

lemma massBound {a b : ℝ} (o : a ≤ b) (h : IntervalIntegrable g volume a b)
    (p : exercise_8_3_3_a g) (w : ∀ t ∈ Icc a b, |f (x-t)-f x| ≤ M) :
    |∫ t in a..b, (f (x-t)-f x)*g t| ≤ M*∫ t in a..b, g t := by
  rw [← norm_eq_abs,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.norm_integral_le_of_norm_le o _ (h.const_mul M)
  filter_upwards with t i
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (p t)]
  exact mul_le_mul_of_nonneg_right (w t (Ioc_subset_Icc_self i)) (p t)

lemma split3 (h : Regular g) (p : 0 < d) (q : d ≤ π) :
    (∫ t in -π..π, g t) = (∫ t in -π..-d, g t)+(∫ t in -d..d, g t)+(∫ t in d..π, g t) := by
  have i : -d ∈ uIcc (-π) π := by rw [uIcc_of_le orderPi]; constructor <;> linarith
  have j : d ∈ uIcc (-π) π := by rw [uIcc_of_le orderPi]; constructor <;> linarith
  rw [integral_add_adjacent_intervals (h.mono_set (uIcc_subset_uIcc_left i))
      (h.mono_set (uIcc_subset_uIcc i j)),
    integral_add_adjacent_intervals (h.mono_set (uIcc_subset_uIcc_left j))
      (h.mono_set (uIcc_subset_uIcc_right j))]

theorem p305_l112 (u : Continuous f) (h : Regular g) (p : exercise_8_3_3_a g)
    (m : exercise_8_3_3_b g) (v : 0 < d) (q : d ≤ π) (r : 0 ≤ e)
    (a : ∀ t ∈ Icc (-d) d, |f (x-t)-f x| ≤ e)
    (b : ∀ t ∈ D, |f (x-t)-f x| ≤ M) :
    |conv f g x-f x| ≤ e+M*tails g d := by
  have i : -d ∈ uIcc (-π) π := by rw [uIcc_of_le orderPi]; constructor <;> linarith
  have j : d ∈ uIcc (-π) π := by rw [uIcc_of_le orderPi]; constructor <;> linarith
  have A := massBound (a := -π) (b := -d) (by linarith)
    (h.mono_set (uIcc_subset_uIcc_left i)) p (fun t l => b t ⟨l.1,by linarith [l.2]⟩)
  have B := massBound (show -d ≤ d by linarith) (h.mono_set (uIcc_subset_uIcc i j)) p a
  have C := massBound q (h.mono_set (uIcc_subset_uIcc_right j)) p
    (fun t l => b t ⟨by linarith [l.1],l.2⟩)
  have w : (∫ t in -d..d, g t) ≤ 1 := by
    unfold exercise_8_3_3_b at m
    linarith [split3 h v q,integral_nonneg_of_forall (μ := volume) (show -π ≤ -d by linarith) p,
      integral_nonneg_of_forall (μ := volume) q p]
  rw [p305_l39 u h m,split3 (h.continuousOn_mul (by fun_prop)) v q]
  apply (abs_add_le ..).trans
  apply (add_le_add (abs_add_le ..) C).trans
  unfold tails; linarith [mul_le_mul_of_nonneg_left w r]

theorem approximate {ι : Type} {l : Filter ι} {G : ι → ℝ → ℝ}
    (h : Approx l G) (a : UC f D) (p : Function.Periodic f (2*π)) (x : ℝ) :
    Tendsto (fun i => conv f (G i) x) l (𝓝 (f x)) := by
  have u := periodCont a p
  have v : Continuous (fun t => f (x-t)-f x) := by fun_prop
  obtain ⟨M,b⟩ := corollary_4_1_20 (contUC (v.continuousOn (s := D)))
  apply Metric.tendsto_nhds.mpr
  intro e r
  obtain ⟨d,t,w⟩ := Metric.continuousAt_iff.mp (u.continuousAt (x := x)) (e/2) (half_pos r)
  let z := min (d/2) π
  have i : 0 < z := lt_min (half_pos t) pi_pos
  have j : z ≤ π := min_le_right _ _
  have s := (h.2 z i j).const_mul M
  rw [mul_zero] at s
  filter_upwards [h.1,s.eventually (gt_mem_nhds (half_pos r))] with k m n
  rw [Real.dist_eq]
  refine (p305_l112 u m.1 m.2.1 m.2.2 i j (half_pos r).le ?_ (fun y l => b y l)).trans_lt
    (by linarith)
  intro y l
  rw [← Real.dist_eq]; apply le_of_lt; apply w
  rw [Real.dist_eq,sub_right_comm,sub_self,zero_sub,abs_neg]
  exact (abs_le.mpr l).trans_lt ((min_le_left ..).trans_lt (half_lt_self t))

theorem exercise_8_3_3_corrected {G : ℝ → ℝ → ℝ} (h : Approx (𝓝[<] 1) G)
    (a : UC f D) (p : Function.Periodic f (2*π)) (x : ℝ) :
    Tendsto (fun r => conv f (G r) x) (𝓝[<] 1) (𝓝 (f x)) := approximate h a p x
abbrev exercise_8_3_4_a (G : ℕ → ℝ → ℝ) := ∀ k, exercise_8_3_3_a (G k)
abbrev exercise_8_3_4_b (G : ℕ → ℝ → ℝ) := ∀ k, exercise_8_3_3_b (G k)
abbrev exercise_8_3_4_c := exercise_8_3_3_c (atTop : Filter ℕ)
theorem exercise_8_3_4_corrected {G : ℕ → ℝ → ℝ} (h : Approx atTop G)
    (a : UC f D) (p : Function.Periodic f (2*π)) (x : ℝ) :
    Tendsto (fun k => conv f (G k) x) atTop (𝓝 (f x)) := approximate h a p x

def leftMass (t : ℝ) := 2/π^2*max (-t) 0
lemma leftFacts : exercise_8_3_3_a leftMass ∧ exercise_8_3_3_b leftMass ∧
    (∀ d > 0, (∫ t in d..π, leftMass t) = 0) ∧ conv sin leftMass 0 = 2/π := by
  have c : Continuous leftMass := by unfold leftMass; fun_prop
  have a (t : ℝ) (h : 0 ≤ t) : leftMass t = 0 := by simp [leftMass,max_eq_right (neg_nonpos.mpr h)]
  have b (t : ℝ) (h : t ≤ 0) : leftMass t = 2/π^2*(-t) := by simp [leftMass,max_eq_left (neg_nonneg.mpr h)]
  have n : -π ≤ 0 := neg_nonpos.mpr pi_pos.le
  have z (d : ℝ) (p : 0 ≤ d) : (∫ t in d..π, leftMass t) = 0 := by
    rw [integral_congr (g := fun _ => (0:ℝ)) (fun t i => a t
      ((le_min p pi_pos.le).trans i.1)),intervalIntegral.integral_zero]
  refine ⟨fun t => mul_nonneg (by positivity) (le_max_right ..),?_,fun d p => z d p.le,?_⟩
  · unfold exercise_8_3_3_b
    rw [← integral_add_adjacent_intervals (c.intervalIntegrable (-π) 0) (c.intervalIntegrable _ π),
      z 0 le_rfl,integral_congr (g := fun t => 2/π^2*(-t)) (by
        rw [uIcc_of_le n]; exact fun t i => b t i.2),intervalIntegral.integral_const_mul,intervalIntegral.integral_neg,integral_id]
    field_simp; ring
  have w : Continuous (fun t => sin (0-t)*leftMass t) := by fun_prop
  unfold conv definition_8_3_5
  rw [← integral_add_adjacent_intervals (w.intervalIntegrable (-π) 0) (w.intervalIntegrable _ π),
    integral_congr (a := 0) (g := fun _ => (0:ℝ)) (by
      rw [uIcc_of_le pi_pos.le]; intro t i; simp [a t i.1]),intervalIntegral.integral_zero,
    integral_congr (g := fun t => 2/π^2*((1*t+0)*S 1 t)) (by
      rw [uIcc_of_le n]; intro t i; simp [S,b t i.2]; ring),
    intervalIntegral.integral_const_mul,linearSin _ _ _ _ one_ne_zero]
  simp [C,S]; field_simp <;> ring

theorem exercise_8_3_3_counterexample :
    (∀ r ∈ Ico (0:ℝ) 1, exercise_8_3_3_a leftMass ∧ exercise_8_3_3_b leftMass) ∧
    exercise_8_3_3_c (𝓝[<] (1:ℝ)) (fun _ => leftMass) ∧ UC sin D ∧ Function.Periodic sin (2*π) ∧
    ¬ Tendsto (fun _ => conv sin leftMass 0) (𝓝[<] (1:ℝ)) (𝓝 (sin 0)) := by
  exact ⟨fun _ _ => ⟨leftFacts.1,leftFacts.2.1⟩,fun d p => by simp [leftFacts.2.2.1 d p],
    contUC continuous_sin.continuousOn,sin_periodic,fun h =>
    (by have e := tendsto_nhds_unique h tendsto_const_nhds
        simp [leftFacts.2.2.2,pi_ne_zero] at e; exact (by positivity : (0:ℝ) < 2/π).ne e)⟩
theorem exercise_8_3_4_counterexample : exercise_8_3_4_a (fun _ => leftMass) ∧
    exercise_8_3_4_b (fun _ => leftMass) ∧ exercise_8_3_4_c (fun _ => leftMass) ∧
    UC sin D ∧ Function.Periodic sin (2*π) ∧
    ¬ Tendsto (fun _ : ℕ => conv sin leftMass 0) atTop (𝓝 (sin 0)) := by
  refine ⟨fun _ => leftFacts.1,fun _ => leftFacts.2.1,fun d p => by simp [leftFacts.2.2.1 d p],
    contUC continuous_sin.continuousOn,sin_periodic,fun h => ?_⟩
  have e := tendsto_nhds_unique h tendsto_const_nhds
  simp [leftFacts.2.2.2,pi_ne_zero] at e; exact (by positivity : (0:ℝ) < 2/π).ne e

abbrev PositiveDensity := @exercise_8_3_3_a
abbrev UnitDensity := @exercise_8_3_3_b
abbrev OneSidedConcentration := @exercise_8_3_3_c
abbrev TwoSidedIdentity := @Approx
abbrev ConvolutionError := @p305_l39
abbrev NearFarBudget := @p305_l112
abbrev RadialApproximation := @exercise_8_3_3_corrected
abbrev PositiveSequence := @exercise_8_3_4_a
abbrev NormalizedSequence := @exercise_8_3_4_b
abbrev SequencePositiveTail := @exercise_8_3_4_c
abbrev SequentialApproximation := @exercise_8_3_4_corrected
abbrev LeftDensityRadial := @exercise_8_3_3_counterexample
abbrev LeftDensitySequence := @exercise_8_3_4_counterexample

end
end Bridger.RealAnalysisConstructive.Chapter08
