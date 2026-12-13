import Rudin.PrinciplesOfMathematicalAnalysis.Chapter07.Uniform
import Mathlib.Topology.UniformSpace.Dini
import Mathlib.Topology.ContinuousMap.Bounded.Normed

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter07
open Filter Topology Set
noncomputable section
variable {X Y : Type*} {s : Set X} {a b x : ℝ}

theorem theorem_7_11 [MetricSpace Y] [CompleteSpace Y] {u : ℕ → X → Y} {f : X → Y}
    {A : ℕ → Y} {l : Filter X} [l.NeBot] (hs : s ∈ l)
    (H : TendstoUniformlyOn u f atTop s) (D : ∀ n, Tendsto (u n) l (𝓝 (A n))) :
    ∃ y, Tendsto A atTop (𝓝 y) ∧ Tendsto f l (𝓝 y) := by
  have C : CauchySeq A := by
    apply Metric.cauchySeq_iff.mpr
    intro ε he
    obtain ⟨N,R⟩ := theorem_7_8.mp ⟨f,H⟩ _ (half_pos he)
    refine ⟨N,fun n hn m hm => lt_of_le_of_lt ?_ (half_lt_self he)⟩
    exact le_of_tendsto ((D n).dist (D m)) (eventually_of_mem hs (R n hn m hm))
  obtain ⟨y,T⟩ := cauchySeq_tendsto_of_complete C
  refine ⟨y,T,Metric.tendsto_nhds.mpr fun ε he => ?_⟩
  have p : 0 < ε/3 := by positivity
  obtain ⟨n,R,S⟩ := ((Metric.tendstoUniformlyOn_iff.mp H _ p).and
    (Metric.tendsto_nhds.mp T _ p)).exists
  filter_upwards [hs,Metric.tendsto_nhds.mp (D n) _ p] with x hx h
  linarith [R x hx,dist_triangle (f x) (u n x) y,dist_triangle (u n x) (A n) y]
noncomputable abbrev InterchangeLimits := @theorem_7_11

theorem theorem_7_12 [TopologicalSpace X] [MetricSpace Y] {u : ℕ → X → Y} {f : X → Y}
    (C : ∀ n, ContinuousOn (u n) s) (T : TendstoUniformlyOn u f atTop s) :
    ContinuousOn f s := T.continuousOn (Eventually.of_forall C).frequently
noncomputable abbrev UniformLimitContinuous := @theorem_7_12

theorem theorem_7_13 [TopologicalSpace X] {u : ℕ → X → ℝ} {f : X → ℝ}
    (K : IsCompact s) (C : ∀ n, ContinuousOn (u n) s) (F : ContinuousOn f s)
    (H : PointwiseLimit u f s) (A : ∀ x ∈ s, ∀ n, u (n+1) x ≤ u n x) :
    TendstoUniformlyOn u f atTop s :=
  Antitone.tendstoUniformlyOn_of_forall_tendsto K C
    (fun x hx => antitone_nat_of_succ_le (A x hx)) F H
noncomputable abbrev Dini := @theorem_7_13

theorem noncompact_dini :
    let u := fun (n : ℕ) (x : ℝ) => 1/(n*x+1)
    (∀ n, ContinuousOn (u n) (Ioo 0 1)) ∧
    (∀ x ∈ Ioo 0 1, Antitone (fun n => u n x)) ∧
    PointwiseLimit u (fun _ => 0) (Ioo 0 1) ∧
    ¬TendstoUniformlyOn u (fun _ => 0) atTop (Ioo 0 1) := by
  intro u
  refine ⟨?_,?_,?_,?_⟩
  · intro n t ht
    have := ht.1
    unfold u
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch := positivity)
  · intro t ht i j l
    have := ht.1
    exact one_div_le_one_div_of_le (by positivity) (by gcongr)
  · intro t ht
    exact tendsto_const_nhds.div_atTop (tendsto_atTop_mono
      (fun n => (lt_add_one _).le) (tendsto_natCast_atTop_atTop.atTop_mul_const ht.1))
  intro H
  obtain ⟨n,h,p⟩ := ((Metric.tendstoUniformlyOn_iff.mp H (1/2) (by norm_num)).and
    (eventually_gt_atTop 1)).exists
  have q : 1 < (n:ℝ) := by exact_mod_cast p
  have T := h (1/n) ⟨by positivity,(div_lt_iff₀ (by positivity : 0 < (n:ℝ))).mpr (by simpa using q)⟩
  unfold u at T
  rw [mul_one_div_cancel (by positivity : (n:ℝ) ≠ 0)] at T
  norm_num [Real.dist_eq] at T
noncomputable abbrev NoncompactDiniFailure := @noncompact_dini

theorem continuity_converse :
    ∃ u : ℕ → ℝ → ℝ, (∀ n, ContinuousOn (u n) (Ioo 0 1)) ∧
    PointwiseLimit u (fun _ => 0) (Ioo 0 1) ∧ ContinuousOn (fun _ : ℝ => (0:ℝ)) (Ioo 0 1) ∧
    ¬TendstoUniformlyOn u (fun _ => 0) atTop (Ioo 0 1) :=
  ⟨_,noncompact_dini.1,noncompact_dini.2.2.1,continuousOn_const,noncompact_dini.2.2.2⟩
noncomputable abbrev ContinuousNonuniformLimit := @continuity_converse

variable [MetricSpace X]

def definition_7_14 (X : Type*) [MetricSpace X] := BoundedContinuousFunction X ℂ
noncomputable abbrev BoundedContinuousSpace := @definition_7_14

theorem definition_7_14_norm (f g : BoundedContinuousFunction X ℂ) :
    ‖f‖ = ⨆ x, ‖f x‖ ∧ (‖f‖ = 0 ↔ f = 0) ∧ ‖f+g‖ ≤ ‖f‖+‖g‖ ∧ dist f g = ‖f-g‖ :=
  ⟨BoundedContinuousFunction.norm_eq_iSup_norm _,norm_eq_zero,norm_add_le _ _,dist_eq_norm _ _⟩
noncomputable abbrev SupremumMetricLaws := @definition_7_14_norm

theorem definition_7_14_convergence (u : ℕ → BoundedContinuousFunction X ℂ) (f : BoundedContinuousFunction X ℂ) :
    Tendsto u atTop (𝓝 f) ↔ TendstoUniformly (fun n => u n) f atTop :=
  BoundedContinuousFunction.tendsto_iff_tendstoUniformly
noncomputable abbrev UniformConvergenceInSupremumMetric := @definition_7_14_convergence

theorem definition_7_14_compact [CompactSpace X] (f : X → ℂ) (C : Continuous f) :
    ∃ g : BoundedContinuousFunction X ℂ, ∀ x, g x = f x :=
  ⟨BoundedContinuousFunction.mkOfCompact (⟨f,C⟩ : C(X,ℂ)),fun _ => rfl⟩
noncomputable abbrev CompactDomainAutomaticBound := @definition_7_14_compact

theorem theorem_7_15 : CompleteSpace (BoundedContinuousFunction X ℂ) := inferInstance
noncomputable abbrev SupremumCompleteness := @theorem_7_15

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter07
