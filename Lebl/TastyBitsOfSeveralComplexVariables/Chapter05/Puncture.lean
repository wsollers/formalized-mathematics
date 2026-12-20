import Lebl.TastyBitsOfSeveralComplexVariables.Chapter05.Disc
import Mathlib.Analysis.Complex.RemovableSingularity

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter05
open Chapter01 Chapter00 Complex MeasureTheory Filter Metric Set Function Asymptotics
open scoped Real Topology

abbrev puncture := UnitPolydisc 1 \ {(0:Space 1)}

-- The shrinking L² mass improves the borderline C/|z| estimate to o(1/|z|).
private lemma small_norm (F : A puncture) {ε : ℝ} (p : 0 < ε) :
    ∃ R > (0:ℝ), ∃ G : A (puncture ∩ ball 0 R), ‖G‖ < ε ∧
      EqOn (rep G) (rep F) (puncture ∩ ball 0 R) := by
  let g (x : Space 1) := ‖rep F x‖^2
  have i : Integrable g (bulk puncture) := (p160_l39 F).1
  have lim : Tendsto (fun r : ℝ => ∫ x, (ball 0 r).indicator g x ∂bulk puncture)
      (𝓝[>] 0) (𝓝 0) := by
    conv_rhs => rw [← integral_zero (μ := bulk puncture) (Space 1) ℝ]
    refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖g x‖)
      (Eventually.of_forall fun _ => i.aestronglyMeasurable.indicator measurableSet_ball)
      (Eventually.of_forall fun r => Eventually.of_forall fun x => ?_) i.norm ?_
    · by_cases h : x ∈ ball 0 r <;> simp [h]
    filter_upwards [ae_restrict_of_ae (volume.ae_ne (0:Space 1))] with x hx
    apply tendsto_const_nhds.congr'
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (dist_pos.mpr hx))] with r hr
    exact (indicator_of_notMem (show x ∉ ball 0 r from not_lt.mpr
      (show r < dist x 0 from hr).le) g).symm
  obtain ⟨R,hR,q⟩ := (Eventually.and (eventually_mem_nhdsWithin (s := Ioi (0:ℝ)))
    (lim.eventually (gt_mem_nhds (sq_pos_of_pos p)))).exists
  let D := puncture ∩ ball 0 R
  have o : IsOpen D := (isOpen_ball.sdiff isClosed_singleton).inter isOpen_ball
  have d := (rep_diff F).mono (show D ⊆ puncture from inter_subset_left)
  have m : MemLp (rep F) 2 (bulk D) := ((Lp.memLp F.val).ae_eq
    (rep_ae F).symm).mono_measure (Measure.restrict_mono inter_subset_left le_rfl)
  let G := embed d m
  have e : EqOn (rep G) (rep F) D := rep_embed o d m
  refine ⟨R,hR,G,?_,e⟩
  change (∫ x, (ball 0 R).indicator g x ∂bulk puncture) < ε^2 at q
  rw [integral_indicator measurableSet_ball,bulk,Measure.restrict_restrict measurableSet_ball,
    inter_comm] at q
  rw [← sq_lt_sq₀ (norm_nonneg _) p.le,(p160_l39 G).2]
  rwa [setIntegral_congr_fun o.measurableSet (show EqOn (fun x => ‖rep G x‖^2) g D from
    fun _ h => by dsimp only; rw [e h] <;> rfl)]

theorem exercise_5_2_3_a (F : A puncture) :
    ∃ G : A (UnitPolydisc 1), EqOn (rep G) (rep F) puncture ∧ ‖G‖ = ‖F‖ := by
  let f := rep F ∘ scalarPoint
  have d : DifferentiableOn ℂ f (UnitDisc \ {0}) := by
    apply (rep_diff F).comp (show Differentiable ℂ scalarPoint by unfold scalarPoint; fun_prop).differentiableOn
    exact fun z hz => ⟨scalar_mem hz.1,fun e => hz.2 (congrFun (show scalarPoint z = 0 from e) 0)⟩
  have h : (fun z => f z - f 0) =o[𝓝[≠] 0] fun z => (z-0)⁻¹ := by
    rw [isLittleO_iff]
    intro c hc
    obtain ⟨R,p,G,b,e⟩ := small_norm F (show 0 < c * Real.sqrt π / 4 by positivity)
    have t : Tendsto (fun z : ℂ => ‖f 0‖ * ‖z‖) (𝓝[≠] 0) (𝓝 0) := by
      simpa using (continuousWithinAt_id.tendsto (x := (0:ℂ)) (s := {(0:ℂ)}ᶜ)).norm.const_mul ‖f 0‖
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (ball_mem_nhds 0 (half_pos (lt_min one_pos p))),t.eventually (gt_mem_nhds (half_pos hc))]
      with z nz hz hz'
    have r := norm_pos_iff.mpr (show z ≠ 0 from nz)
    have q := mem_ball_zero_iff.mp hz
    let D := puncture ∩ ball 0 R
    have o : IsOpen D := (isOpen_ball.sdiff isClosed_singleton).inter isOpen_ball
    have s : closedBall (scalarPoint z) (‖z‖/2) ⊆ D := by
      intro x hx
      have a := mem_closedBall.mp hx
      have l : dist (scalarPoint z) 0 = ‖z‖ := by unfold scalarPoint; rw [dist_zero_right,pi_norm_const]
      have u := dist_triangle x (scalarPoint z) 0
      refine ⟨⟨mem_ball.mpr (by linarith [min_le_left (1:ℝ) R]),?_⟩,
        mem_ball.mpr (by linarith [min_le_right (1:ℝ) R])⟩
      rintro (rfl : x = 0)
      rw [dist_comm,l] at a
      linarith
    have bound := box_estimate o (half_pos r) s (rep_diff G) (rep_ae G)
    rw [e (s (mem_closedBall_self (half_pos r).le)),pow_one,mul_one,
      Real.sqrt_mul Real.pi_pos.le,Real.sqrt_sq (half_pos r).le,le_inv_mul_iff₀ (by positivity)] at bound
    have y : ‖f z‖ * ‖z‖ ≤ c/2 := by
      apply le_of_mul_le_mul_left _ (Real.sqrt_pos.mpr Real.pi_pos)
      change Real.sqrt π * (‖rep F (scalarPoint z)‖ * ‖z‖) ≤ _
      change ‖G.val‖ < c * Real.sqrt π / 4 at b
      linarith only [b,bound]
    change ‖f 0‖ * ‖z‖ < c/2 at hz'
    rw [sub_zero,norm_inv,← div_eq_mul_inv,le_div_iff₀ r]
    exact (mul_le_mul_of_nonneg_right (norm_sub_le _ _) r.le).trans (by rw [add_mul]; linarith)
  let g := update f 0 (limUnder (𝓝[≠] 0) f)
  have dg : DifferentiableOn ℂ g UnitDisc :=
    Complex.differentiableOn_update_limUnder_of_isLittleO (ball_mem_nhds _ one_pos) d h
  let G (x : Space 1) := g (x 0)
  have a : DifferentiableOn ℂ G (UnitPolydisc 1) :=
    dg.comp (show Differentiable ℂ (fun x : Space 1 => x 0) by fun_prop).differentiableOn
      (fun x hx => mem_ball_zero_iff.mpr (p013_l32.mp hx 0))
  have e : EqOn G (rep F) puncture := by
    intro x hx
    have id : scalarPoint (x 0) = x := by funext i; rw [Subsingleton.elim i 0]; rfl
    have nz : x 0 ≠ 0 := fun q => hx.2 (by rw [← id,q]; rfl)
    simp [G,g,update_of_ne nz,f,id]
  have μ : bulk puncture = bulk (UnitPolydisc 1) :=
    Measure.restrict_congr_set (sdiff_null_ae_eq_self (measure_singleton _))
  have m : MemLp G 2 (bulk (UnitPolydisc 1)) := by
    rw [← μ]
    apply (Lp.memLp F.val).ae_eq
    filter_upwards [rep_ae F,ae_restrict_mem (isOpen_ball.sdiff isClosed_singleton).measurableSet]
      with x hx h using hx.symm.trans (e h).symm
  let H := embed a m
  have r := (rep_embed isOpen_ball a m).mono (show puncture ⊆ UnitPolydisc 1 from sdiff_subset)
  refine ⟨H,r.trans e,?_⟩
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),(p160_l39 H).2,(p160_l39 F).2]
  change (∫ x, ‖rep H x‖^2 ∂bulk (UnitPolydisc 1)) = _
  rw [← μ]
  exact setIntegral_congr_fun (isOpen_ball.sdiff isClosed_singleton).measurableSet
    (fun x hx => by rw [(r.trans e) hx])
abbrev RemovableSquareIntegrablePuncture := exercise_5_2_3_a

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter05
