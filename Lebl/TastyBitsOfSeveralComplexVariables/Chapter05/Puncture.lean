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

namespace Transverse

-- Move a punctured disc to the unit disc and apply part (a).
private lemma removePoint {h : ℂ → ℂ} {a : ℂ} {R : ℝ} (pos : 0 < R)
    (d : ∀ z ∈ ball a R, z ≠ a → DifferentiableAt ℂ h z)
    {mass : ℂ → ℝ} (i : Integrable mass)
    (e : ∀ z ∈ ball a R, z ≠ a → mass z = ‖h z‖^2) :
    DifferentiableAt ℂ (update h a (limUnder (𝓝[≠] a) h)) a := by
  let T := MeasurableEquiv.piUnique (fun _ : Fin 1 => ℂ)
  have mp : MeasurePreserving T volume volume :=
    volume_preserving_piUnique (fun _ : Fin 1 => ℂ)
  let move (x : Space 1) := a + R • x 0
  have dm : Differentiable ℂ move := by unfold move; fun_prop
  have image (x) (hx : x ∈ puncture) : move x ∈ ball a R ∧ move x ≠ a := by
    have z : x 0 ≠ 0 := by
      intro h0
      apply hx.2
      funext j
      rw [Subsingleton.elim j 0,h0]
      rfl
    have dis : dist (move x) a = R * ‖x 0‖ := by
      simp [move,dist_eq_norm_sub,abs_of_pos pos]
    refine ⟨mem_ball.mpr ?_,dist_pos.mp ?_⟩
    · rw [dis]
      exact mul_lt_of_lt_one_right pos (p013_l32.mp hx.1 0)
    · rw [dis]
      exact mul_pos pos (norm_pos_iff.mpr z)
  have reg : DifferentiableOn ℂ (h ∘ move) puncture := fun x hx =>
    ((d _ (image x hx).1 (image x hx).2).comp x (dm x)).differentiableWithinAt
  have op : IsOpen puncture := isOpen_ball.sdiff isClosed_singleton
  have sq : MemLp (h ∘ move) 2 (bulk puncture) := by
    apply (memLp_two_iff_integrable_sq_norm
      (reg.continuousOn.aestronglyMeasurable op.measurableSet)).mpr
    have t := (measurePreserving_add_left volume a).integrable_comp_of_integrable i
    have m : Integrable (mass ∘ move) := mp.integrable_comp_of_integrable (t.comp_smul pos.ne')
    exact m.integrableOn.congr_fun (fun x hx => e _ (image x hx).1 (image x hx).2) op.measurableSet
  obtain ⟨G,agree,_⟩ := exercise_5_2_3_a (embed reg sq)
  let back (z : ℂ) := scalarPoint (R⁻¹ • (z-a))
  have db : Differentiable ℂ back := by unfold back scalarPoint; fun_prop
  have center : back a = 0 := by simp [back]; rfl
  have near : ∀ᶠ z in 𝓝[≠] a, rep G (back z) = h z := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      ((db a).continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds
        (show back a ∈ UnitPolydisc 1 by rw [center]; exact mem_ball_self one_pos)))] with z ne hz
    have inv : move (back z) = z := by
      unfold back move scalarPoint
      rw [smul_inv_smul₀ pos.ne',add_sub_cancel]
    have member : back z ∈ puncture := ⟨hz,fun eq => ne (by
      change z = a
      rw [← inv,show back z = 0 from eq]
      simp [move])⟩
    rw [agree member,rep_embed op reg sq member,comp_apply,inv]
  have holo := ((rep_diff G).differentiableAt (isOpen_ball.mem_nhds
    (show back a ∈ UnitPolydisc 1 by rw [center]; exact mem_ball_self one_pos))).comp a (db a)
  have lim : limUnder (𝓝[≠] a) h = rep G (back a) :=
    ((holo.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' near).limUnder_eq
  obtain ⟨W,w,eq⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp near
  apply holo.congr_of_eventuallyEq
  filter_upwards [w] with z hz
  by_cases za : z = a
  · rw [za,update_self,lim]; rfl
  · rw [update_of_ne za]
    exact (eq ⟨hz,za⟩).symm

variable {n : ℕ}

-- For each fixed displacement, translation preserves the total mass.
-- Reverse the integrations to get finite mass on almost every disc.
private lemma slices {mass : Space n → ℝ} (meas : Measurable mass) (i : Integrable mass)
    (v : Space n) (r : ℝ) :
    ∀ᵐ y ∂volume, IntegrableOn (mass ∘ line y v) (ball (0 : ℂ) r) := by
  let μ := volume.restrict (ball (0 : ℂ) r)
  haveI : IsFiniteMeasure μ := ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  let f (p : Space n × ℂ) := mass (line p.1 v p.2)
  have m : Measurable f := meas.comp (show Continuous (fun p : Space n × ℂ =>
    line p.1 v p.2) by unfold line; fun_prop).measurable
  have prod : Integrable f (volume.prod μ) := by
    apply (integrable_prod_iff' m.aestronglyMeasurable).mpr
    refine ⟨ae_of_all _ (fun t => (measurePreserving_add_right volume (t • v)).integrable_comp_of_integrable i),?_⟩
    have eq (t : ℂ) : (∫ y, ‖f (y,t)‖) = ∫ y, ‖mass y‖ :=
      integral_add_right_eq_self (fun y => ‖mass y‖) (t • v)
    simp_rw [eq]
    exact integrable_const _
  exact prod.prod_right_ae

-- The exceptional parameters on a transverse disc are isolated.
private lemma discBound {h q : ℂ → ℂ} {r M : ℝ} (hr : 0 < r)
    (dq : ∀ z ∈ closedBall (0 : ℂ) r, DifferentiableAt ℂ q z) (center : q 0 ≠ 0)
    (dh : ∀ z ∈ closedBall (0 : ℂ) r, q z ≠ 0 → DifferentiableAt ℂ h z)
    (edge : ∀ z ∈ sphere (0 : ℂ) r, q z ≠ 0 ∧ ‖h z‖ ≤ M)
    {mass : ℂ → ℝ} (i : IntegrableOn mass (ball (0 : ℂ) r))
    (e : ∀ z ∈ ball (0 : ℂ) r, q z ≠ 0 → mass z = ‖h z‖^2) : ‖h 0‖ ≤ M := by
  let H (z) := if q z = 0 then limUnder (𝓝[≠] z) h else h z
  have agrees (z) (hz : q z ≠ 0) : H z = h z := if_neg hz
  have analytic : AnalyticOnNhd ℂ q (ball 0 r) :=
    (show DifferentiableOn ℂ q (ball 0 r) from fun z hz =>
      (dq z (ball_subset_closedBall hz)).differentiableWithinAt).analyticOnNhd isOpen_ball
  have reg (a) (ha : a ∈ closedBall (0 : ℂ) r) : DifferentiableAt ℂ H a := by
    by_cases zero : q a = 0
    · have interior : a ∈ ball (0 : ℂ) r := lt_of_le_of_ne (mem_closedBall.mp ha)
        (fun eq => (edge a eq).1 zero)
      have isolated : ∀ᶠ z in 𝓝[≠] a, q z ≠ 0 := by
        by_contra no
        exact center (analytic.eqOn_zero_of_preconnected_of_frequently_eq_zero
          (convex_ball _ _).isPreconnected interior (fun eq => no eq) (mem_ball_self hr))
      obtain ⟨W,w,k⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp isolated
      obtain ⟨R,pos,sub⟩ := Metric.mem_nhds_iff.mp (inter_mem w (isOpen_ball.mem_nhds interior))
      have hit (z) (hz : z ∈ ball a R) (ne : z ≠ a) : q z ≠ 0 := k ⟨(sub hz).1,ne⟩
      have ext := removePoint pos
        (fun z hz ne => dh z (ball_subset_closedBall (sub hz).2) (hit z hz ne))
        (integrable_indicator_iff measurableSet_ball |>.mpr i)
        (fun z hz ne => (indicator_of_mem (sub hz).2 mass).trans (e z (sub hz).2 (hit z hz ne)))
      apply ext.congr_of_eventuallyEq
      filter_upwards [ball_mem_nhds a pos] with z hz
      by_cases za : z = a
      · rw [za,update_self]
        exact if_pos zero
      · rw [update_of_ne za,agrees z (hit z hz za)]
    · exact (dh a ha zero).congr_of_eventuallyEq
        (((dq a ha).continuousAt.eventually (isOpen_ne.mem_nhds zero)).mono agrees)
  have full : DiffContOnCl ℂ H (ball 0 r) :=
    ⟨fun z hz => (reg z (ball_subset_closedBall hz)).differentiableWithinAt,
      fun z hz => (reg z (closure_ball_subset_closedBall hz)).continuousAt.continuousWithinAt⟩
  rw [← agrees 0 center]
  apply Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball full _
    (subset_closure (mem_ball_self hr))
  rw [frontier_ball _ hr.ne']
  intro t ht
  rw [agrees t (edge t ht).1]
  exact (edge t ht).2

variable {U : Set (Space n)} {g : Space n → ℂ}

-- One closed disc in U with rim off the zero set gives a whole tube
-- of parallel discs with compact union of rims.
private lemma tube (hu : p006_l08 U) (hg : definition_1_1_2 U g)
    (ne : ¬ EqOn g 0 U) {a} (ha : a ∈ U) :
    ∃ (v : Space n) (r s : ℝ), 0 < r ∧ 0 < s ∧ ∀ y ∈ closedBall a s,
      MapsTo (line y v) (closedBall 0 r) U ∧ MapsTo (line y v) (sphere 0 r) (regularSet U g) := by
  obtain ⟨v,good⟩ := p041_l03 hu hg ne ha
  obtain ⟨W,w,hit⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp good
  obtain ⟨r,hr,sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (inter_mem w
    ((line_diff a v).continuous.continuousAt.preimage_mem_nhds (hu.1.mem_nhds
      (show line a v 0 ∈ U by simpa [line]))))
  have cont : Continuous (fun p : Space n × ℂ => line p.1 v p.2) := by unfold line; fun_prop
  have move {K : Set ℂ} {V : Set (Space n)} (k : IsCompact K) (o : IsOpen V)
      (im : MapsTo (line a v) K V) : ∀ᶠ y in 𝓝 a, ∀ t ∈ K, line y v t ∈ V :=
    k.eventually_forall_of_forall_eventually fun _ h =>
      cont.continuousAt.preimage_mem_nhds (o.mem_nhds (im h))
  have inside := move (isCompact_closedBall 0 r) hu.1 (fun _ h => (sub h).2)
  have rim := move (isCompact_sphere 0 r) (p041_l37 hu hg ne).1 (fun t ht =>
    hit ⟨(sub (sphere_subset_closedBall ht)).1, fun z => by
      change t = 0 at z
      subst t
      simp [hr.ne] at ht⟩)
  obtain ⟨s,hs,h⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (inside.and rim)
  exact ⟨v,r,s,hr,hs,fun y hy => ⟨fun t => (h hy).1 t,fun t => (h hy).2 t⟩⟩

private lemma bounded (hu : p006_l08 U) (hg : definition_1_1_2 U g)
    (ne : ¬ EqOn g 0 U) (F : A (regularSet U g)) :
    p040_l43 U (regularSet U g) (rep F) := by
  let D := regularSet U g
  have op : IsOpen D := (p041_l37 hu hg ne).1
  let mass := D.indicator (fun y => ‖rep F y‖^2)
  have measurable : Measurable mass := by
    apply measurable_of_restrict_of_restrict_compl op.measurableSet
    · have c := continuousOn_iff_continuous_restrict.mp (rep_diff F).continuousOn
      have eq : D.restrict mass = fun x : D => ‖D.restrict (rep F) x‖^2 := by
        funext x
        exact indicator_of_mem x.property (fun y => ‖rep F y‖^2)
      rw [eq]
      exact (c.norm.pow 2).measurable
    · have eq : Dᶜ.restrict mass = fun _ => 0 := by
        funext x
        exact indicator_of_notMem x.property (fun y => ‖rep F y‖^2)
      rw [eq]
      exact measurable_const
  have integrable : Integrable mass :=
    (integrable_indicator_iff op.measurableSet).mpr (p160_l39 F).1
  intro a ha
  obtain ⟨v,r,s,hr,hs,inTube⟩ := tube hu hg ne ha
  let K := closedBall a s ×ˢ sphere (0 : ℂ) r
  have k : IsCompact K := (isCompact_closedBall _ _).prod (isCompact_sphere _ _)
  let L (p : Space n × ℂ) := line p.1 v p.2
  have c : Continuous L := by unfold L line; fun_prop
  have im : MapsTo L K D := fun p hp => (inTube p.1 hp.1).2 hp.2
  obtain ⟨M,rim⟩ := k.exists_bound_of_continuousOn
    ((rep_diff F).continuousOn.comp c.continuousOn im)
  refine ⟨M,?_⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds a hs)] with x hx h
  -- A strict violation persists on an open set, which must meet
  -- the full-measure family of square-integrable slices.
  by_contra! bad
  let B := {y ∈ ball a s ∩ D | M < ‖rep F y‖}
  have b : B ∈ 𝓝 x := inter_mem ((isOpen_ball.inter op).mem_nhds ⟨h,hx⟩)
    (((rep_diff F).continuousOn.continuousAt (op.mem_nhds hx)).norm.preimage_mem_nhds
      (lt_mem_nhds bad))
  obtain ⟨y,⟨⟨hy,yd⟩,large⟩,finite⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (volume.measure_pos_of_mem_nhds b).ne' (ae_restrict_of_ae (slices measurable integrable v r))
  have yb := ball_subset_closedBall hy
  obtain ⟨inside,edge⟩ := inTube y yb
  have limit : ‖(rep F ∘ line y v) 0‖ ≤ M := by
    apply discBound (q := g ∘ line y v) hr _ _ _ _ finite
    · intro t ht nonzero
      exact indicator_of_mem (show line y v t ∈ D from
        ⟨inside (ball_subset_closedBall ht),nonzero⟩) (fun y => ‖rep F y‖^2)
    · exact fun t ht => ((joint hu.1 hg).differentiableAt
        (hu.1.mem_nhds (inside ht))).comp t (line_diff y v t)
    · simpa [line] using (show g y ≠ 0 from yd.2)
    · exact fun t ht nz => ((rep_diff F).differentiableAt
        (op.mem_nhds ⟨inside ht,nz⟩)).comp t (line_diff y v t)
    · exact fun t ht => ⟨(edge ht).2,rim (y,t) ⟨yb,ht⟩⟩
  exact large.not_ge (by simpa [line] using limit)

-- Almost every parameter on each line avoids the zero set. Swap the
-- quantifiers and translate a small good displacement back to the center.
private lemma null (hu : p006_l08 U) (hg : definition_1_1_2 U g)
    (ne : ¬ EqOn g 0 U) : volume (U \ regularSet U g) = 0 := by
  let D := regularSet U g
  have op : IsOpen D := (p041_l37 hu hg ne).1
  apply measure_null_of_locally_null
  intro a ha
  obtain ⟨v,r,s,hr,hs,inTube⟩ := tube hu hg ne ha.1
  let B := ball a s
  let T := closedBall (0 : ℂ) r
  have good : ∀ᵐ y ∂volume.restrict B, ∀ᵐ t ∂volume.restrict T, line y v t ∈ D := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
    obtain ⟨inside,rim⟩ := inTube y (ball_subset_closedBall hy)
    have hol : AnalyticOnNhd ℂ (g ∘ line y v) T := by
      have o : IsOpen (line y v ⁻¹' U) := hu.1.preimage (line_diff y v).continuous
      exact (((joint hu.1 hg).comp (line_diff y v).differentiableOn
        (mapsTo_preimage _ U)).analyticOnNhd o).mono inside
    have nz : ¬ EqOn (g ∘ line y v) 0 T := by
      intro h
      have ht : (r : ℂ) ∈ sphere 0 r := by simp [abs_of_pos hr]
      exact (rim ht).2 (h (sphere_subset_closedBall ht))
    have avoids := (hol.eqOn_zero_or_eventually_ne_zero_of_preconnected
      (convex_closedBall _ _).isPreconnected).resolve_left nz
    filter_upwards [ae_restrict_mem measurableSet_closedBall,
      avoids.filter_mono (ae_restrict_le_codiscreteWithin measurableSet_closedBall)] with t ht hit
    exact ⟨inside ht,hit⟩
  have c : Continuous (fun p : Space n × ℂ => line p.1 v p.2) := by unfold line; fun_prop
  have swap : ∀ᵐ t ∂volume.restrict T, ∀ᵐ y ∂volume.restrict B, line y v t ∈ D :=
    (Measure.ae_ae_comm (p := fun y t => line y v t ∈ D)
      (op.preimage c).measurableSet).mp good
  let S := T ∩ {t : ℂ | a + -(t • v) ∈ B}
  have small : S ∈ 𝓝 (0 : ℂ) := inter_mem (closedBall_mem_nhds _ hr)
    ((show Continuous (fun t : ℂ => a + -(t • v)) by fun_prop).continuousAt.preimage_mem_nhds
      (isOpen_ball.mem_nhds (by simp [hs])))
  obtain ⟨t,ht,avoid⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (volume.measure_pos_of_mem_nhds small).ne'
    (ae_restrict_of_ae_restrict_of_subset (show S ⊆ T from inter_subset_left) swap)
  let shift (x : Space n) := x + -(t • v)
  have close : shift ⁻¹' B ∈ 𝓝 a :=
    (show Continuous shift by unfold shift; fun_prop).continuousAt.preimage_mem_nhds
      (isOpen_ball.mem_nhds ht.2)
  refine ⟨shift ⁻¹' B ∩ (U \ D),inter_mem (mem_nhdsWithin_of_mem_nhds close) self_mem_nhdsWithin,?_⟩
  have ae := (measurePreserving_add_right volume (-(t • v))).quasiMeasurePreserving.ae
    ((ae_restrict_iff' measurableSet_ball).mp avoid)
  have sure : ∀ᵐ x ∂volume, x ∈ shift ⁻¹' B → x ∈ D := by
    filter_upwards [ae] with x hx
    exact fun h => by simpa [line] using hx h
  apply measure_mono_null _ (ae_iff.mp sure)
  exact fun _ hx h => hx.2.2 (h hx.1)

end Transverse

theorem exercise_5_2_3_b {n : ℕ} {U : Set (Space n)} {g : Space n → ℂ}
    (hu : p006_l08 U) (hg : definition_1_1_2 U g) (ne : ¬ EqOn g 0 U)
    (F : A (regularSet U g)) :
    ∃ G : A U, EqOn (rep G) (rep F) (regularSet U g) ∧ ‖G‖ = ‖F‖ := by
  have op := (p041_l37 hu hg ne).1
  obtain ⟨f,hf,eq,_⟩ := theorem_1_6_1 hu hg ne (of_joint op (rep_diff F))
    (Transverse.bounded hu hg ne F)
  have same : bulk (regularSet U g) = bulk U := by
    apply Measure.restrict_congr_set
    apply EventuallyLE.antisymm (ae_of_all _ (fun _ h => h.1))
    exact ae_iff.mpr (measure_mono_null (fun x h => Classical.not_imp.mp h) (Transverse.null hu hg ne))
  have m : MemLp f 2 (bulk U) := by
    rw [← same]
    apply (Lp.memLp F.val).ae_eq
    filter_upwards [rep_ae F,ae_restrict_mem op.measurableSet] with x hx h
    exact hx.symm.trans (eq h).symm
  let G := embed (joint hu.1 hf) m
  have agrees : EqOn (rep G) (rep F) (regularSet U g) :=
    ((rep_embed hu.1 (joint hu.1 hf) m).mono inter_subset_left).trans eq
  refine ⟨G,agrees,?_⟩
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),(p160_l39 G).2,(p160_l39 F).2]
  change (∫ x, ‖rep G x‖^2 ∂bulk U) = _
  rw [← same]
  exact setIntegral_congr_fun op.measurableSet (fun x hx => by rw [agrees hx])
abbrev RemovableBergmanZeroSet := @exercise_5_2_3_b

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter05
