import Lebl.TastyBitsOfSeveralComplexVariables.AppendixB.Examples
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter02.DiscTests
import Mathlib.Analysis.Complex.Convex

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.AppendixB
open Set Complex MeasureTheory
open scoped Topology ComplexConjugate Interval
variable {U : Set ℂ} {f : ℂ → ℂ}

-- The open rectangle may touch the axis at its boundary. If it crosses
-- the axis, add the two rectangles cut there, cancelling the common edge.
private lemma across_axis (o : IsOpen U) (c : ContinuousOn f U)
    (d : DifferentiableOn ℂ f (U \ Axis U)) : DifferentiableOn ℂ f U := by
  refine (isConservativeOn_and_continuousOn_iff_isDifferentiableOn o).mp
    ⟨fun z w s => ?_,c⟩
  rw [← add_eq_zero_iff_eq_neg,wedgeIntegral_add_wedgeIntegral_eq]
  have side (a b : ℝ) (t : [[a,b]] ⊆ [[z.im,w.im]])
      (n : (0:ℝ) ∉ Ioo (min a b) (max a b)) :=
    integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn f
      ⟨z.re,a⟩ ⟨w.re,b⟩ (c.mono (fun _ h => s ⟨h.1,t h.2⟩))
        (d.mono fun u h => ⟨s ⟨⟨h.1.1.le,h.1.2.le⟩,t ⟨h.2.1.le,h.2.2.le⟩⟩,
          fun l => n ((show u.im = 0 from l.2) ▸ h.2)⟩)
  by_cases m : (0:ℝ) ∈ Ioo (min z.im w.im) (max z.im w.im)
  · have v : (0:ℝ) ∈ [[z.im,w.im]] := ⟨m.1.le,m.2.le⟩
    have L : [[z.im,0]] ⊆ [[z.im,w.im]] := uIcc_subset_uIcc left_mem_uIcc v
    have R : [[0,w.im]] ⊆ [[z.im,w.im]] := uIcc_subset_uIcc v right_mem_uIcc
    have p := side z.im 0 L (by
      rcases le_total z.im 0 with h|h
      · simp [max_eq_right h]
      simp [min_eq_right h])
    have q := side 0 w.im R (by
      rcases le_total 0 w.im with h|h
      · simp [min_eq_left h]
      simp [max_eq_left h])
    have vertical (x : ℝ) (hx : x ∈ [[z.re,w.re]]) {a b : ℝ}
        (u : [[a,b]] ⊆ [[z.im,w.im]]) :
        IntervalIntegrable (fun y : ℝ => f (x + y * I)) volume a b := by
      apply ContinuousOn.intervalIntegrable
      exact c.comp (show ContinuousOn (fun y : ℝ => (x:ℂ) + y * I) [[a,b]] by fun_prop)
        (fun y hy => s (by simp [Rectangle,mem_reProdIm,hx,u hy]))
    rw [← intervalIntegral.integral_add_adjacent_intervals
        (vertical _ right_mem_uIcc L) (vertical _ right_mem_uIcc R),
      ← intervalIntegral.integral_add_adjacent_intervals
        (vertical _ left_mem_uIcc L) (vertical _ left_mem_uIcc R),smul_add,smul_add]
    linear_combination p + q
  exact side z.im w.im subset_rfl m

theorem theorem_B_32 (u : Chapter00.Domain U) (s : SymmetricDomain U)
    (c : ContinuousOn f (Upper U ∪ Axis U)) (d : DifferentiableOn ℂ f (Upper U))
    (e : ∀ z ∈ Axis U, (f z).im = 0) : DifferentiableOn ℂ (SchwarzExtension f) U := by
  have up {z : ℂ} (m : z ∈ U) (h : 0 ≤ z.im) : z ∈ Upper U ∪ Axis U :=
    h.eq_or_lt.elim (fun t => .inr ⟨m,t.symm⟩) (fun t => .inl ⟨m,t⟩)
  refine across_axis u.1 ?_ (theorem_B_32_off_axis u.1 s d)
  unfold SchwarzExtension p213_l40
  apply ContinuousOn.if
  · rintro z ⟨m,h⟩
    have t : z.im = 0 := frontier_lt_subset_eq continuous_im continuous_const h
    rw [conj_eq_iff_im.mpr t,conj_eq_iff_im.mpr (e z ⟨m,t⟩)]
  · refine continuous_conj.comp_continuousOn (c.comp continuous_conj.continuousOn ?_)
    rintro z ⟨m,h⟩
    have t : z.im ≤ 0 := closure_lt_subset_le continuous_im continuous_const h
    exact up (s m) (by simpa using t)
  apply c.mono
  rintro z ⟨m,h⟩
  exact up m (closure_minimal (fun _ t => le_of_not_gt t)
    (isClosed_le continuous_const continuous_im) h)
abbrev SchwarzReflection := @theorem_B_32

section HarmonicReflection

open Filter Metric Function InnerProductSpace

-- Off the axis it suffices to conjugate a local holomorphic function
-- with the given real part. No global harmonic conjugate is needed.
private lemma harmonicReflection {g : ℂ → ℝ} {z : ℂ} (h : HarmonicAt g (conj z)) :
    HarmonicAt (fun w => -g (conj w)) z := by
  obtain ⟨r,positive,inside⟩ := Metric.mem_nhds_iff.mp h.eventually
  have onBall : HarmonicOnNhd g (ball (conj z) r) := fun _ hx => inside hx
  obtain ⟨F,analytic,eq⟩ := onBall.exists_analyticOnNhd_ball_re_eq
  let V := (conj : ℂ → ℂ) ⁻¹' ball (conj z) r
  have op : IsOpen V := isOpen_ball.preimage continuous_conj
  have mem : z ∈ V := mem_ball_self positive
  have reflected : DifferentiableOn ℂ (conj ∘ F ∘ conj) V := by
    intro x hx
    have d : DifferentiableAt ℂ (conj ∘ F ∘ conj) x := by
      simpa using (analytic _ hx).differentiableAt.hasDerivAt.conj_conj.differentiableAt
    exact d.differentiableWithinAt
  have same : g ∘ conj =ᶠ[𝓝 z] fun w => ((conj ∘ F ∘ conj) w).re := by
    filter_upwards [op.mem_nhds mem] with w hw
    simp only [comp_apply,conj_re]
    exact (eq hw).symm
  exact ((harmonicAt_congr_nhds same).mpr ((reflected.analyticOnNhd op) z mem).harmonicAt_re).neg

private lemma harmonicAgreement {V : Set ℂ} (op : IsOpen V) (convex : Convex ℝ V)
    (bounded : Bornology.IsBounded V) {u v : ℂ → ℝ}
    (a : HarmonicOnNhd u V) (b : HarmonicOnNhd v V)
    (c : ContinuousOn u (closure V)) (d : ContinuousOn v (closure V))
    (e : EqOn u v (frontier V)) : EqOn u v V := by
  intro x hx
  have domain : Chapter00.Domain V := ⟨op,convex.isConnected ⟨x,hx⟩⟩
  obtain ⟨⟨p,hp,maximal⟩,⟨q,hq,minimal⟩⟩ :=
    theorem_B_11_iv domain bounded (a.sub b) (c.sub d)
  have high := maximal (subset_closure hx)
  have low := minimal (subset_closure hx)
  simp only [Pi.sub_apply,e hp,e hq,sub_self] at high low
  exact sub_eq_zero.mp (le_antisymm high low)

private lemma continuousOdd (s : SymmetricDomain U) {u : ℂ → ℝ}
    (c : ContinuousOn u (Upper U ∪ Axis U)) (e : ∀ z ∈ Axis U, u z = 0) :
    ContinuousOn (OddExtension u) U := by
  have up {z : ℂ} (m : z ∈ U) (h : 0 ≤ z.im) : z ∈ Upper U ∪ Axis U :=
    h.eq_or_lt.elim (fun t => .inr ⟨m,t.symm⟩) (fun t => .inl ⟨m,t⟩)
  unfold OddExtension p214_l06
  apply ContinuousOn.if
  · rintro z ⟨m,h⟩
    have t : z.im = 0 := frontier_lt_subset_eq continuous_im continuous_const h
    rw [conj_eq_iff_im.mpr t,e z ⟨m,t⟩,neg_zero]
  · apply ContinuousOn.neg
    refine c.comp continuous_conj.continuousOn ?_
    rintro z ⟨m,h⟩
    have t : z.im ≤ 0 := closure_lt_subset_le continuous_im continuous_const h
    exact up (s m) (by simpa using t)
  apply c.mono
  rintro z ⟨m,h⟩
  exact up m (closure_minimal (fun _ t => le_of_not_gt t)
    (isClosed_le continuous_const continuous_im) h)

theorem theorem_B_33 (domain : Chapter00.Domain U) (s : SymmetricDomain U)
    {u : ℂ → ℝ} (c : ContinuousOn u (Upper U ∪ Axis U)) (h : HarmonicOnNhd u (Upper U))
    (e : ∀ z ∈ Axis U, u z = 0) : HarmonicOnNhd (OddExtension u) U := by
  let g := OddExtension u
  have cg := continuousOdd s c e
  have upper (z : ℂ) (m : z ∈ U) (pos : 0 < z.im) : HarmonicAt g z := by
    have same : g =ᶠ[𝓝 z] u := by
      filter_upwards [continuous_im.continuousAt.eventually (lt_mem_nhds pos)] with w hw
      exact if_neg (not_lt.mpr hw.le)
    exact (harmonicAt_congr_nhds same).mpr (h z ⟨m,pos⟩)
  have odd (z : ℂ) (m : z ∈ U) : -g (conj z) = g z := by
    rcases lt_trichotomy z.im 0 with neg | axis | pos
    · simp [g,OddExtension,p214_l06,neg,not_lt.mpr neg.le]
    · simp [g,OddExtension,p214_l06,axis,conj_eq_iff_im.mpr axis,e z ⟨m,axis⟩]
    · simp [g,OddExtension,p214_l06,pos,not_lt.mpr pos.le]
  intro a ha
  rcases lt_trichotomy a.im 0 with neg | axis | pos
  · have same : (fun z => -g (conj z)) =ᶠ[𝓝 a] g := by
      filter_upwards [domain.1.mem_nhds ha] with z hz using odd z hz
    exact (harmonicAt_congr_nhds same).mp (harmonicReflection (upper _ (s ha) (by simpa)))
  · -- On a disc centered on the axis solve the continuous Dirichlet
    -- problem. Uniqueness first gives odd symmetry of the solution,
    -- then equality with the given function on the upper half-disc.
    obtain ⟨r,hr,sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (domain.1.mem_nhds ha)
    let v := Chapter02.discPoisson a r g
    obtain ⟨hv,cv,trace⟩ := (Chapter02.exercise_2_4_6 hr
      (cg.mono (sphere_subset_closedBall.trans sub))).1
    have distEq (z : ℂ) : dist (conj z) a = dist z a := by
      rw [dist_eq_norm,dist_eq_norm,← show conj (z-a) = conj z - a by
        rw [map_sub,conj_eq_iff_im.mpr axis],norm_conj]
    have within : MapsTo conj (ball a r) (ball a r) := by
      intro z hz; rw [mem_ball,distEq]; exact hz
    have reflect : EqOn (fun z => -v (conj z)) v (ball a r) := by
      refine harmonicAgreement isOpen_ball (convex_ball _ _) isBounded_ball
        (fun z hz => harmonicReflection (hv _ (within hz))) hv
        (cv.comp continuous_conj.continuousOn (within.closure continuous_conj)).neg cv ?_
      intro z hz
      have other : conj z ∈ frontier (ball a r) := by
        rw [frontier_ball _ hr.ne'] at hz ⊢
        rw [mem_sphere,distEq]; exact hz
      have mem := frontier_subset_closure hz
      rw [closure_ball _ hr.ne'] at mem
      exact (congrArg Neg.neg (trace other)).trans ((odd _ (sub mem)).trans (trace hz).symm)
    let H := ball a r ∩ {z : ℂ | 0 < z.im}
    have op : IsOpen H := isOpen_ball.inter (isOpen_lt continuous_const continuous_im)
    have half : H ⊆ ball a r := inter_subset_left
    have closed : closure H ⊆ U := by
      apply (closure_mono half).trans
      rwa [closure_ball _ hr.ne']
    have agree : EqOn g v H := by
      refine harmonicAgreement op ((convex_ball _ _).inter (convex_halfSpace_im_gt _))
        (isBounded_ball.subset half)
        (fun z hz => upper _ (sub (ball_subset_closedBall hz.1)) hz.2) (hv.mono half)
        (cg.mono closed) (cv.mono (closure_mono half)) ?_
      intro z hz
      by_cases here : z ∈ ball a r
      · have nonneg : 0 ≤ z.im :=
          closure_lt_subset_le continuous_const continuous_im
            (closure_mono (show H ⊆ {w : ℂ | 0 < w.im} from inter_subset_right) hz.1)
        have zero : z.im = 0 := nonneg.eq_or_lt.resolve_right
          (fun hpos => hz.2 (op.interior_eq.symm ▸ (show z ∈ H from ⟨here,hpos⟩))) |>.symm
        have fix : -v (conj z) = v z := reflect here
        have val := odd z (closed hz.1)
        rw [conj_eq_iff_im.mpr zero] at fix val
        change g z = v z
        linarith
      · exact (trace (show z ∈ frontier (ball a r) from
          ⟨closure_mono half hz.1,fun hi => here (interior_subset hi)⟩)).symm
    have same : g =ᶠ[𝓝 a] v := by
      filter_upwards [ball_mem_nhds a hr] with z hz
      have val := odd z (sub (ball_subset_closedBall hz))
      have fix : -v (conj z) = v z := reflect hz
      rcases lt_trichotomy z.im 0 with below | onAxis | above
      · rw [← val,← fix,agree (show conj z ∈ H from ⟨within hz,by simpa⟩)]
      · rw [conj_eq_iff_im.mpr onAxis] at fix val
        linarith
      · exact agree ⟨hz,above⟩
    exact (harmonicAt_congr_nhds same).mpr (hv a (mem_ball_self hr))
  · exact upper _ ha pos

abbrev HarmonicSchwarzReflection := @theorem_B_33

end HarmonicReflection

end Lebl.TastyBitsOfSeveralComplexVariables.AppendixB
