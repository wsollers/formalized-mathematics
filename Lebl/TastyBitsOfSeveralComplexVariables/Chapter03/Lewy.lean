import Lebl.TastyBitsOfSeveralComplexVariables.Chapter03.Contact
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter03
open Complex Set Filter Metric Chapter01 Chapter02
open scoped Topology ContDiff
variable {n : ℕ} {M K : Set (Space n)} {p : Space n} {r : Space n → ℝ}

def filled (K : Set (Space n)) (x : Space n) :=
  x ∈ K ∨ ∃ (D : Set ℂ) (a : ℂ) (L : ℂ → Space n),
    Bornology.IsBounded D ∧ a ∈ closure D ∧ Differentiable ℂ L ∧ L a = x ∧
      MapsTo L (frontier D) K

-- Translate a single curved disc. The parameter sublevel sets can change
-- topology; their frontiers still map into the same approximation patch.
theorem p127_l11 (h : DefiningFunction ∞ M p r)
    (pos : ∃ v ∈ ComplexTangent r p, 0 < (ComplexHessian r p v v).re)
    (k : K ∈ 𝓝[M] p) :
    ∀ᶠ x in 𝓝 p, (x ∈ M → x ∈ K) ∧ ContinuousAt r x ∧ (r x ≤ 0 → filled K x) := by
  obtain ⟨v,hv,l⟩ := pos
  obtain ⟨L,d,e,z⟩ := p126_l38 h hv l
  obtain ⟨_,V,w,o,c,q⟩ := h
  have kk : ∀ᶠ x in 𝓝 p, x ∈ M → x ∈ K := eventually_nhdsWithin_iff.mp k
  let G (x : Space n) (a : ℂ) := L a + (x-p)
  have ct : Continuous (fun y : Space n × ℂ => G y.1 y.2) := by
    have := d.continuous; unfold G; fun_prop
  have t : Tendsto (fun y : Space n × ℂ => G y.1 y.2) (𝓝 (p,0)) (𝓝 p) := by
    simpa [G,e] using ct.tendsto (p,0)
  obtain ⟨s,hs,m⟩ := Metric.mem_nhds_iff.mp (t.eventually
    ((show ∀ᶠ x in 𝓝 p, x ∈ V from w).and kk))
  obtain ⟨a,ha,b⟩ := Metric.mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp z)
  let R := min a s/2
  have hr : 0 < R := by unfold R; positivity
  have rs : R < s := by unfold R; linarith [min_le_right a s]
  have ra : R < a := by unfold R; linarith [min_le_left a s]
  have near (x) (hx : x ∈ ball p s) (y) (hy : y ∈ closedBall (0:ℂ) R) :
      G x y ∈ V ∧ (G x y ∈ M → G x y ∈ K) :=
    m (show (x,y) ∈ ball (p,0) s by
      rw [mem_ball,Prod.dist_eq]; exact max_lt (mem_ball.mp hx) ((mem_closedBall.mp hy).trans_lt rs))
  have rim : ∀ᶠ x in 𝓝 p, ∀ y ∈ sphere (0:ℂ) R, 0 < r (G x y) := by
    apply (isCompact_sphere _ _).eventually_forall_of_forall_eventually
    intro y hy
    have h₁ := (near p (mem_ball_self hs) y (sphere_subset_closedBall hy)).1
    have h₂ : 0 < r (G p y) := by
      simp only [G,sub_self,add_zero]
      exact b (mem_ball.mpr ((mem_sphere.mp hy).trans_lt ra)) (by
        intro q; simp [mem_singleton_iff.mp q,mem_sphere,hr.ne] at hy)
    exact ((c.continuousOn.continuousAt (o.mem_nhds h₁)).comp (x := (p,y)) (f := fun q : Space n × ℂ => G q.1 q.2) ct.continuousAt).eventually
      (lt_mem_nhds h₂)
  filter_upwards [kk,w,rim,ball_mem_nhds p hs] with x kx xv rx hx
  refine ⟨kx,c.continuousOn.continuousAt (o.mem_nhds xv),fun le => ?_⟩
  rcases le.eq_or_lt with eq|lt
  · exact Or.inl (kx ((q _ xv).2.mpr eq))
  let D := ball (0:ℂ) R
  let S := D ∩ {y | r (G x y) < 0}
  have dx : Differentiable ℂ (G x) := d.add (differentiable_const _)
  have gx : G x 0 = x := by simp [G,e,add_comm]
  have sub : MapsTo (G x) (closure D) V := fun y hy =>
    (near x hx y (closure_ball_subset_closedBall hy)).1
  have fr : frontier S ⊆ D ∩ {y | r (G x y) = 0} := by
    apply p127_l18 isOpen_ball (r := r ∘ G x) (c.continuousOn.comp dx.continuous.continuousOn sub)
    rw [show frontier D = sphere (0:ℂ) R from frontier_ball _ hr.ne']
    exact rx
  refine Or.inr ⟨S,0,G x,isBounded_ball.subset inter_subset_left,
    subset_closure ⟨mem_ball_self hr,by simpa [gx]⟩,dx,gx,?_⟩
  intro y hy
  obtain ⟨dy,ry⟩ := fr hy
  have ny := near x hx y (ball_subset_closedBall dy)
  exact ny.2 ((q _ ny.1).2.mpr ry)
abbrev FixedPatchFilling := @p127_l11

theorem p126_l25 (h : DefiningFunction ∞ M p r) :
    DefiningFunction ∞ M p (fun y => -r y) ∧
    ((∃ v ∈ ComplexTangent r p, (ComplexHessian r p v v).re < 0) ↔
      ∃ v ∈ ComplexTangent (fun y => -r y) p,
        0 < (ComplexHessian (fun y => -r y) p v v).re) := by
  obtain ⟨hp,V,w,o,c,q⟩ := h
  refine ⟨⟨hp,V,w,o,c.neg,fun y hy => ?_⟩,?_⟩
  · simpa [fderiv_fun_neg] using q y hy
  · have neg : fderiv ℝ (fun y => -r y) = -fderiv ℝ r := by funext; exact fderiv_neg
    apply exists_congr
    intro v
    simp [ComplexTangent,p064_l110,TangentKernel,definition_2_2_3,ComplexHessian,p068_l03,p058_l58,neg,fderiv_neg]
    intro _ _
    constructor <;> intro a <;> linarith
abbrev ReverseLeviSide := @p126_l25

-- These transfers assume approximation of the particular data on K,
-- not an extension or a solution of a boundary value problem.
theorem p127_l35 (h : DefiningFunction ∞ M p r)
    (pos : ∃ v ∈ ComplexTangent r p, 0 < (ComplexHessian r p v v).re)
    (k : K ∈ 𝓝[M] p) :
    ∃ U, IsOpen U ∧ p ∈ U ∧ ∀ (f : Space n → ℂ) (P : ℕ → Space n → ℂ),
      (∀ j, Differentiable ℂ (P j)) → TendstoUniformlyOn P f atTop K →
      ∃ F, ContinuousOn F {x ∈ U | r x ≤ 0} ∧ DifferentiableOn ℂ F {x ∈ U | r x < 0} ∧
        EqOn F f (M ∩ U) := by
  obtain ⟨U,s,o,m⟩ := _root_.mem_nhds_iff.mp ((p127_l11 h pos k).and (local_data h).2.2.2)
  have a : IsOpen {x ∈ U | r x < 0} := by
    apply isOpen_iff_mem_nhds.mpr
    rintro x ⟨hx,t⟩
    exact inter_mem (o.mem_nhds hx) ((s hx).1.2.1.preimage_mem_nhds (gt_mem_nhds t))
  refine ⟨U,o,m,fun f P d e => ?_⟩
  obtain ⟨F,_,c,g,b⟩ := p127_l32 a (S := {x ∈ U | r x ≤ 0})
    (fun _ h => ⟨h.1,h.2.le⟩) (fun _ hx => (s hx.1).1.2.2 hx.2) d e
  exact ⟨F,c,g,fun _ hx => b ⟨⟨hx.2,((s hx.2).2.mp hx.1).le⟩,(s hx.2).1.1 hx.1⟩⟩
abbrev OneSidedApproximationTransfer := @p127_l35

theorem p127_l38 (h : DefiningFunction ∞ M p r)
    (pos : ∃ v ∈ ComplexTangent r p, 0 < (ComplexHessian r p v v).re)
    (neg : ∃ v ∈ ComplexTangent r p, (ComplexHessian r p v v).re < 0)
    (k : K ∈ 𝓝[M] p) :
    ∃ U, IsOpen U ∧ p ∈ U ∧ ∀ (f : Space n → ℂ) (P : ℕ → Space n → ℂ),
      (∀ j, Differentiable ℂ (P j)) → TendstoUniformlyOn P f atTop K →
      ∃ F, DifferentiableOn ℂ F U ∧ EqOn F f (M ∩ U) := by
  obtain ⟨a,b⟩ := p126_l25 h
  obtain ⟨U,s,o,m⟩ := _root_.mem_nhds_iff.mp ((p127_l11 h pos k).and (p127_l11 a (b.mp neg) k))
  have fill (x) (hx : x ∈ U) : filled K x := by
    rcases le_total (r x) 0 with t|t
    · exact (s hx).1.2.2 t
    exact (s hx).2.2.2 (neg_nonpos.mpr t)
  refine ⟨U,o,m,fun f P d e => ?_⟩
  obtain ⟨F,_,_,g,q⟩ := p127_l32 o Subset.rfl fill d e
  exact ⟨F,g,fun _ hx => q ⟨hx.2,(s hx.2).1.1 hx.1⟩⟩
abbrev TwoSidedApproximationTransfer := @p127_l38

theorem exercise_3_4_5_transfer (h : DefiningFunction ∞ M p r)
    (pos : ∃ v ∈ ComplexTangent r p, 0 < (ComplexHessian r p v v).re)
    (neg : ∃ v ∈ ComplexTangent r p, (ComplexHessian r p v v).re < 0)
    (k : K ∈ 𝓝[M] p) {f : Space n → ℂ} {P : ℕ → Space n → ℂ}
    (d : ∀ j, Differentiable ℂ (P j)) (e : TendstoUniformlyOn P f atTop K) :
    ∃ U ∈ 𝓝 p, RegularOnSubset ω (M ∩ U) f := by
  obtain ⟨U,o,m,t⟩ := p127_l38 h pos neg k
  obtain ⟨F,g,q⟩ := t f P d e
  exact ⟨U,o.mem_nhds m,fun x hx => ⟨F,⟨U,o.mem_nhds hx.2,o,fun y hy =>
    (p106_l38_real o g y hy).contDiffAt.contDiffWithinAt⟩,Eventually.of_forall fun _ h => q h⟩⟩
abbrev MixedSignAnalyticTrace := @exercise_3_4_5_transfer

-- The analytic radial field is nontrivial but degenerates at the origin.
theorem p129_l19_counterexample :
    ∃ (X : ℝ × ℝ → ℝ × ℝ) (ψ : ℝ × ℝ → ℝ),
      AnalyticOnNhd ℝ X univ ∧ AnalyticOnNhd ℝ ψ univ ∧
      ContDiff ℝ ∞ X ∧ ContDiff ℝ ∞ ψ ∧ (∃ p, X p ≠ 0) ∧
      ¬ ∃ f : ℝ × ℝ → ℝ, ∀ᶠ p in 𝓝 (0:ℝ × ℝ),
        DifferentiableAt ℝ f p ∧ fderiv ℝ f p (X p) = ψ p := by
  refine ⟨id,fun _ => 1,fun _ _ => analyticAt_id,fun _ _ => analyticAt_const,
    contDiff_id,contDiff_const,⟨(1,0),by simp⟩,?_⟩
  rintro ⟨f,h⟩
  simpa using h.self_of_nhds.2
abbrev SingularRadialFieldObstruction := p129_l19_counterexample

-- Remark 3.4.3. At every stationary point both sides vanish.
-- Along each horizontal characteristic approaching the stationary
-- line, however, the equation would force the derivative to be 1/x.
theorem p129_l21_counterexample :
    ∃ (X : ℝ × ℝ → ℝ × ℝ) (ψ : ℝ × ℝ → ℝ),
      ContDiff ℝ ∞ X ∧ ContDiff ℝ ∞ ψ ∧
      (∀ p, X p = 0 ↔ p.1 = 0) ∧ (∀ p, ψ p = 0 ↔ X p = 0) ∧
      ∀ y : ℝ, ¬ ∃ f : ℝ × ℝ → ℂ, ∀ᶠ p in 𝓝 ((0:ℝ),y),
        DifferentiableAt ℝ f p ∧ fderiv ℝ f p (X p) = (ψ p : ℂ) := by
  refine ⟨fun p => (p.1^2,0), Prod.fst, by fun_prop, by fun_prop,
    fun p => by simp, fun p => by simp, ?_⟩
  rintro y ⟨f,solution⟩
  let line (x : ℝ) := (x,y)
  let u (x : ℝ) := (f (line x)).re
  have velocity (x : ℝ) : HasDerivAt line (1,0) x :=
    (hasDerivAt_id x).prodMk (hasDerivAt_const x y)
  have trace : ∀ᶠ x in 𝓝 (0:ℝ), ContinuousAt u x ∧
      (0 < x → HasDerivAt u x⁻¹ x) := by
    filter_upwards [(velocity 0).continuousAt.tendsto.eventually solution] with x hx
    have along : HasDerivAt u ((fderiv ℝ f (line x) (1,0)).re) x :=
      reCLM.hasFDerivAt.comp_hasDerivAt x (hx.1.hasFDerivAt.comp_hasDerivAt x (velocity x))
    refine ⟨along.continuousAt, fun pos => ?_⟩
    have force : fderiv ℝ f (line x) (x^2,0) = (x : ℂ) := hx.2
    have scaled : x^2 * (fderiv ℝ f (line x) (1,0)).re = x := by
      rw [show ((x^2,0) : ℝ × ℝ) = x^2 • ((1,0) : ℝ × ℝ) by simp, map_smul] at force
      simpa only [Complex.smul_re, smul_eq_mul, Complex.ofReal_re] using congrArg Complex.re force
    have reciprocal : (fderiv ℝ f (line x) (1,0)).re = x⁻¹ := by
      apply mul_left_cancel₀ (pow_ne_zero 2 pos.ne')
      rw [scaled]
      field_simp
    rwa [← reciprocal]
  -- The mean value theorem on [x/2,x] gives an oscillation exceeding
  -- one half no matter how close the interval is to zero.
  have small : ∀ᶠ x in 𝓝 (0:ℝ), |u x - u 0| < 1/4 := by
    simpa only [Real.dist_eq] using (Metric.tendsto_nhds.mp trace.self_of_nhds.1.tendsto
      (1/4) (by norm_num))
  obtain ⟨r,pos,inside⟩ := Metric.mem_nhds_iff.mp (trace.and small)
  let x := r/2
  have xpos : 0 < x := half_pos pos
  have segment (t : ℝ) (ht : t ∈ Icc (x/2) x) : t ∈ ball (0:ℝ) r := by
    rw [mem_ball,Real.dist_eq,sub_zero,abs_of_pos ((half_pos xpos).trans_le ht.1)]
    exact ht.2.trans_lt (half_lt_self pos)
  have regular : ContinuousOn u (Icc (x/2) x) :=
    fun t ht => (inside (segment t ht)).1.1.continuousWithinAt
  have derivative (t) (ht : t ∈ Ioo (x/2) x) : HasDerivAt u t⁻¹ t :=
    (inside (segment t (Ioo_subset_Icc_self ht))).1.2 ((half_pos xpos).trans ht.1)
  obtain ⟨t,ht,slope⟩ := exists_hasDerivAt_eq_slope u (fun t => t⁻¹)
    (half_lt_self xpos) regular derivative
  have tpos := (half_pos xpos).trans ht.1
  have jump : 1/2 < u x - u (x/2) := by
    rw [inv_eq_one_div,div_eq_div_iff tpos.ne' (sub_pos.mpr (half_lt_self xpos)).ne'] at slope
    apply lt_of_mul_lt_mul_left _ tpos.le
    linarith [ht.2]
  have upper := (abs_lt.mp (inside (segment x (right_mem_Icc.mpr (half_lt_self xpos).le))).2).2
  have lower := (abs_lt.mp (inside (segment (x/2) (left_mem_Icc.mpr (half_lt_self xpos).le))).2).1
  linarith
abbrev StationaryLineObstruction := p129_l21_counterexample

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter03
