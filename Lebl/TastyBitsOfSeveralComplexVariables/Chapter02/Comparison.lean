import Lebl.TastyBitsOfSeveralComplexVariables.Chapter02.Levi
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter01.RiemannMapping
import Mathlib.Analysis.Complex.Harmonic.MeanValue
import Mathlib.Analysis.Complex.Harmonic.Poisson
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Order.CompleteLattice.Finset

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter02
open Complex InnerProductSpace Metric Set Filter
open scoped Topology ContDiff ComplexConjugate

section Comparison
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  {U V : Set X} {f g : X → EReal}

abbrev definition_2_4_1 (U : Set X) (u : X → ℝ) := HarmonicOnNhd u U
abbrev Harmonic := @definition_2_4_1

theorem p078_l48 {ι : Type*} [Fintype ι] (v : OrthonormalBasis ι ℝ X)
    (u : X → ℝ) (x : X) :
    Laplacian.laplacian u x = ∑ i, p058_l58 u x (v i) (v i) := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis u v]
  simp [iteratedFDeriv_two_apply,p058_l58]
abbrev OrthonormalHessianTrace := @p078_l48

def p078_l30 (U : Set X) (f : X → EReal) :=
  (∀ x ∈ U, f x ≠ ⊤) ∧ UpperSemicontinuousOn f U ∧
    ∀ a r, 0 < r → closedBall a r ⊆ U → ∀ h : X → ℝ,
      ContinuousOn h (closedBall a r) → HarmonicOnNhd h (ball a r) →
      (∀ x ∈ sphere a r, f x ≤ h x) → ∀ x ∈ ball a r, f x ≤ h x
abbrev Subharmonic := @p078_l30

abbrev p078_l49 := @upperSemicontinuousOn_iff_limsup_le
abbrev UpperLimitCriterion := @p078_l49

lemma p078_l30.mono (hf : p078_l30 U f) (s : V ⊆ U) : p078_l30 V f :=
  ⟨fun x hx => hf.1 x (s hx),hf.2.1.mono s,
    fun a r hr h => hf.2.2 a r hr (h.trans s)⟩

theorem exercise_2_4_1 {Y : Type*} [TopologicalSpace Y] {K : Set Y}
    {F : Y → EReal} (hk : IsCompact K) (hne : K.Nonempty)
    (hf : UpperSemicontinuousOn F K) : ∃ a ∈ K, IsMaxOn F K a :=
  hf.exists_isMaxOn hne hk
abbrev CompactUpperMaximum := @exercise_2_4_1

theorem proposition_2_4_7 {ι : Type*} (u : ι → X → EReal)
    (hu : ∀ i, p078_l30 U (u i))
    (b : ∀ x ∈ U, (⨆ i, u i x) ≠ ⊤)
    (c : UpperSemicontinuousOn (fun x => ⨆ i, u i x) U) :
    p078_l30 U (fun x => ⨆ i, u i x) := by
  refine ⟨b,c,fun a r hr s h hc hh e x hx => iSup_le fun i => ?_⟩
  exact (hu i).2.2 a r hr s h hc hh (fun y hy =>
    (le_iSup (fun j => u j y) i).trans (e y hy)) x hx
abbrev UpperEnvelope := @proposition_2_4_7

lemma p078_l30.sup (hf : p078_l30 U f) (hg : p078_l30 U g) :
    p078_l30 U (fun x => f x ⊔ g x) := by
  refine ⟨fun x hx => (sup_lt_iff.mpr ⟨(hf.1 x hx).lt_top,(hg.1 x hx).lt_top⟩).ne,
    hf.2.1.sup hg.2.1,fun a r hr s h hc hh e x hx => sup_le ?_ ?_⟩
  · exact hf.2.2 a r hr s h hc hh (fun y hy => (sup_le_iff.mp (e y hy)).1) x hx
  · exact hg.2.2 a r hr s h hc hh (fun y hy => (sup_le_iff.mp (e y hy)).2) x hx

theorem proposition_2_4_7_finite {ι : Type*} [Finite ι] (u : ι → X → EReal)
    (hu : ∀ i, p078_l30 U (u i)) : p078_l30 U (fun x => ⨆ i, u i x) := by
  classical
  letI := Fintype.ofFinite ι
  have e (s : Finset ι) : p078_l30 U (fun x => ⨆ i ∈ s, u i x) := by
    induction s using Finset.induction_on with
    | empty =>
      rw [show (fun x => ⨆ i ∈ (∅ : Finset ι), u i x) = (fun _ => ⊥) by funext x; simp]
      exact ⟨fun _ _ => bot_ne_top,upperSemicontinuousOn_const,
        fun _ _ _ _ _ _ _ _ _ _ => by simp⟩
    | @insert i s hi ih =>
      simp only [Finset.iSup_insert]
      exact (hu i).sup ih
  simpa using e Finset.univ
abbrev FiniteUpperEnvelope := @proposition_2_4_7_finite

end Comparison

section Plane
variable {U : Set ℂ} {u v : ℂ → ℝ} {a : ℂ} {r : ℝ}

theorem exercise_2_4_2_trace (u : ℂ → ℝ) (z : ℂ) :
    (p066_l90 u z 1 1).re =
      (p058_l58 u z 1 1 + p058_l58 u z I I) / 4 := by
  simpa using p068_l03 u z 1
abbrev MixedDerivativeTrace := exercise_2_4_2_trace

theorem exercise_2_4_2_local (o : IsOpen U) :
    HarmonicOnNhd u U ↔ ∀ z ∈ U, ∃ r > 0, ball z r ⊆ U ∧ ∃ F G : ℂ → ℂ,
      DifferentiableOn ℂ F (ball z r) ∧ DifferentiableOn ℂ G (ball z r) ∧
        ∀ w ∈ ball z r, (F w).re = u w ∧ (G w).im = u w := by
  refine ⟨fun h _ hz => Chapter00.p010_l18 o h hz,?_⟩
  intro h z hz
  obtain ⟨r,hr,_,F,_,d,_,e⟩ := h z hz
  apply (harmonicAt_congr_nhds (f₁ := fun w => (F w).re)
    (f₂ := u) ((eventually_mem_set.mpr (ball_mem_nhds z hr)).mono
      fun w hw => (e w hw).1)).mp
  exact (d.analyticAt (ball_mem_nhds _ hr)).harmonicAt_re
abbrev HarmonicLocalParts := @exercise_2_4_2_local

theorem exercise_2_4_3 (hu : Chapter00.p006_l08 U) (h : HarmonicOnNhd u U)
    {V : Set ℂ} (o : IsOpen V) (s : V ⊆ U) (n : V.Nonempty) (e : EqOn u 0 V) :
    EqOn u 0 U := by
  obtain ⟨x,hx⟩ := n
  have ha : AnalyticOnNhd ℝ u U := fun z hz => (HarmonicAt.analyticAt (h z hz))
  apply ha.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const hu.2.isPreconnected (s hx)
  exact e.eventuallyEq_of_mem (o.mem_nhds hx)
abbrev HarmonicIdentity := @exercise_2_4_3

theorem p079_l25 (h : HarmonicOnNhd u U) : ContDiffOn ℝ ∞ u U :=
  fun z hz => (HarmonicAt.analyticAt (h z hz)).contDiffAt.contDiffWithinAt
abbrev HarmonicSmooth := @p079_l25

theorem p079_l26 (o : IsOpen U) (s : IsSimplyConnected U) (h : HarmonicOnNhd u U) :
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F U ∧ EqOn (fun z => (F z).re) u U := by
  by_cases full : U = univ
  · subst U
    obtain ⟨F,a,e⟩ := h.exists_analyticOnNhd_univ_re_eq
    exact ⟨F,a.differentiableOn,fun z _ => congrFun e z⟩
  obtain ⟨f,g,df,dg,m,n,l,_⟩ := Chapter01.theorem_1_4_2 o s full
  have k : HarmonicOnNhd (u ∘ g) (ball (0:ℂ) 1) := by
    intro z hz
    obtain ⟨r,hr,_,H,_,d,_,e⟩ := (exercise_2_4_2_local o).mp h (g z) (n hz)
    have a := dg.analyticAt (isOpen_ball.mem_nhds hz)
    have b := ball_mem_nhds (g z) hr
    have eq : (fun w => (H (g w)).re) =ᶠ[𝓝 z] u ∘ g :=
      (eventually_mem_set.mpr (a.continuousAt.preimage_mem_nhds b)).mono
        fun _ hw => (e _ hw).1
    exact (harmonicAt_congr_nhds eq).mp (((d.analyticAt b).comp a).harmonicAt_re)
  obtain ⟨F,a,e⟩ := k.exists_analyticOnNhd_ball_re_eq
  refine ⟨F ∘ f,a.differentiableOn.comp df m,fun z hz => ?_⟩
  simpa only [Function.comp_apply,l hz] using e (m hz)
abbrev GlobalHarmonicRealPart := @p079_l26

def p079_l27 (U : Set ℂ) (b u : ℂ → ℝ) :=
  HarmonicOnNhd u U ∧ ContinuousOn u (closure U) ∧ EqOn u b (frontier U)
abbrev DirichletSolution := p079_l27

def p079_l30 (r t : ℝ) :=
  (1 - r^2) / (1 + r^2 - 2*r*Real.cos t) / (2 * Real.pi)
abbrev AngularPoisson := p079_l30

theorem exercise_2_4_4_a (hr : r ∈ Ico (0 : ℝ) 1) (t : ℝ) : 0 < p079_l30 r t := by
  have d : 0 < 1 + r^2 - 2*r*Real.cos t := by
    nlinarith [mul_nonneg hr.1 (sub_nonneg.mpr (Real.cos_le_one t)),
      sq_pos_of_ne_zero (sub_ne_zero.mpr hr.2.ne)]
  exact div_pos (div_pos (by nlinarith [hr.1,hr.2]) d) (by positivity)
abbrev PoissonPositive := @exercise_2_4_4_a

def p079_l43 (b : ℂ → ℝ) (w : ℂ) :=
  if ‖w‖ < 1 then Real.circleAverage (poissonKernel 0 w • b) 0 1 else b w
abbrev PoissonExtension := p079_l43

theorem p080_l50 {f : ℂ → ℂ} (h : DiffContOnCl ℂ f (ball a r)) {w : ℂ}
    (hw : w ∈ ball a r) : Real.circleAverage (poissonKernel a w • f) a r = f w :=
  h.circleAverage_poissonKernel_smul hw
abbrev PoissonReproduces := @p080_l50

theorem p080_l51 {f : ℂ → ℂ} (h : DiffContOnCl ℂ f (ball a r)) {w : ℂ}
    (hw : w ∈ ball a r) :
    Real.circleAverage (poissonKernel a w • (fun z => conj (f z))) a r = conj (f w) := by
  have hr := dist_nonneg.trans_lt (mem_ball.mp hw)
  have c : ContinuousOn (poissonKernel a w) (sphere a r) := by
    intro z hz
    have e : z - a - (w - a) ≠ 0 := by
      rw [sub_sub_sub_cancel_right,sub_ne_zero]
      exact fun t => (mem_ball.mp hw).ne (t ▸ mem_sphere.mp hz)
    unfold poissonKernel
    exact (ContinuousAt.div (by fun_prop) (by fun_prop) (by positivity)).continuousWithinAt
  have b : sphere a r ⊆ closure (ball a r) := by
    rw [closure_ball _ hr.ne']; exact sphere_subset_closedBall
  have j : CircleIntegrable (poissonKernel a w • f) a r :=
    ContinuousOn.circleIntegrable hr.le (c.smul (h.continuousOn.mono b))
  let L := Complex.conjCLE.toContinuousLinearMap
  have e : poissonKernel a w • (fun z => conj (f z)) = L ∘ (poissonKernel a w • f) := by
    funext z
    exact (L.map_smul (poissonKernel a w z) (f z)).symm
  rw [e,L.circleAverage_comp_comm j,p080_l50 h hw]
  rfl
abbrev ConjugatePoissonReproduction := @p080_l51

theorem proposition_2_4_3_i_forward (h : HarmonicOnNhd u U) (hr : 0 < r)
    (s : closedBall a r ⊆ U) : u a = Real.circleAverage u a r := by
  apply Eq.symm
  apply HarmonicOnNhd.circleAverage_eq
  rw [abs_of_pos hr]
  exact h.mono s
abbrev HarmonicCircleMean := @proposition_2_4_3_i_forward

lemma disc_comparison (hr : 0 < r) (c : ContinuousOn u (closedBall a r))
    (d : ContinuousOn v (closedBall a r)) (h : HarmonicOnNhd u (ball a r))
    (k : HarmonicOnNhd v (ball a r)) (e : ∀ z ∈ sphere a r, u z ≤ v z) :
    ∀ z ∈ ball a r, u z ≤ v z := by
  obtain ⟨x,hx,m⟩ := (isCompact_closedBall a r).exists_isMaxOn
    ⟨a,mem_closedBall_self hr.le⟩ (c.sub d)
  have b : (u-v) x ≤ 0 := by
    rcases (mem_closedBall.mp hx).eq_or_lt with ex|lt
    · exact sub_nonpos.mpr (e x (mem_sphere.mpr ex))
    have eq : EqOn (u-v) (fun _ => (u-v) x) (ball a r) := by
      have t : x ∈ ball a r := mem_ball.mpr lt
      exact fun _ hz => Chapter00.theorem_0_1_3 ⟨isOpen_ball,isConnected_ball hr⟩
        (h.sub k) t (.inl ⟨by rintro _ ⟨y,hy,rfl⟩; exact m (ball_subset_closedBall hy),
          fun _ he => he ⟨x,t,rfl⟩⟩) _ hz
    obtain ⟨w,hw⟩ := (NormedSpace.sphere_nonempty (x := a)).mpr hr.le
    have L : (u-v) w = (u-v) x := eq.of_subset_closure (c.sub d) continuousOn_const ball_subset_closedBall
      (by rw [closure_ball _ hr.ne']) (sphere_subset_closedBall hw)
    rw [← L]
    exact sub_nonpos.mpr (e w hw)
  exact fun _ hz => sub_nonpos.mp ((m (ball_subset_closedBall hz)).trans b)

lemma subharmonic_of_harmonic (h : HarmonicOnNhd u U) :
    p078_l30 U (fun z => u z) := by
  refine ⟨fun _ _ => EReal.coe_ne_top _,
    (continuous_coe_real_ereal.comp_continuousOn h.continuousOn).upperSemicontinuousOn,
    fun a r hr s v c d e z hz => EReal.coe_le_coe ?_⟩
  exact disc_comparison hr (h.continuousOn.mono s) c (h.mono (ball_subset_closedBall.trans s))
    d (fun _ hw => EReal.coe_le_coe_iff.mp (e _ hw)) z hz

theorem exercise_2_4_9 {f : ℂ → EReal} (o : IsOpen U) (hf : p078_l30 U f)
    (ha : a ∈ U) : limsup f (𝓝[≠] a) = f a := by
  apply le_antisymm
  · exact (limsup_le_limsup_of_le (show 𝓝[≠] a ≤ 𝓝[U] a by
      rw [o.nhdsWithin_eq ha]; exact nhdsWithin_le_nhds)).trans (hf.2.1.limsup_le a ha)
  · by_contra! h
    obtain ⟨b,hb,eb⟩ := EReal.exists_between_coe_real h
    have t : ∀ᶠ z in 𝓝[≠] a, f z < b := eventually_lt_of_limsup_lt hb
    obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp
      (inter_mem (o.mem_nhds ha) (eventually_nhdsWithin_iff.mp t))
    have s : closedBall a (r/2) ⊆ ball a r := closedBall_subset_ball (by linarith)
    have p : 0 < r / 2 := by linarith
    apply eb.not_ge
    apply hf.2.2 a _ p (s.trans (hs.trans inter_subset_left)) (fun _ => b)
      continuousOn_const (harmonicOnNhd_const b) _ a (mem_ball_self p)
    intro z hz
    apply le_of_lt
    apply (hs (s (sphere_subset_closedBall hz))).2
    rintro (rfl : z = a)
    simpa [p.ne] using mem_sphere.mp hz
abbrev NoIsolatedUpwardJump := @exercise_2_4_9

end Plane
end Lebl.TastyBitsOfSeveralComplexVariables.Chapter02
