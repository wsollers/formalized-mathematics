import Lebl.TastyBitsOfSeveralComplexVariables.Chapter06.Hypervarieties
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter03.Polarization
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter03.Retractions

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
open Filter Set Metric Chapter01 Chapter03 Complex
open scoped Topology ComplexConjugate ContDiff
variable {n : ℕ} {U V X : Set (Space n)} {r : Space n × Space n → ℂ}
  {q z : Space n}

theorem example_6_8_2 (θ : ℝ) (z : ℂ) :
    (0 : ℂ).im = ‖exp (θ*I)*z‖ ^ 2 - ‖z‖ ^ 2 ∧
    (0 : ℂ).im ≠ ‖(1 : ℂ)‖ ^ 2 - ‖(0 : ℂ)‖ ^ 2 := by simp
abbrev NullLinesButNotPlane := example_6_8_2

theorem example_6_8_2_envelope {X : Set (Space 3)} (h : Subvariety univ X)
    (lines : ∀ (θ : ℝ) (z : ℂ), (![exp (θ*I)*z,z,0] : Space 3) ∈ X) :
    ∀ x y : ℂ, (![x,y,0] : Space 3) ∈ X := by
  have phase (z t : ℂ) : (![exp (t*I)*z,z,0] : Space 3) ∈ X := by
    let L (w : ℂ) : Space 3 := ![exp (w*I)*z,z,0]
    have d : Differentiable ℂ L := differentiable_pi.mpr fun j => by
      fin_cases j <;> simp [L] <;> fun_prop
    obtain ⟨V,F,o,b,D,e⟩ := h.2.2 (L 0) trivial
    obtain ⟨r,rp,s⟩ := Metric.mem_nhds_iff.mp (d.continuous.continuousAt.preimage_mem_nhds
      (o.mem_nhds b))
    refine exercise_6_5_5 ⟨isOpen_univ,isConnected_univ⟩ d.differentiableOn
      (mapsTo_univ _ _) h isOpen_ball ⟨0,mem_ball_self rp⟩ (subset_univ _) ?_ (mem_univ t)
    intro x hx
    refine (e _ (s hx)).mpr fun f m => ?_
    have p : ((0:ℝ):ℂ) ∈ ball 0 r := by simpa using (mem_ball_self rp : (0:ℂ) ∈ ball 0 r)
    refine real_test ⟨isOpen_ball,isConnected_ball rp⟩
      ((D _ m).comp d.differentiableOn s) (differentiableOn_const 0) p ?_ hx
    filter_upwards [continuous_ofReal.continuousAt.preimage_mem_nhds
      (isOpen_ball.mem_nhds p)] with a ha using (e _ (s ha)).mp (lines a z) f m
  have fill {g : ℂ → Space 3} (d : Differentiable ℂ g)
      (m : ∀ z : ℂ, z ≠ 0 → g z ∈ X) : ∀ z, g z ∈ X :=
    fun z => exercise_6_5_5 ⟨isOpen_univ,isConnected_univ⟩ d.differentiableOn
      (mapsTo_univ _ _) h isClosed_singleton.isOpen_compl
      ⟨1,show (1:ℂ) ≠ 0 from one_ne_zero⟩ (subset_univ _) (fun _ b => m _ b) (mem_univ z)
  intro x y
  refine fill (g := fun t => ![x,t,0]) (differentiable_pi.mpr fun i => by
    fin_cases i <;> simp <;> fun_prop) (fun z nz => ?_) y
  refine fill (g := fun t => ![t,z,0]) (differentiable_pi.mpr fun i => by
    fin_cases i <;> simp <;> fun_prop) (fun w nw => ?_) x
  simpa only [div_mul_cancel₀ _ I_ne_zero,exp_log (div_ne_zero nw nz),div_mul_cancel₀ _ nz]
    using phase z (log (w/z)/I)
abbrev NullLineAnalyticEnvelope := @example_6_8_2_envelope

def p198_l20 (U M : Set (Space n)) (ρ : Space n → ℝ) :=
  Chapter00.Domain U ∧ AnalyticOnNhd ℝ ρ U ∧ M = {x ∈ U | ρ x = 0} ∧
    ∀ x ∈ M, fderiv ℝ ρ x ≠ 0
abbrev RealAnalyticDefiner := @p198_l20

def p198_l25 (U : Set (Space n)) := bar ⁻¹' U
abbrev ReflectedDomain := @p198_l25

def p198_l29 (U : Set (Space n)) (r : Space n × Space n → ℂ) :=
  {x ∈ U ×ˢ p198_l25 U | r x = 0}
abbrev PolarizedZeros := @p198_l29

def p198_l35 (U : Set (Space n)) (r : Space n × Space n → ℂ) (q : Space n) :=
  {z ∈ U | r (z,bar q) = 0}
abbrev SegreFiber := @p198_l35

private lemma double_bar {k : ℕ} (x : Space k) : bar (bar x) = x := by
  funext j; simp [bar]

lemma reflect_mem (t : z ∈ U) : bar z ∈ p198_l25 U := by
  change bar (bar z) ∈ U; simpa [double_bar] using t

lemma reflected_domain (u : Chapter00.Domain U) : Chapter00.Domain (p198_l25 U) := by
  have c : Continuous (@bar n) := (conjugation n).continuous
  refine ⟨u.1.preimage c,?_⟩
  have e : p198_l25 U = bar '' U := by
    ext x
    exact ⟨fun h => ⟨bar x,h,double_bar x⟩,by rintro ⟨z,m,rfl⟩; exact reflect_mem m⟩
  rw [e]; exact u.2.image _ c.continuousOn

theorem p199_l05_vanishing {M : Set (Space n)} {ρ : Space n → ℝ}
    (h : p198_l20 U M ρ) (m : q ∈ M)
    (a : AnalyticOnNhd ℂ r (U ×ˢ p198_l25 U))
    (e : ∀ x ∈ U, r (x,bar x) = ρ x)
    (c : IsConnected (p198_l29 U r)) (nz : ∀ x ∈ p198_l29 U r, fderiv ℂ r x ≠ 0)
    {g : Space n × Space n → ℂ} (b : AnalyticOnNhd ℂ g (U ×ˢ p198_l25 U))
    (z : ∀ x ∈ M, g (x,bar x) = 0) : EqOn g 0 (p198_l29 U r) := by
  obtain ⟨u,d,eq,ne⟩ := h
  have y : q ∈ U ∧ ρ q = 0 := by rw [eq] at m; exact m
  have o := u.1.prod (reflected_domain u).1
  have mq : p106_l42 q ∈ U ×ˢ p198_l25 U := ⟨y.1,reflect_mem y.1⟩
  have real : Chapter02.DefiningFunction ω M q ρ := by
    have cr : ContDiffAt ℝ ω ρ q := (d q y.1).contDiffAt
    obtain ⟨V,s,w,t⟩ := _root_.mem_nhds_iff.mp ((u.1.eventually_mem y.1).and
      ((cr.continuousAt_fderiv (by simp)).eventually_ne (ne q m)))
    exact ⟨m,V,w.mem_nhds t,w,fun x l => (d x (s l).1).contDiffAt.contDiffWithinAt,
      fun x l => ⟨(s l).2,by rw [eq]; exact and_iff_right (s l).1⟩⟩
  have first := proposition_3_2_8_unique real (a _ mq)
    ((u.1.eventually_mem y.1).mono fun _ t => e _ t) (b _ mq) (Eventually.of_forall z)
  let H := interior {x | r x = 0 → g x = 0}
  let A := p198_l29 U r
  have seed : (A ∩ H).Nonempty :=
    ⟨p106_l42 q,⟨mq,by change r (q,bar q) = 0; rw [e _ y.1,y.2,ofReal_zero]⟩,
      mem_interior_iff_mem_nhds.mpr first⟩
  suffices closure (A ∩ H) ∩ A ⊆ H by
    intro x hx
    apply show x ∈ H → g x = 0 from fun t => interior_subset t hx.2
    by_contra bad
    have cover : A ⊆ H ∪ (closure (A ∩ H))ᶜ :=
      fun y h => or_iff_not_imp_left.mpr fun m i => m (this ⟨i,h⟩)
    obtain ⟨y,v,w,t⟩ := c.isPreconnected _ _ isOpen_interior isClosed_closure.isOpen_compl
      cover seed ⟨x,hx,fun i => bad (this ⟨i,hx⟩)⟩
    exact t (subset_closure ⟨v,w⟩)
  rintro x ⟨hx,tx⟩
  have l : (fderiv ℂ r x).toLinearMap ≠ 0 :=
    fun i => nz x tx (ContinuousLinearMap.ext fun v => DFunLike.congr_fun i v)
  obtain ⟨v,hv⟩ := LinearMap.surjective l 1
  obtain ⟨T,at',fix,onLevel,unique⟩ := retract_level (a _ tx.1) tx.2 (u := v) hv
  have t : Tendsto T (𝓝 x) (𝓝 x) := by simpa [fix] using at'.continuousAt.tendsto
  obtain ⟨s,sp,j⟩ := Metric.mem_nhds_iff.mp (at'.eventually_analyticAt.and
    ((t.eventually (o.eventually_mem tx.1)).and (onLevel.and unique)))
  have dg : DifferentiableOn ℂ (g ∘ T) (ball x s) :=
    b.differentiableOn.comp (fun _ i => (j i).1.differentiableAt.differentiableWithinAt)
      fun _ i => (j i).2.1
  obtain ⟨p,k,mp,i⟩ := mem_closure_iff_nhds.mp hx _ (ball_mem_nhds x sp)
  have zz : EqOn (g ∘ T) 0 (ball x s) := by
    refine Chapter03.extend_germ ⟨isOpen_ball,isConnected_ball sp⟩ dg
      (differentiableOn_const 0) k ?_
    have tp := (j k).2.2.2 mp.2 p ⟨0,by simp⟩
    have cont : Tendsto T (𝓝 p) (𝓝 p) := by simpa [tp] using (j k).1.continuousAt.tendsto
    filter_upwards [isOpen_ball.mem_nhds k,cont (mem_interior_iff_mem_nhds.mp i)] with w t u
    exact u (j t).2.2.1.1
  refine mem_interior_iff_mem_nhds.mpr ?_
  filter_upwards [ball_mem_nhds x sp] with w t
  intro rw'
  have f := (j t).2.2.2 rw' w ⟨0,by simp⟩
  simpa [f] using zz t
abbrev VanishingOnConnectedPolarization := @p199_l05_vanishing

theorem p199_l05 {M : Set (Space n)} {ρ σ : Space n → ℝ} {s : Space n × Space n → ℂ}
    (h : p198_l20 U M ρ) (k : p198_l20 U M σ) (m : q ∈ M)
    (a : AnalyticOnNhd ℂ r (U ×ˢ p198_l25 U)) (b : AnalyticOnNhd ℂ s (U ×ˢ p198_l25 U))
    (e : ∀ x ∈ U, r (x,bar x) = ρ x) (f : ∀ x ∈ U, s (x,bar x) = σ x)
    (c : IsConnected (p198_l29 U r)) (l : IsConnected (p198_l29 U s))
    (nz : ∀ x ∈ p198_l29 U r, fderiv ℂ r x ≠ 0)
    (ns : ∀ x ∈ p198_l29 U s, fderiv ℂ s x ≠ 0) : p198_l29 U r = p198_l29 U s := by
  have i := p199_l05_vanishing h m a e c nz b (fun x t => by
    rw [k.2.2.1] at t
    rw [f _ t.1,t.2,ofReal_zero])
  have j := p199_l05_vanishing k m b f l ns a (fun x t => by
    rw [h.2.2.1] at t
    rw [e _ t.1,t.2,ofReal_zero])
  exact subset_antisymm (fun _ t => ⟨t.1,i t⟩) (fun _ t => ⟨t.1,j t⟩)
abbrev PolarizedLevelIndependentOfDefiner := @p199_l05

theorem p199_l07 (u : IsOpen U) (d : DifferentiableOn ℂ r (U ×ˢ p198_l25 U))
    (a : q ∈ U) : Subvariety U (p198_l35 U r q) ∧
      (q ∈ p198_l35 U r q ↔ r (q,bar q) = 0) := by
  exact ⟨single_eqn u (fun _ h => h.1) (fun x => r (x,bar q))
    (d.comp (differentiableOn_id.prodMk (differentiableOn_const _))
      fun _ m => ⟨m,reflect_mem a⟩) (fun _ m => and_iff_right m),and_iff_right a⟩
abbrev SegreIsAnalytic := @p199_l07

theorem p199_l10 {U M : Set (Space (n+1))} {ρ : Space (n+1) → ℝ}
    {r : Space (n+1) × Space (n+1) → ℂ} {p : Space (n+1)}
    (h : p198_l20 U M ρ) (m : p ∈ M) (a : AnalyticOnNhd ℂ r (U ×ˢ p198_l25 U))
    (e : ∀ x ∈ U, r (x,bar x) = ρ x) :
    ∃ V, Chapter00.Domain V ∧ p ∈ V ∧ V ⊆ U ∧ ∀ q ∈ V, ComplexSubmanifold (p198_l35 V r q) n := by
  obtain ⟨u,d,eq,nz⟩ := h
  have y : p ∈ U ∧ ρ p = 0 := by rw [eq] at m; exact m
  have ar := a (p106_l42 p) ⟨y.1,reflect_mem y.1⟩
  obtain ⟨v,ne⟩ : ∃ v, fderiv ℝ ρ p v ≠ 0 := by
    by_contra! bad
    exact nz p m (ContinuousLinearMap.ext bad)
  have nonzero : fderiv ℂ r (p106_l42 p) (v,0) ≠ 0 := by
    intro z
    have t := (p108_l03 ar.differentiableAt v).2
    have i : r ∘ p106_l42 =ᶠ[𝓝 p] ofRealCLM ∘ ρ := (u.1.eventually_mem y.1).mono fun _ l => e _ l
    rw [i.fderiv_eq,fderiv_comp _ ofRealCLM.differentiableAt (d p y.1).differentiableAt,
      ContinuousLinearMap.fderiv,z,div_eq_zero_iff] at t
    exact ne (by simpa using congrArg Complex.re (t.resolve_right (by norm_num)))
  have c : Continuous (fun x : Space (n+1) × Space (n+1) => (x.1,bar x.2)) :=
    continuous_fst.prodMk ((conjugation _).continuous.comp continuous_snd)
  have t := (ar.fderiv.continuousAt.clm_apply continuousAt_const).eventually_ne nonzero
  obtain ⟨s,sp,b⟩ := Metric.mem_nhds_iff.mp (((u.1.prod u.1).eventually_mem ⟨y.1,y.1⟩).and
    ((c.tendsto (p,p)).eventually t))
  let V := ball p s
  have j (z q) (l : z ∈ V) (w : q ∈ V) := b (show (z,q) ∈ ball (p,p) s by
    rw [mem_ball,Prod.dist_eq]; exact max_lt l w)
  have sub : V ⊆ U := fun _ l => (j _ _ l l).1.1
  refine ⟨V,⟨isOpen_ball,isConnected_ball sp⟩,mem_ball_self sp,sub,?_⟩
  intro q w z l
  let F (x : Space (n+1)) := r (x,bar q)
  have df : DifferentiableOn ℂ F V := a.differentiableOn.comp
    (differentiableOn_id.prodMk (differentiableOn_const _)) fun _ h => ⟨sub h,reflect_mem (sub w)⟩
  have hol := of_joint isOpen_ball df
  obtain ⟨i,hi⟩ : ∃ i, p015_l05 i F z ≠ 0 := by
    by_contra! zero
    have dr := (a (z,bar q) ⟨sub l.1,reflect_mem (sub w)⟩).differentiableAt.hasFDerivAt
    have der := dr.comp z (hasFDerivAt_prodMk_left (𝕜 := ℂ) z (bar q))
    have t := (total isOpen_ball hol l.1).unique der
    apply (j z q l.1 w).2
    change fderiv ℂ r (z,bar q) (v,0) = 0
    simpa [differential,zero] using (DFunLike.congr_fun t v).symm
  exact from_axis_graph (graph_of_auxiliary isOpen_ball hol hol l.1 l.2
    (fun _ _ => id) (fun _ i => and_iff_right i) hi)
abbrev UniformRegularSegreFibers := @p199_l10

def p199_l11 (U : Set (Space n)) (r : Space n × Space n → ℂ) (q : Space n) :
    SetGerm q := ((fun z => z ∈ p198_l35 U r q) : Germ (𝓝 q) Prop)
abbrev SegreGerm := @p199_l11

theorem p199_l09 (u : U ∈ 𝓝 q) (v : V ∈ 𝓝 q) {s : Space n × Space n → ℂ}
    (e : p198_l29 U r =ᶠ[𝓝 (q,bar q)] p198_l29 V s) :
    p199_l11 U r q = p199_l11 V s q := by
  unfold p199_l11
  apply Germ.coe_eq.mpr
  have t : Tendsto (fun z : Space n => (z,bar q)) (𝓝 q) (𝓝 (q,bar q)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  filter_upwards [t.eventually e] with z h
  change ((z,bar q) ∈ p198_l29 U r) = ((z,bar q) ∈ p198_l29 V s) at h
  simpa [p198_l29,p198_l35,reflect_mem (mem_of_mem_nhds u),reflect_mem (mem_of_mem_nhds v)] using h
abbrev RestrictionOfSegreGerm := @p199_l09

theorem exercise_6_8_4 (u : Chapter00.Domain U)
    (d : DifferentiableOn ℂ r (U ×ˢ p198_l25 U))
    (real : ∀ z ∈ U, (r (z,bar z)).im = 0) (a : z ∈ U) (b : q ∈ U) :
    r (z,bar q) = conj (r (q,bar z)) ∧ (z ∈ p198_l35 U r q ↔ q ∈ p198_l35 U r z) := by
  let T := U ×ˢ p198_l25 U
  have t : Chapter00.Domain T := ⟨u.1.prod (reflected_domain u).1,u.2.prod (reflected_domain u).2⟩
  let J : Space n × Space n →L[ℝ] Space n × Space n :=
    ((conjugation n).comp (ContinuousLinearMap.snd ℝ _ _)).prod
      ((conjugation n).comp (ContinuousLinearMap.fst ℝ _ _))
  have anti (x) : J (I • x) = -(I • J x) := by
    change (bar (I • x.2),bar (I • x.1)) = -(I • (bar x.2,bar x.1))
    ext <;> simp [bar]
  have h : DifferentiableOn ℂ (fun x => conj (r (J x))) T := fun x hx =>
    (reflect_diff J anti (d.differentiableAt (t.1.mem_nhds
      (show J x ∈ T from ⟨hx.2,reflect_mem hx.1⟩)))).differentiableWithinAt
  have e : EqOn r (fun x => conj (r (J x))) T := by
    refine (diagonalForm n).unique t d h (a := z) ⟨a,reflect_mem a⟩ ?_
    filter_upwards [u.1.mem_nhds a] with x hx
    change r (x,bar x) = conj (r (bar (bar x),bar x))
    rw [double_bar x]
    exact Complex.ext (by simp) (by simp [real _ hx])
  have v : r (z,bar q) = conj (r (q,bar z)) := by
    have v := e (show (z,bar q) ∈ T from ⟨a,reflect_mem b⟩)
    change r (z,bar q) = conj (r (bar (bar q),bar z)) at v
    simpa [double_bar q] using v
  exact ⟨v,by simp [p198_l35,a,b,v]⟩
abbrev SegreReciprocity := @exercise_6_8_4

theorem example_6_8_3 {ρ : Space n × ℂ → ℂ} (c : ContinuousAt ρ (0,0)) (e : ρ (0,0) = 0) :
    ∀ᶠ x : Space n × ℂ in 𝓝 (0,0),
      x.2/(2*I) = (x.2/2)*ρ (x.1,x.2/2) ↔ x.2 = 0 := by
  have a : ContinuousAt (fun x : Space n × ℂ => ρ (x.1,x.2/2)) (0,0) :=
    ContinuousAt.comp (by simpa using c) (by fun_prop)
  filter_upwards [a.eventually_ne (show ρ (0,(0:ℂ)/2) ≠ I⁻¹ by simp [e,I_ne_zero])] with x h
  refine ⟨fun b => ?_,fun b => by simp [b]⟩
  by_contra t
  exact h (mul_left_cancel₀ (div_ne_zero t (by norm_num : (2:ℂ) ≠ 0))
    (by rw [← b,div_mul_eq_div_div,div_eq_mul_inv (x.2/2) I]))
abbrev FlatSegreAtOrigin := @example_6_8_3

theorem proposition_6_8_4 {D : Set ℂ} {φ : ℂ → Space n} (v : Chapter00.Domain D)
    (d : DifferentiableOn ℂ r (U ×ˢ p198_l25 U)) (f : DifferentiableOn ℂ φ D)
    (m : MapsTo φ D U) (e : ∀ t ∈ D, r (φ t,bar (φ t)) = 0)
    {a : ℂ} (b : a ∈ D) : φ '' D ⊆ p198_l35 U r (φ a) := by
  let B := conj ⁻¹' D
  have o : IsOpen B := v.1.preimage continuous_conj
  have t : IsConnected B := by
    rw [show B = conj '' D by ext z; exact ⟨fun h => ⟨conj z,h,by simp⟩,
      by rintro ⟨x,m,rfl⟩; simpa [B] using m⟩]
    exact v.2.image _ continuous_conj.continuousOn
  let G (w : ℂ) := bar (φ (conj w))
  have g : DifferentiableOn ℂ G B := by
    refine differentiableOn_pi.mpr fun i w h => ?_
    exact (reflect_diff conjCLE.toContinuousLinearMap (by intro x; simp) (x := w)
      ((differentiableOn_pi.mp f i).differentiableAt (v.1.mem_nhds h))).differentiableWithinAt
  have l : EqOn (fun x : ℂ × ℂ => r (φ x.1,G x.2)) (fun _ => 0) (D ×ˢ B) := by
    refine planeDiag.unique ⟨v.1.prod o,v.2.prod t⟩
      (d.comp ((f.comp differentiableOn_fst (fun _ h => h.1)).prodMk
        (g.comp differentiableOn_snd (fun _ h => h.2))) (fun _ h =>
          ⟨m h.1,reflect_mem (m h.2)⟩)) (differentiableOn_const _) (a := a)
      ⟨b,show conj a ∈ B by simpa [B] using b⟩ ?_
    filter_upwards [v.1.mem_nhds b] with x hx
    change r (φ x,G (conj x)) = 0
    simpa [G] using e x hx
  rintro _ ⟨x,hx,rfl⟩
  refine ⟨m hx,?_⟩
  simpa [G] using l (show (x,conj a) ∈ D ×ˢ B from ⟨hx,by simpa [B] using b⟩)
abbrev DiscInSegreFiber := @proposition_6_8_4

def polar (U : Set (Space n)) (r : Space n × Space n → ℂ) (X : Set (Space n)) :=
  {z ∈ U | ∀ a ∈ X, r (z,bar a) = 0}

theorem theorem_6_8_5_polar (u : Chapter00.Domain U)
    (d : DifferentiableOn ℂ r (U ×ˢ p198_l25 U))
    (real : ∀ z ∈ U, (r (z,bar z)).im = 0) (m : X ⊆ U)
    (e : ∀ z ∈ X, ∀ q ∈ X, r (z,bar q) = 0) :
    let Y := polar U r (polar U r X)
    Subvariety U Y ∧ X ⊆ Y ∧ Y ⊆ polar U r X ∧ Y ⊆ {z ∈ U | r (z,bar z) = 0} := by
  intro Y
  have l : X ⊆ polar U r X := fun z h => ⟨m h,e z h⟩
  have s : Y ⊆ polar U r X := fun _ h => ⟨h.1,fun _ b => h.2 _ (l b)⟩
  refine ⟨eqns u.1 (fun _ h => h.1)
    (fun a : polar U r X => fun z => r (z,bar a.val))
    (fun a => d.comp (differentiableOn_id.prodMk (differentiableOn_const _))
      fun _ h => ⟨h,reflect_mem a.property.1⟩) (fun z h => by simp [Y,polar,h]),?_,
    s,fun _ h => ⟨h.1,h.2 _ (s h)⟩⟩
  intro z hz
  refine ⟨m hz,fun q hq => ?_⟩
  rw [(exercise_6_8_4 u d real (m hz) hq.1).1,hq.2 z hz,map_zero]
abbrev DoubleSegreExtension := @theorem_6_8_5_polar

theorem theorem_6_8_5_regular (u : Chapter00.Domain U)
    (d : DifferentiableOn ℂ r (U ×ˢ p198_l25 U))
    (real : ∀ z ∈ U, (r (z,bar z)).im = 0) (m : q ∈ U)
    (a : q ∈ Reg X) (e : ∀ᶠ z in 𝓝 q, z ∈ X → r (z,bar z) = 0) :
    ∃ Y, Subvariety U Y ∧ Y ⊆ {z ∈ U | r (z,bar z) = 0} ∧
      ∀ᶠ z in 𝓝 q, z ∈ X → z ∈ Y := by
  obtain ⟨k,h,i,g,b,l⟩ := a
  let p := axes i q
  have gq : g p = q := l.self_of_nhds h
  have lim : Tendsto g (𝓝 p) (𝓝 q) := gq ▸ b.self_of_nhds.1.continuousAt.tendsto
  obtain ⟨s,sp,t⟩ := Metric.mem_nhds_iff.mp
    (b.and (lim.eventually ((u.1.eventually_mem m).and e)))
  let B := ball p s
  have v : Chapter00.Domain B := ⟨isOpen_ball,isConnected_ball sp⟩
  have f : DifferentiableOn ℂ g B := fun _ hx => (t hx).1.1.differentiableWithinAt
  have c : MapsTo g B U := fun _ hx => (t hx).2.1
  let G (w : Space k) := bar (g (bar w))
  have dg : DifferentiableOn ℂ G (p198_l25 B) := by
    refine differentiableOn_pi.mpr fun j w hw => ?_
    exact (reflect_diff (conjugation k) (by intro x; funext j; simp [conjugation]) (x := w)
      ((differentiableOn_pi.mp f j).differentiableAt (v.1.mem_nhds hw))).differentiableWithinAt
  have pB : p ∈ B := mem_ball_self sp
  have eq : EqOn (fun x : Space k × Space k => r (g x.1,G x.2)) (fun _ => 0)
      (B ×ˢ p198_l25 B) := by
    refine (diagonalForm k).unique
      ⟨v.1.prod (reflected_domain v).1,v.2.prod (reflected_domain v).2⟩
      (d.comp ((f.comp differentiableOn_fst (fun _ hx => hx.1)).prodMk
        (dg.comp differentiableOn_snd (fun _ hx => hx.2))) (fun _ hx =>
          ⟨c hx.1,reflect_mem (c hx.2)⟩)) (differentiableOn_const _) (a := p)
      ⟨pB,reflect_mem pB⟩ ?_
    filter_upwards [v.1.mem_nhds pB] with x hx
    change r (g x,G (bar x)) = 0
    simpa [G,double_bar] using (t hx).2.2 (t hx).1.2.1
  have cross : ∀ z ∈ g '' B, ∀ w ∈ g '' B, r (z,bar w) = 0 := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    simpa [G,double_bar] using eq (show (x,bar y) ∈ B ×ˢ p198_l25 B from ⟨hx,reflect_mem hy⟩)
  obtain ⟨a,b,_,j⟩ := theorem_6_8_5_polar u d real c.image_subset cross
  refine ⟨_,a,j,?_⟩
  filter_upwards [l,(axes i).continuous.continuousAt.preimage_mem_nhds
    (v.1.mem_nhds pB)] with x hx s using fun h => b ⟨_,s,hx h⟩
abbrev RegularGermSegreExtension := @theorem_6_8_5_regular

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
