import Lebl.TastyBitsOfSeveralComplexVariables.Chapter03.Graphs
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter03.Retractions

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter03
open Complex Filter Metric Set Chapter01 Chapter02
open scoped Topology ComplexConjugate ContDiff

variable {n : ℕ} {Φ : Base n → ℂ}

abbrev Point (n : ℕ) := Space n × ℂ

def embed (n : ℕ) : Point n →L[ℝ] Base n :=
  (diagonalForm n).e.prodMap (ContinuousLinearMap.id ℝ ℂ)

private def flipHeight (Φ : Base n → ℂ) (x : Point n) := conj (Φ (embed n x))

private lemma flip_data (a : AnalyticAt ℂ Φ 0) :
    AnalyticAt ℝ (flipHeight Φ) 0 ∧
    ∀ v : ℂ, fderiv ℝ (flipHeight Φ) 0 (0,I*v) = -I * fderiv ℝ (flipHeight Φ) 0 (0,v) := by
  have b : AnalyticAt ℝ Φ (embed n 0) := by rw [map_zero]; exact a.restrictScalars (𝕜 := ℝ)
  refine ⟨(conjCLE.toContinuousLinearMap.analyticAt _).comp
    (b.comp ((embed n).analyticAt 0)),fun v => ?_⟩
  have e (w : ℂ) :
      fderiv ℝ (flipHeight Φ) 0 (0,w) = conj (fderiv ℂ Φ 0 (0,w)) := by
    change fderiv ℝ (conjCLE ∘ (Φ ∘ embed n)) 0 (0,w) = _
    rw [fderiv_comp _ conjCLE.differentiableAt (b.differentiableAt.comp 0
      (embed n).differentiableAt),fderiv_comp _ b.differentiableAt (embed n).differentiableAt,
      map_zero,conjCLE.fderiv,ContinuousLinearMap.fderiv,
      a.differentiableAt.fderiv_restrictScalars ℝ]
    simp [embed]
  rw [e,e,show ((0:Space n × Space n),I*v) = I • ((0:Space n × Space n),v) by simp,
    map_smul,smul_eq_mul,map_mul,conj_I]

lemma reflected_analytic (a : AnalyticAt ℂ Φ 0) :
    AnalyticAt ℂ (p113_l42 Φ) 0 := by
  let J := ((conjugation n).prodMap (conjugation n)).prodMap conjCLE.toContinuousLinearMap
  have anti (v : Base n) : J (I • v) = -(I • J v) := by
    ext <;> simp [J,conjugation]
  let e : Base n ≃L[ℂ] Space (Module.finrank ℂ (Base n)) :=
    (Module.finBasis ℂ (Base n)).equivFun.toContinuousLinearEquiv
  obtain ⟨r,hr,k⟩ := a.exists_ball_analyticOnNhd
  let W := (J ∘ e.symm) ⁻¹' ball 0 r
  have o : IsOpen W := isOpen_ball.preimage (J.continuous.comp e.symm.continuous)
  have d : DifferentiableOn ℂ (p113_l42 Φ ∘ e.symm) W := fun x hx =>
    ((reflect_diff J anti (k _ hx).differentiableAt).comp x e.symm.differentiableAt).differentiableWithinAt
  have m : e 0 ∈ W := by simp [W,hr]
  simpa [Function.comp_def] using
    (p106_l38 o d _ m).comp (e.toContinuousLinearMap.analyticAt 0)

theorem p113_l56 (a : AnalyticAt ℂ Φ 0) (z : Φ 0 = 0)
    (law : ∀ᶠ q in 𝓝 (0:Base n), p113_l42 Φ ((q.1.2,q.1.1),Φ q) = q.2) :
    ∀ᶠ q in 𝓝 (0:Base n), ∀ v : Space n,
      fderiv ℂ (p113_l42 Φ) ((q.1.2,q.1.1),Φ q)
        ((v,0),fderiv ℂ Φ q ((0,v),0)) = 0 := by
  let G (q : Base n) := ((q.1.2,q.1.1),Φ q)
  have t : Tendsto G (𝓝 0) (𝓝 0) := by
    have c : ContinuousAt G 0 :=
      (continuousAt_fst.snd.prodMk continuousAt_fst.fst).prodMk a.continuousAt
    simpa [G,z] using! c.tendsto
  filter_upwards [a.eventually_analyticAt,t.eventually (reflected_analytic a).eventually_analyticAt,
    eventually_eventually_nhds.mpr law] with q aq bq eq
  intro v
  let L (s : ℂ) : Base n := ((q.1.1,q.1.2 + s • v),q.2)
  have l : L 0 = q := by simp [L]
  have d := ((hasDerivAt_id' (0:ℂ)).smul_const v).const_add q.1.2
  have dl : HasDerivAt L ((0,v),0) 0 := by
    simpa [L] using ((hasDerivAt_const (0:ℂ) q.1.1).prodMk d).prodMk
      (hasDerivAt_const (0:ℂ) q.2)
  have dg : HasDerivAt (G ∘ L) ((v,0),fderiv ℂ Φ q ((0,v),0)) 0 := by
    have e := aq.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 dl l.symm
    simpa [G,L,Function.comp_def] using
      (d.prodMk (hasDerivAt_const (0:ℂ) q.1.1)).prodMk e
  have j := bq.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 dg
    (show G q = (G ∘ L) 0 by rw [Function.comp_apply,l])
  have lt : Tendsto L (𝓝 0) (𝓝 q) := by simpa [l] using dl.continuousAt.tendsto
  have e : p113_l42 Φ ∘ (G ∘ L) =ᶠ[𝓝 0] fun _ => q.2 := lt.eventually eq
  exact j.unique ((hasDerivAt_const (0:ℂ) q.2).congr_of_eventuallyEq e)
abbrev ReflectedTangentIdentity := @p113_l56

private def graphSet (Φ : Base n → ℂ) :=
  {x : Point n | conj x.2 = Φ (p106_l42 x.1,x.2)}

private lemma mem_graph (x : Point n) :
    x ∈ graphSet Φ ↔ flipHeight Φ x = x.2 := by
  change conj x.2 = Φ (embed n x) ↔ conj (Φ (embed n x)) = x.2
  constructor <;> intro h <;> simp [← h]

-- A single real equation for the graph necessarily has some nonzero
-- vertical derivative: otherwise both 1 and i would be fixed by an
-- antilinear map. Project along this transversal to obtain real arcs.
private lemma necessary (a : AnalyticAt ℂ Φ 0) (z : Φ 0 = 0)
    {r : Point n → ℝ} (d : DefiningFunction ω (graphSet Φ) 0 r) :
    ∀ᶠ q in 𝓝 (0 : Base n), p113_l42 Φ ((q.1.2,q.1.1),Φ q) = q.2 := by
  obtain ⟨b,anti⟩ := flip_data a
  obtain ⟨m,V,v,o,c,h⟩ := d
  have sm : DefiningFunction ∞ (graphSet Φ) 0 r :=
    ⟨m,V,v,o,c.of_le (by simp),h⟩
  let L := fderiv ℝ r 0
  have fix (u : ℂ) (hu : L (0,u) = 0) : fderiv ℝ (flipHeight Φ) 0 (0,u) = u := by
    obtain ⟨γ,g,dγ,l⟩ := curve_in_level sm (v := (0,u)) hu
    have e : flipHeight Φ ∘ γ =ᶠ[𝓝 0] Prod.snd ∘ γ :=
      l.mono fun _ ht => (mem_graph _).mp ht
    exact (b.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 dγ g.symm).unique
      (((ContinuousLinearMap.snd ℝ (Space n) ℂ).hasFDerivAt.comp_hasDerivAt 0 dγ).congr_of_eventuallyEq e)
  obtain ⟨u,hu⟩ : ∃ u : ℂ, L (0,u) ≠ 0 := by
    by_contra! bad
    have q := anti 1
    rw [mul_one,fix I (bad I),fix 1 (bad 1),mul_one] at q
    have e := congrArg Complex.im q
    norm_num at e
  let v₀ := (L (0,u))⁻¹ • u
  have lv : L (0,v₀) = 1 := by
    rw [show ((0:Space n),v₀) = (L (0,u))⁻¹ • ((0:Space n),u) by simp [v₀],
      map_smul,smul_eq_mul,inv_mul_cancel₀ hu]
  have nv : v₀ ≠ 0 := by intro e; rw [e,show ((0 : Space n),(0:ℂ)) = 0 from rfl,map_zero] at lv; exact zero_ne_one lv
  obtain ⟨T,t,tp,rt,_⟩ := retract_level (c.contDiffAt v).analyticAt
    ((h _ (mem_of_mem_nhds v)).2.mp m) (u := (0,v₀)) lv
  let P : Space n × ℝ →L[ℝ] Point n :=
    (ContinuousLinearMap.fst ℝ _ _).prod ((ContinuousLinearMap.snd ℝ _ _).smulRight (I*v₀))
  let w (x) := (T (P x)).2
  have p : AnalyticAt ℝ (T ∘ P) 0 :=
    (show AnalyticAt ℝ T (P 0) by rwa [map_zero]).comp (P.analyticAt 0)
  have w0 : w 0 = 0 := by simp [w,tp]
  have par : ∀ᶠ x in 𝓝 (0:Space n × ℝ),
      conj (w x) = Φ (p106_l42 x.1,w x) ∧ (w x / v₀).im = x.2 := by
    have q : Tendsto P (𝓝 0) (𝓝 0) := by simpa using P.continuous.tendsto 0
    have q' : Tendsto (T ∘ P) (𝓝 0) (𝓝 0) := by simpa [tp] using p.continuousAt.tendsto
    filter_upwards [q.eventually rt,q' v] with x k hx
    obtain ⟨s,e⟩ := k.2
    have ex : (T (P x)).1 = x.1 := by rw [e]; simp [P]
    have mx := (h _ hx).2.mpr k.1
    change conj (w x) = Φ (p106_l42 (T (P x)).1,w x) at mx
    rw [ex] at mx
    refine ⟨mx,?_⟩
    have ew : w x = ((x.2:ℂ)*I + s) * v₀ := by
      unfold w; rw [e]; simp [P,Complex.real_smul]; ring
    rw [ew,mul_div_cancel_right₀ _ nv]; simp
  let A : Base n × ℂ → Base n := fun x => ((x.1.1.2,x.1.1.1),x.2)
  let F : Base n × ℂ → ℂ := fun x => p113_l42 Φ (A x) - x.1.2
  have fa : AnalyticAt ℂ F 0 := by
    have b : AnalyticAt ℂ (p113_l42 Φ) (A 0) := reflected_analytic a
    have l : AnalyticAt ℂ (fun x : Base n × ℂ => x.1.1) 0 := analyticAt_fst.comp analyticAt_fst
    have k : AnalyticAt ℂ A 0 :=
      ((analyticAt_snd.comp l).prod (analyticAt_fst.comp l)).prod analyticAt_snd
    exact (b.comp k).sub (analyticAt_snd.comp analyticAt_fst)
  have van : ∀ᶠ q in 𝓝 (0:Base n × ℂ), q ∈ p113_l21 Φ → F q = 0 := by
    refine graph_unique a z fa (w := w) ?_ w0 ?_ (par.mono fun _ hx => hx.1) ?_
    · exact p.eventually_analyticAt.mono fun _ hx => hx.continuousAt.snd
    · have q : Tendsto (fun x : Space n × ℝ => (x.1,(0:ℝ))) (𝓝 0) (𝓝 0) :=
        continuous_fst.continuousAt.tendsto.prodMk_nhds tendsto_const_nhds
      filter_upwards [par,q.eventually par] with x hx ex e
      exact hx.2.symm.trans ((congrArg (fun y : ℂ => (y/v₀).im) e).trans ex.2)
    filter_upwards [par] with x hx
    have bb : bar (bar x.1) = x.1 := by ext; simp [bar]
    simp only [F,A,p113_l42,p106_l42,bb,conj_conj]
    have e : conj (w x) = Φ ((x.1,bar x.1),w x) := hx.1
    rw [← e]; simp
  have near : Tendsto (fun q => (q,Φ q)) (𝓝 0) (𝓝 0) := by
    simpa [z] using! tendsto_id.prodMk_nhds a.continuousAt.tendsto
  filter_upwards [near.eventually van] with q hq
  exact sub_eq_zero.mp (hq rfl)

-- On each fibre the involution has a fixed real line and reverses its
-- imaginary multiple. Measuring displacement transverse to the fixed
-- line gives a regular real equation.
private lemma sufficient (a : AnalyticAt ℂ Φ 0) (z : Φ 0 = 0)
    (law : ∀ᶠ q in 𝓝 (0 : Base n), p113_l42 Φ ((q.1.2,q.1.1),Φ q) = q.2) :
    ∃ r, DefiningFunction ω (graphSet Φ) 0 r := by
  obtain ⟨b,anti⟩ := flip_data a
  let H := flipHeight Φ
  let T (x : Point n) := (x.1,H x)
  have h0 : H 0 = 0 := by simp [H,flipHeight,z]
  have t0 : T 0 = 0 := Prod.ext rfl h0
  have t : AnalyticAt ℝ T 0 := analyticAt_fst.prod b
  have inv : H ∘ T =ᶠ[𝓝 0] Prod.snd := by
    have q : Tendsto (embed n) (𝓝 0) (𝓝 0) := by simpa using (embed n).continuous.tendsto 0
    filter_upwards [q.eventually law] with x hx
    have bb : bar (bar x.1) = x.1 := by ext; simp [bar]
    change conj (Φ ((bar (bar x.1),bar x.1),conj (Φ (embed n x)))) = x.2 at hx
    rw [bb] at hx
    exact hx
  let D := fderiv ℝ H 0
  have dd (u : ℂ) : D (0,D (0,u)) = u := by
    have h := inv.fderiv_eq (𝕜 := ℝ)
    have hb : DifferentiableAt ℝ H (T 0) := by rw [t0]; exact b.differentiableAt
    rw [fderiv_comp _ hb t.differentiableAt,t0] at h
    have dt := (hasFDerivAt_fst (𝕜 := ℝ) (p := (0:Point n))).prodMk b.differentiableAt.hasFDerivAt
    rw [show fderiv ℝ T 0 = _ from dt.fderiv,fderiv_snd] at h
    exact DFunLike.congr_fun h (0,u)
  obtain ⟨v,nv,fix⟩ : ∃ v : ℂ, v ≠ 0 ∧ D (0,v) = v := by
    by_cases h : 1 + D (0,1) = 0
    · refine ⟨I,I_ne_zero,?_⟩
      have e : D (0,1) = -1 := by linear_combination h
      have q : D (0,I*1) = -I * D (0,1) := anti 1
      simpa [e] using q
    refine ⟨_,h,?_⟩
    rw [show ((0:Space n),1+D (0,1)) = (0,1) + (0,D (0,1)) by simp,map_add,dd,add_comm]
  let r (x : Point n) := ((H x - x.2) / v).im
  have ar : AnalyticAt ℝ r 0 :=
    (imCLM.analyticAt _).comp ((b.sub analyticAt_snd).div_const)
  have nz : fderiv ℝ r 0 ≠ 0 := by
    let u : Point n := (0,I*v)
    have du : D u = -I*v := (anti v).trans (by rw [show fderiv ℝ (flipHeight Φ) 0 (0,v) = v from fix])
    have q := (b.differentiableAt.hasFDerivAt.sub (hasFDerivAt_snd (𝕜 := ℝ)
      (p := (0:Point n)))).mul_const v⁻¹
    have k := imCLM.hasFDerivAt.comp 0 q
    have eq : r = (fun x : Point n => ((H x-x.2)*v⁻¹).im) := by ext; simp [r,div_eq_mul_inv]
    intro e
    rw [eq] at e
    have bad : ((D u - u.2)*v⁻¹).im = 0 := by
      rw [mul_comm]; exact DFunLike.congr_fun (k.fderiv.symm.trans e) u
    rw [du,show u.2 = I*v from rfl,← sub_mul,mul_assoc,mul_inv_cancel₀ nv] at bad
    norm_num at bad
  have reg := ar.fderiv.continuousAt
  have eq : ∀ᶠ x in 𝓝 (0:Point n), x ∈ graphSet Φ ↔ r x = 0 := by
    have q : Tendsto (fun x => (T x,x)) (𝓝 0) (𝓝 (0,0)) := by
      simpa [t0] using t.continuousAt.tendsto.prodMk_nhds tendsto_id
    filter_upwards [inv,q.eventually (b.hasStrictFDerivAt.isLittleO.def one_pos)] with x hx dx
    rw [mem_graph]
    refine ⟨fun e => by simp [r,H,e],fun e => ?_⟩
    let y := H x - x.2
    have e' : ((y/v).re:ℂ) = y/v := by apply Complex.ext <;> simp [show (y/v).im = 0 from e]
    have u : T x - x = (0,y) := by apply Prod.ext <;> simp [T,y]
    have f : D (T x - x) = y := by
      have s : ((0:Space n),y) = (y/v).re • ((0:Space n),v) := by
        simp [Complex.real_smul,e',div_mul_cancel₀ _ nv]
      rw [u,s,map_smul,fix,Complex.real_smul,e',div_mul_cancel₀ _ nv]
    change ‖H (T x) - H x - D (T x-x)‖ ≤ 1*‖T x-x‖ at dx
    change H (T x) = x.2 at hx
    rw [hx,f,u,show x.2 - H x - y = -(y+y) by unfold y; abel,
      norm_neg,← two_smul ℝ,norm_smul,Prod.norm_def] at dx
    norm_num [max_eq_right (norm_nonneg y)] at dx
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (by linarith))
  obtain ⟨U,s,o,u⟩ := _root_.mem_nhds_iff.mp
    (inter_mem ar.eventually_analyticAt (inter_mem (reg.eventually_ne nz) eq))
  exact ⟨r,(mem_graph _).mpr h0,U,o.mem_nhds u,o,fun x hx =>
    (s hx).1.contDiffAt.contDiffWithinAt,fun x hx => (s hx).2⟩

theorem exercise_3_2_9_a_corrected (a : AnalyticAt ℂ Φ 0) (z : Φ 0 = 0) :
    (∃ r, DefiningFunction ω {x : Space n × ℂ | conj x.2 = Φ (p106_l42 x.1,x.2)} 0 r) ↔
      ∀ᶠ q in 𝓝 (0 : Base n), p113_l42 Φ ((q.1.2,q.1.1),Φ q) = q.2 :=
  ⟨fun ⟨_,h⟩ => necessary a z h,sufficient a z⟩
abbrev GraphRealityCriterion := @exercise_3_2_9_a_corrected

theorem exercise_3_2_9_a_counterexample :
    ∃ Φ : Base n → ℂ, AnalyticAt ℂ Φ 0 ∧
      (∀ q : Base n, p113_l42 Φ ((q.1.2,q.1.1),Φ q) = q.2) ∧
      conj (0:ℂ) ≠ Φ 0 := by
  exact ⟨fun q => q.2 + I,analyticAt_snd.add analyticAt_const,
    fun q => by simp [p113_l42],by simp [Ne.symm I_ne_zero]⟩
abbrev ReflectionWithoutBasePoint := @exercise_3_2_9_a_counterexample

section GraphFrame

def graphField (Φ : Base n → ℂ) (q : Point n) (k : Fin n) : Point n :=
  (Pi.single k 1, fderiv ℂ Φ (embed n q) ((0,Pi.single k 1),0))

private lemma graphKernel {M : Set (Point n)} {r : Point n → ℝ}
    {p : Point n} {Φ : Base n → ℂ} (reg : DefiningFunction ∞ M p r)
    (d : DifferentiableAt ℂ Φ (embed n p))
    (graph : ∀ᶠ q in 𝓝 p, q ∈ M → conj q.2 = Φ (embed n q)) (v : Point n) :
    v ∈ ComplexTangent r p ↔
      conj v.2 = fderiv ℂ Φ (embed n p) ((0,bar v.1),0) := by
  let H := conjCLE.toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ (Space n) ℂ)
  let G := Φ ∘ embed n
  let A := H - fderiv ℝ G p
  let D := fderiv ℝ r p
  let L := fderiv ℂ Φ (embed n p)
  -- The differential of the graph equation vanishes on the real
  -- tangent space. Hence it is a complex multiple of the real conormal.
  have vanish (u : Point n) (hu : D u = 0) : A u = 0 := by
    have eq := exercise_3_2_3 reg (v := u) hu H.differentiableAt
      ((d.restrictScalars ℝ).comp p (embed n).differentiableAt) graph
    rw [H.fderiv] at eq
    exact sub_eq_zero.mpr eq
  obtain ⟨V,hV,_,_,level⟩ := reg.2
  have nz : D.toLinearMap ≠ 0 :=
    fun e => (level p (mem_of_mem_nhds hV)).1 (ContinuousLinearMap.ext fun x => DFunLike.congr_fun e x)
  obtain ⟨u,hu⟩ := LinearMap.surjective nz 1
  change D u = 1 at hu
  have factor (x : Point n) : A x = (D x : ℂ) * A u := by
    have eq := vanish (x - D x • u) (by simp [hu])
    simpa [sub_eq_zero, Complex.real_smul] using eq
  have deriv (x : Point n) : A x = conj x.2 - L (embed n x) := by
    unfold A G
    rw [fderiv_comp _ (d.restrictScalars ℝ) (embed n).differentiableAt,
      d.fderiv_restrictScalars ℝ, (embed n).fderiv]
    rfl
  -- Combining the real directions x and i x cancels the holomorphic
  -- inputs. Only the ζ and conjugate height components remain.
  have anti (x : Point n) :
      ((D x : ℂ) + I * D (I • x)) * A u =
        2 * (conj x.2 - L ((0,bar x.1),0)) := by
    have diag : embed n x + I • embed n (I • x) =
        (2 : ℂ) • (((0,bar x.1),0) : Base n) := by
      change ((x.1,bar x.1),x.2) + I • ((I • x.1,bar (I • x.1)),I * x.2) = _
      ext <;> simp [bar,← mul_assoc]
      ring
    have sum := congrArg L diag
    rw [map_add,map_smul L,map_smul L,smul_eq_mul,smul_eq_mul] at sum
    rw [add_mul, mul_assoc, ← factor, ← factor, deriv, deriv]
    simp only [Prod.smul_snd, smul_eq_mul, map_mul, conj_I]
    linear_combination -sum - conj x.2 * I_sq
  have nonzero : A u ≠ 0 := by
    intro h
    have e := anti (0,1)
    have zero : bar (0 : Space n) = 0 := by ext; simp [bar]
    have az : (((0,bar (0 : Space n)),0) : Base n) = 0 := by rw [zero]; rfl
    simp [h,az] at e
  have test : ((D v : ℂ) + I * D (I • v) = 0) ↔ v ∈ ComplexTangent r p := by
    rw [Complex.ext_iff]
    simp [ComplexTangent,p064_l110,D]
  rw [← test, ← mul_eq_zero_iff_right nonzero, anti, mul_eq_zero, or_iff_right (by norm_num),
    sub_eq_zero]

private lemma graphCombination (Φ : Base n → ℂ) (p : Point n) (c : Space n) :
    ∑ k, c k • graphField Φ p k =
      (c, fderiv ℂ Φ (embed n p) ((0,c),0)) := by
  have axis : ∑ k, c k • (Pi.single k (1:ℂ) : Space n) = c := by
    ext i
    simp [Finset.sum_apply,Pi.single_apply]
  let lift : Space n →ₗ[ℂ] (Point n) :=
    LinearMap.id.prod ((fderiv ℂ Φ (embed n p)).toLinearMap.comp
      ((LinearMap.inr ℂ (Space n) (Space n)).prod 0))
  change ∑ k, c k • lift (Pi.single k 1) = lift c
  simp_rw [← map_smul, ← map_sum, axis]

theorem p113_l03 {M : Set (Point n)} {r : Point n → ℝ}
    {p : Point n} {Φ : Base n → ℂ} (reg : DefiningFunction ∞ M p r)
    (a : AnalyticAt ℂ Φ (embed n p))
    (graph : ∀ᶠ q in 𝓝 p, q ∈ M → conj q.2 = Φ (embed n q)) :
    (∀ k, AnalyticAt ℝ (fun q => graphField Φ q k) p) ∧
    ∀ᶠ q in 𝓝 p, q ∈ M →
      LinearIndependent ℂ (graphField Φ q) ∧
      ∀ v, v ∈ ComplexTangent r q ↔
        (bar v.1,conj v.2) ∈ Submodule.span ℂ (range (graphField Φ q)) := by
  constructor
  · intro k
    let ev := ContinuousLinearMap.apply ℂ ℂ (((0,Pi.single k 1),0) : Base n)
    have da := (ev.analyticAt _).comp a.fderiv
    exact analyticAt_const.prod ((da.restrictScalars (𝕜 := ℝ)).comp ((embed n).analyticAt p))
  obtain ⟨V,hV,o,h,level⟩ := reg.2
  filter_upwards [hV,eventually_eventually_nhds.mpr graph,
    (embed n).continuous.continuousAt.eventually a.eventually_analyticAt] with q hq eq aq mem
  have localReg : DefiningFunction ∞ M q r := ⟨mem,V,o.mem_nhds hq,o,h,level⟩
  constructor
  · apply Fintype.linearIndependent_iff.mpr
    intro c hzero k
    rw [graphCombination] at hzero
    exact congrFun (congrArg Prod.fst hzero) k
  · intro v
    rw [graphKernel localReg aq.differentiableAt eq, Submodule.mem_span_range_iff_exists_fun]
    simp_rw [graphCombination]
    constructor
    · exact fun e => ⟨bar v.1,Prod.ext rfl e.symm⟩
    · rintro ⟨c,e⟩
      have ec : c = bar v.1 := congrArg Prod.fst e
      subst c
      exact (congrArg Prod.snd e).symm

abbrev AntiholomorphicGraphFrame := @p113_l03

end GraphFrame

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter03
