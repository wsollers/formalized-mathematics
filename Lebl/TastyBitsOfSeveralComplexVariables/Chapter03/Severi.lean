import Lebl.TastyBitsOfSeveralComplexVariables.Chapter03.Retractions
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter03.Extensions

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter03
open Complex Filter Set Metric Chapter01 Chapter02
open scoped Topology ContDiff ComplexConjugate
variable {n : ℕ} {M : Set (Space n)} {f : Space n → ℂ} {p : Space n}
  {r : Space n → ℝ} {R F : Space n × Space n → ℂ}

private def vertical (F : Space n × Space n → ℂ) (q : Space n × Space n) (v : Space n) :=
  fderiv ℂ F q (0,v)

private lemma vertical_analytic {q : Space n × Space n} (a : AnalyticAt ℂ F q) (v : Space n) :
    AnalyticAt ℂ (fun z => vertical F z v) q :=
  ((ContinuousLinearMap.apply ℂ ℂ ((0:Space n),v)).analyticAt _).comp a.fderiv

private lemma vertical_real (d : AnalyticAt ℝ r p) (a : AnalyticAt ℂ R (p106_l42 p))
    (e : ∀ᶠ x in 𝓝 p, R (p106_l42 x) = r x) (v : Space n) :
    2 * vertical R (p106_l42 p) (bar v) =
      (fderiv ℝ r p v : ℂ) + I * (fderiv ℝ r p (I • v) : ℂ) := by
  have h := (p108_l03 a.differentiableAt v).1
  have q : R ∘ p106_l42 =ᶠ[𝓝 p] ofRealCLM ∘ r := e
  rw [q.fderiv_eq,fderiv_comp _ ofRealCLM.differentiableAt d.differentiableAt,
    ContinuousLinearMap.fderiv] at h
  rw [mul_comm]
  exact (eq_div_iff (by norm_num : (2:ℂ) ≠ 0)).mp h.symm

private lemma vertical_normal (hr : DefiningFunction ω M p r)
    (a : AnalyticAt ℂ R (p106_l42 p)) (e : ∀ᶠ x in 𝓝 p, R (p106_l42 x) = r x) :
    ∃ w, vertical R (p106_l42 p) w = 1 := by
  obtain ⟨_,V,hV,_,d,h⟩ := hr
  have nz := (h p (mem_of_mem_nhds hV)).1
  obtain ⟨v,hv⟩ : ∃ v, fderiv ℝ r p v ≠ 0 := by
    by_contra! t
    exact nz (ContinuousLinearMap.ext t)
  let c := vertical R (p106_l42 p) (bar v)
  have ne : c ≠ 0 := by
    intro z
    have t := vertical_real (d.contDiffAt hV).analyticAt a e v
    rw [show vertical R (p106_l42 p) (bar v) = 0 from z] at t
    exact hv (by simpa using (congrArg Complex.re t).symm)
  refine ⟨c⁻¹ • bar v,?_⟩
  unfold vertical
  rw [show ((0:Space n),c⁻¹ • bar v) = c⁻¹ • ((0:Space n),bar v) by simp,
    map_smul,smul_eq_mul]
  exact inv_mul_cancel₀ ne

private lemma vertical_cr (hr : DefiningFunction ∞ M p r) (h : SmoothCR M f)
    (a : AnalyticAt ℂ R (p106_l42 p)) (e : ∀ᶠ x in 𝓝 p, R (p106_l42 x) = r x)
    (dr : AnalyticAt ℝ r p) (b : AnalyticAt ℂ F (p106_l42 p))
    (t : ∀ᶠ x in 𝓝 p, x ∈ M → F (p106_l42 x) = f x)
    (w : Space n) (hw : vertical R (p106_l42 p) w = 0) :
    vertical F (p106_l42 p) w = 0 := by
  let v := bar w
  have vw : bar v = w := by ext i; simp [v,bar]
  have q := vertical_real dr a e v
  rw [vw,hw,mul_zero] at q
  have hv : v ∈ ComplexTangent r p :=
    ⟨by simpa using (congrArg Complex.re q).symm,by simpa using (congrArg Complex.im q).symm⟩
  obtain ⟨G,⟨⟨V,hV,_,c⟩,g⟩,cr⟩ := h.2 p hr.1
  have d : DifferentiableAt ℝ (F ∘ p106_l42) p :=
    (b.differentiableAt.restrictScalars ℝ).comp p (diagonalForm n).e.differentiableAt
  have eq := p111_l13 hr (w := (v,I • v)) ⟨hv.1,hv.2⟩ d
    ((c.contDiffAt hV).differentiableAt (by simp))
    ((t.and g).mono fun _ k m => (k.1 m).trans (k.2 m).symm)
  have z := eq.trans (cr r hr v hv)
  unfold p111_l11 at z
  have l := (p108_l03 b.differentiableAt v).1
  rw [vw,z,zero_div] at l
  exact l.symm

-- The minors are holomorphic even where one of the particular partial
-- derivatives vanishes. Continue them before dividing by a normal derivative.
theorem p115_l42 (hr : DefiningFunction ω M p r) (h : SmoothCR M f)
    (a : AnalyticAt ℂ R (p106_l42 p)) (e : ∀ᶠ x in 𝓝 p, R (p106_l42 x) = r x)
    (b : AnalyticAt ℂ F (p106_l42 p)) (t : ∀ᶠ x in 𝓝 p, x ∈ M → F (p106_l42 x) = f x) :
    ∀ᶠ q in 𝓝 (p106_l42 p), R q = 0 → ∀ v : Space n,
      fderiv ℂ R q (0,v) = 0 → fderiv ℂ F q (0,v) = 0 := by
  obtain ⟨w,hw⟩ := vertical_normal hr a e
  let C (q : Space n × Space n) := vertical R q w
  let L (q : Space n × Space n) := C q • fderiv ℂ F q - vertical F q w • fderiv ℂ R q
  have minor (v : Space n) : ∀ᶠ q in 𝓝 (p106_l42 p), R q = 0 → L q (0,v) = 0 := by
    have alg : AnalyticAt ℂ (fun q => L q (0,v)) (p106_l42 p) :=
      ((vertical_analytic a w).mul (vertical_analytic b v)).sub
        ((vertical_analytic b w).mul (vertical_analytic a v))
    apply proposition_3_2_8_unique hr a e alg
    obtain ⟨_,V,hV,o,d,eq⟩ := hr
    have c : Continuous (@p106_l42 n) := (diagonalForm n).e.continuous
    filter_upwards [hV,eventually_eventually_nhds.mpr e,eventually_eventually_nhds.mpr t,
      (c.tendsto p).eventually a.eventually_analyticAt,
      (c.tendsto p).eventually b.eventually_analyticAt] with x hx ex tx ax bx mx
    let q := p106_l42 x
    let u := C q • v - vertical R q v • w
    have id : ((0:Space n),u) = C q • ((0:Space n),v) - vertical R q v • ((0:Space n),w) :=
      Prod.ext (by simp) rfl
    have z : vertical R q u = 0 := by
      unfold vertical
      rw [id,map_sub,map_smul,map_smul]
      simp [C,vertical,mul_comm]
    have dr : DefiningFunction ∞ M x r :=
      ⟨mx,V,o.mem_nhds hx,o,d.of_le (by simp),eq⟩
    have k := vertical_cr dr h ax ex (d.contDiffAt (o.mem_nhds hx)).analyticAt bx tx u z
    change fderiv ℂ F q (0,u) = 0 at k
    rw [id,map_sub,map_smul,map_smul] at k
    change L q (0,v) = 0
    simpa [L,vertical,mul_comm] using k
  have all : ∀ᶠ q in 𝓝 (p106_l42 p), ∀ j : Fin n, R q = 0 → L q (0,Pi.single j 1) = 0 :=
    eventually_all.mpr fun j => minor _
  have nz : ∀ᶠ q in 𝓝 (p106_l42 p), C q ≠ 0 :=
    (vertical_analytic a w).continuousAt.eventually_ne (by rw [hw]; exact one_ne_zero)
  filter_upwards [all,nz] with q hq cq rq v hv
  have e' : (∑ j, v j • ((0:Space n),(Pi.single j 1 : Space n))) = (0,v) := by
    apply Prod.ext <;> funext i <;> simp [Prod.fst_sum,Prod.snd_sum,Finset.sum_apply,Pi.single_apply]
  have t' : L q (0,v) = 0 := by
    rw [← e',map_sum]
    exact Finset.sum_eq_zero fun j _ => by rw [map_smul,hq j rq,smul_zero]
  simpa [L,hv,cq] using t'
abbrev PropagateVerticalTangency := @p115_l42

private lemma freeze {G : Space n × Space n → ℂ} {a b : Space n}
    (d : AnalyticAt ℂ G (a,b))
    (z : ∀ᶠ q in 𝓝 (a,b), ∀ v : Space n, fderiv ℂ G q (0,v) = 0) :
    ∀ᶠ q in 𝓝 (a,b), G (q.1,b) = G q := by
  obtain ⟨s,hs,m⟩ := Metric.mem_nhds_iff.mp (inter_mem d.eventually_analyticAt z)
  filter_upwards [ball_mem_nhds (a,b) hs] with q hq
  have hq' := mem_ball.mp hq
  rw [Prod.dist_eq,max_lt_iff] at hq'
  let J (x : Space n) := (q.1,x)
  have dj (x) : HasFDerivAt J (ContinuousLinearMap.inr ℂ (Space n) (Space n)) x := by
    exact (hasFDerivAt_const q.1 x (𝕜 := ℂ)).prodMk (hasFDerivAt_id _)
  have c (x) (hx : x ∈ ball b s) : HasFDerivAt (G ∘ J) (0 : Space n →L[ℂ] ℂ) x := by
    have u : J x ∈ ball (a,b) s :=
      mem_ball.mpr (by rw [Prod.dist_eq]; exact max_lt hq'.1 (mem_ball.mp hx))
    obtain ⟨an,v⟩ := m u
    have k := an.differentiableAt.hasFDerivAt.comp x (dj x)
    rwa [show (fderiv ℂ G (J x)).comp (ContinuousLinearMap.inr ℂ (Space n) (Space n)) = 0
      from ContinuousLinearMap.ext v] at k
  exact isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball _ _).isPreconnected
    (fun x hx => (c x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (c x hx).fderiv) (mem_ball_self hs) (mem_ball.mpr hq'.2)

theorem theorem_3_2_9 (s : AnalyticRegularLevel M) (hp : p ∈ M)
    (h : SmoothCR M f) (hf : RegularOnSubset ω M f) :
    ∃ (U : Set (Space n)) (g : Space n → ℂ), IsOpen U ∧ p ∈ U ∧
      DifferentiableOn ℂ g U ∧ EqOn g f (M ∩ U) := by
  obtain ⟨r,hr⟩ := s p hp
  obtain ⟨_,V,hV,oV,d,k⟩ := hr
  have ar := (d.contDiffAt hV).analyticAt
  obtain ⟨R,a,e⟩ := (diagonalFrame n).local_extension ((ofRealCLM.analyticAt _).comp ar)
  obtain ⟨g,⟨W,hW,_,dg⟩,eg⟩ := hf p hp
  obtain ⟨F,b,l⟩ := (diagonalFrame n).local_extension (dg.contDiffAt hW).analyticAt
  have t : ∀ᶠ x in 𝓝 p, x ∈ M → F (p106_l42 x) = f x :=
    (l.and eg).mono fun _ q m => q.1.trans (q.2 m)
  have hr' : DefiningFunction ω M p r := ⟨hp,V,hV,oV,d,k⟩
  obtain ⟨w,hw⟩ := vertical_normal hr' a e
  let q := p106_l42 p
  have eq : R q = 0 := (show R q = (r p:ℂ) from e.self_of_nhds).trans (by
    rw [(k p (mem_of_mem_nhds hV)).2.mp hp,ofReal_zero])
  obtain ⟨T,at',tp,zero,fix⟩ := retract_level a eq (u := (0,w)) hw
  change T q = q at tp
  have tt : Tendsto T (𝓝 q) (𝓝 q) := by have ct : ContinuousAt T q := at'.continuousAt; simpa [tp] using ct.tendsto
  have first : Prod.fst ∘ T =ᶠ[𝓝 q] Prod.fst := by
    filter_upwards [zero] with y hy
    obtain ⟨v,hv⟩ := hy.2
    simp [hv]
  have rz : R ∘ T =ᶠ[𝓝 q] fun _ => 0 := zero.mono fun _ j => j.1
  have dz : ∀ᶠ y in 𝓝 q, ∀ v : Space n, fderiv ℂ (F ∘ T) y (0,v) = 0 := by
    filter_upwards [at'.eventually_analyticAt,tt.eventually a.eventually_analyticAt,
      tt.eventually b.eventually_analyticAt,tt.eventually (p115_l42 hr' h a e b t),
      zero,eventually_eventually_nhds.mpr first,eventually_eventually_nhds.mpr rz]
      with y dy ay by' m zy fy ry v
    have dt := dy.differentiableAt
    let u := fderiv ℂ T y (0,v)
    have u0 : u.1 = 0 := by
      let P := ContinuousLinearMap.fst ℂ (Space n) (Space n)
      have ex : P ∘ T =ᶠ[𝓝 y] P := fy
      have xx := ex.fderiv_eq (𝕜 := ℂ)
      rw [fderiv_comp _ P.differentiableAt dt,ContinuousLinearMap.fderiv,
        ContinuousLinearMap.fderiv] at xx
      exact DFunLike.congr_fun xx (0,v)
    have eu : u = (0,u.2) := Prod.ext u0 rfl
    have ur : fderiv ℂ R (T y) u = 0 := by
      have xx := Filter.EventuallyEq.fderiv_eq (𝕜 := ℂ) ry
      rw [fderiv_comp _ ay.differentiableAt dt,fderiv_const_apply] at xx
      exact DFunLike.congr_fun xx (0,v)
    rw [fderiv_comp _ by'.differentiableAt dt]
    change fderiv ℂ F (T y) u = 0
    rw [eu] at ur ⊢
    exact m zy.1 _ ur
  have bt : AnalyticAt ℂ F (T q) := by rw [tp]; exact b
  have an := bt.comp at'
  have fr := freeze (a := p) (b := bar p) an dz
  have c : Continuous (@p106_l42 n) := (diagonalForm n).e.continuous
  let G (x : Space n) := (F ∘ T) (x,bar p)
  have ag : AnalyticAt ℂ G p := an.comp (f := fun x => (x,bar p)) (x := p) (analyticAt_id.prod analyticAt_const)
  obtain ⟨U,u,o,pu⟩ := _root_.mem_nhds_iff.mp (inter_mem ag.eventually_analyticAt
    (inter_mem ((c.tendsto p).eventually fr) (inter_mem ((c.tendsto p).eventually fix)
      (inter_mem e (inter_mem hV t)))))
  refine ⟨U,G,o,pu,fun x hx => (u hx).1.differentiableAt.differentiableWithinAt,?_⟩
  rintro x ⟨mx,hx⟩
  obtain ⟨_,ex,fx,rx,xv,gx⟩ := u hx
  have zx : R (p106_l42 x) = 0 := rx.trans (by rw [Function.comp_apply,(k _ xv).2.mp mx]; simp)
  exact ex.trans ((congrArg F (fx zx _ ⟨0,by simp⟩)).trans (gx mx))
abbrev SeveriLocalExtension := @theorem_3_2_9

theorem exercise_3_2_13 (s : AnalyticRegularLevel M) (h : SmoothCR M f)
    (hf : RegularOnSubset ω M f) :
    ∃ (U : Set (Space n)) (g : Space n → ℂ), IsOpen U ∧ M ⊆ U ∧
      DifferentiableOn ℂ g U ∧ EqOn g f M :=
  exercise_3_2_13_glue h.1 fun _ hp => theorem_3_2_9 s hp h hf
abbrev SeveriGlobalExtension := @exercise_3_2_13

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter03
