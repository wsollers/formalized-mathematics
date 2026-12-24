import Lebl.TastyBitsOfSeveralComplexVariables.Chapter02.NormalGraph
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter03.Reflection

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter03
open Complex Set Filter Chapter01
open scoped Topology ComplexConjugate

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

theorem p113_l35 {F : X × ℂ → ℂ} (a : AnalyticAt ℂ F 0) (z : F 0 = 0)
    (nz : fderiv ℂ F 0 (0,1) ≠ 0) :
    ∃ g : X → ℂ, AnalyticAt ℂ g 0 ∧ g 0 = 0 ∧
      ∀ᶠ q in 𝓝 (0:X × ℂ), F q = 0 ↔ q.2 = g q.1 := by
  let u := fderiv ℂ F 0 (0,1)
  have e : fderiv ℂ F 0 (0,u⁻¹) = 1 := by
    rw [show ((0:X),u⁻¹) = u⁻¹ • ((0:X),(1:ℂ)) by simp,map_smul,smul_eq_mul]
    exact inv_mul_cancel₀ nz
  obtain ⟨T,t,t0,h,k⟩ := retract_level a z e
  let g (x : X) := (T (x,0)).2
  have p : AnalyticAt ℂ g 0 := analyticAt_snd.comp (t.comp (x := (0:X)) (f := fun x => (x,(0:ℂ))) (analyticAt_id.prod analyticAt_const))
  have q : Tendsto (fun x : X × ℂ => (x.1,(0:ℂ))) (𝓝 0) (𝓝 0) :=
    continuous_fst.continuousAt.tendsto.prodMk_nhds tendsto_const_nhds
  refine ⟨g,p,by change (T 0).2 = 0; rw [t0]; rfl,?_⟩
  filter_upwards [k,q.eventually h] with x kx hx
  constructor
  · intro b
    have f := kx b (x.1,0) ⟨x.2*u,by ext <;> simp [mul_assoc,mul_inv_cancel₀ (show u ≠ 0 from nz)]⟩
    exact congrArg Prod.snd f.symm
  intro b
  obtain ⟨s,hs⟩ := hx.2
  have f : x = T (x.1,0) := Prod.ext (by simp [hs]) b
  exact (congrArg F f).trans hx.1
abbrev HolomorphicHeightGraph := @p113_l35

theorem p114_l36 {F : X × ℂ → ℂ} {g : X → ℂ}
    (a : AnalyticAt ℂ F 0) (b : AnalyticAt ℂ g 0) (z : g 0 = 0)
    (h : ∀ᶠ x in 𝓝 (0:X), F (x,g x) = 0) (nz : fderiv ℂ F 0 ≠ 0) :
    fderiv ℂ F 0 (0,1) ≠ 0 ∧ ∀ᶠ q in 𝓝 (0:X × ℂ), F q = 0 ↔ q.2 = g q.1 := by
  let G (x : X) := (x,g x)
  have g0 : G 0 = 0 := Prod.ext rfl z
  have d := (hasFDerivAt_id (𝕜 := ℂ) (0:X)).prodMk b.differentiableAt.hasFDerivAt
  have e : F ∘ G =ᶠ[𝓝 0] fun _ => 0 := h
  have df : HasFDerivAt F (fderiv ℂ F 0) (G 0) := by rw [g0]; exact a.differentiableAt.hasFDerivAt
  have t := (df.comp 0 d).unique
    ((hasFDerivAt_const (0:ℂ) (0:X) (𝕜 := ℂ)).congr_of_eventuallyEq e)
  have n : fderiv ℂ F 0 (0,1) ≠ 0 := by
    intro y
    apply nz
    apply ContinuousLinearMap.ext
    intro x
    let v := x.2 - fderiv ℂ g 0 x.1
    have eq : x = (x.1,fderiv ℂ g 0 x.1) + v • ((0:X),(1:ℂ)) := by
      ext <;> simp [v]
    have q : fderiv ℂ F 0 (x.1,fderiv ℂ g 0 x.1) = 0 := DFunLike.congr_fun t x.1
    change fderiv ℂ F 0 x = 0
    conv_lhs => rw [eq,map_add,map_smul,q,y,smul_zero,add_zero]
  obtain ⟨l,_,_,m⟩ := p113_l35 a (by simpa [z] using! h.self_of_nhds) n
  have q : Tendsto G (𝓝 0) (𝓝 0) := by rw [← g0]; exact d.continuousAt.tendsto
  refine ⟨n,?_⟩
  filter_upwards [m,continuous_fst.continuousAt.eventually (q.eventually m),
    continuous_fst.continuousAt.eventually h] with x mx gx hx
  exact mx.trans (by rw [show g x.1 = l x.1 from gx.mp hx])
abbrev RegularComplexificationUnique := @p114_l36

variable {n : ℕ}
private abbrev Z (n : ℕ) := Space n × ℂ

private lemma inverseHeight {h : Z n → ℂ} (a : AnalyticAt ℂ h 0) (z : h 0 = 0)
    (nz : fderiv ℂ h 0 (0,1) ≠ 0) :
    ∃ k : Z n → ℂ, AnalyticAt ℂ k 0 ∧ k 0 = 0 ∧
      (∀ᶠ x in 𝓝 (0:Z n), h (x.1,k x) = x.2) ∧
       ∀ᶠ x in 𝓝 (0:Z n), k (x.1,h x) = x.2 := by
  let F (x : Z n × ℂ) := h (x.1.1,x.2) - x.1.2
  have af : AnalyticAt ℂ F 0 :=
    (a.comp (x := (0 : Z n × ℂ)) (f := fun x => (x.1.1,x.2)) ((analyticAt_fst.comp analyticAt_fst).prod analyticAt_snd)).sub
      (analyticAt_snd.comp analyticAt_fst)
  have b : fderiv ℂ F 0 (0,1) ≠ 0 := by
    have d₁ := (hasDerivAt_const (0:ℂ) (0:Z n)).prodMk (hasDerivAt_id' (0:ℂ))
    have d₂ := (hasDerivAt_const (0:ℂ) (0:Space n)).prodMk (hasDerivAt_id' (0:ℂ))
    have e := af.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 d₁ (by rfl)
    have t := a.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 d₂ (by rfl)
    have eq : fderiv ℂ F 0 (0,1) = fderiv ℂ h 0 (0,1) :=
      e.unique (by simpa [Function.comp_def,F] using t)
    rwa [eq]
  obtain ⟨k,q,k0,m⟩ := p113_l35 af (by simpa [F]) b
  refine ⟨k,q,k0,?_,?_⟩
  · have p : Tendsto (fun x => (x,k x)) (𝓝 0) (𝓝 0) := by
      simpa [k0] using! tendsto_id.prodMk_nhds q.continuousAt.tendsto
    filter_upwards [p.eventually m] with x hx using sub_eq_zero.mp (hx.mpr rfl)
  have p : Tendsto (fun x : Z n => ((x.1,h x),x.2)) (𝓝 0) (𝓝 0) := by
    simpa [z] using! ((continuous_fst.continuousAt.tendsto.prodMk_nhds
      a.continuousAt.tendsto).prodMk_nhds continuous_snd.continuousAt.tendsto)
  filter_upwards [p.eventually m] with x hx using (hx.mp (sub_self _)).symm

-- Straighten the real curve over z = 0 at the same time as the two
-- coordinate axes. One of its real or imaginary projections is regular.
theorem exercise_3_2_8 {Φ : Base n → ℂ} (a : AnalyticAt ℂ Φ 0) (z : Φ 0 = 0)
    (law : ∀ᶠ q in 𝓝 (0:Base n), p113_l42 Φ ((q.1.2,q.1.1),Φ q) = q.2) :
    ∃ (h k : Space n × ℂ → ℂ) (Ψ : Base n → ℂ),
      AnalyticAt ℂ h 0 ∧ h 0 = 0 ∧ AnalyticAt ℂ k 0 ∧ k 0 = 0 ∧ AnalyticAt ℂ Ψ 0 ∧
      (∀ᶠ x in 𝓝 (0:Space n × ℂ), h (x.1,k x) = x.2 ∧ k (x.1,h x) = x.2) ∧
      (∀ᶠ x in 𝓝 (0:Space n × ℂ), Ψ ((x.1,0),x.2) = x.2 ∧ Ψ ((0,x.1),x.2) = x.2) ∧
      ∀ᶠ x in 𝓝 (0:Space n × ℂ), conj x.2 = Φ (p106_l42 x.1,x.2) ↔
        conj (h x) = Ψ (p106_l42 x.1,h x) := by
  let U (x : Z n) := Φ ((x.1,0),x.2)
  let B (x : Z n) := p113_l42 Φ ((x.1,0),x.2)
  have u : AnalyticAt ℂ U 0 := a.comp (x := (0 : Z n)) (f := fun x => ((x.1,(0 : Space n)),x.2)) ((analyticAt_fst.prod analyticAt_const).prod analyticAt_snd)
  have b : AnalyticAt ℂ B 0 :=
    (reflected_analytic a).comp (x := (0 : Z n)) (f := fun x => ((x.1,(0 : Space n)),x.2)) ((analyticAt_fst.prod analyticAt_const).prod analyticAt_snd)
  have u0 : U 0 = 0 := z
  have b0 : B 0 = 0 := by simp [B,p113_l42,show bar (0:Space n) = 0 by ext; simp [bar]]; exact z
  have ax : ∀ᶠ w in 𝓝 (0:ℂ), B (0,U (0,w)) = w := by
    have t : Tendsto (fun w : ℂ => ((0:Space n × Space n),w)) (𝓝 0) (𝓝 0) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    exact t.eventually law
  have bx : ∀ᶠ w in 𝓝 (0:ℂ), U (0,B (0,w)) = w := by
    have t : Tendsto (conj : ℂ → ℂ) (𝓝 0) (𝓝 0) := by simpa using! conjCLE.continuous.tendsto 0
    filter_upwards [t.eventually ax] with w hw
    have bz : bar (0:Space n) = 0 := by ext; simp [bar]
    simpa [U,B,p113_l42,bz] using congrArg (conj : ℂ → ℂ) hw
  let d := fderiv ℂ U 0 (0,1)
  obtain ⟨c,hc⟩ : ∃ c : ℂ, c*d + conj c ≠ 0 := by
    by_cases e : d = -1
    · refine ⟨I,?_⟩
      intro h
      have t := congrArg Complex.im h
      norm_num [e] at t
    exact ⟨1,by simpa [add_eq_zero_iff_eq_neg]⟩
  let h (x : Z n) := c * U x + conj c * B (0,U x)
  let H (x : Z n) := conj c * B x + c * U (0,B x)
  have h0 : h 0 = 0 := by simp [h,u0,show B (0,0) = 0 from b0]
  have H0 : H 0 = 0 := by simp [H,b0,show U (0,0) = 0 from u0]
  have ah : AnalyticAt ℂ h 0 := (analyticAt_const.mul u).add (analyticAt_const.mul
    ((show AnalyticAt ℂ B (0,U 0) by rwa [u0]).comp (f := fun x => ((0:Space n),U x)) (analyticAt_const.prod u)))
  have aH : AnalyticAt ℂ H 0 := (analyticAt_const.mul b).add (analyticAt_const.mul
    ((show AnalyticAt ℂ U (0,B 0) by rwa [b0]).comp (f := fun x => ((0:Space n),B x)) (analyticAt_const.prod b)))
  have nz : fderiv ℂ h 0 (0,1) ≠ 0 := by
    have l := (hasDerivAt_const (0:ℂ) (0:Space n)).prodMk (hasDerivAt_id' (0:ℂ))
    have dh := ah.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 l rfl
    have du := u.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 l rfl
    have db : HasDerivAt (fun w : ℂ => B (0,U (0,w))) 1 0 :=
      (hasDerivAt_id' _).congr_of_eventuallyEq ax
    have eq : fderiv ℂ h 0 (0,1) = c*d + conj c :=
      dh.unique (by simpa [Function.comp_def,h,d] using! (du.const_mul c).add (db.const_mul (conj c)))
    rwa [eq]
  obtain ⟨k,ak,k0,hk,kh⟩ := inverseHeight ah h0 nz
  let Q (x : Base n) := (x.1,k (x.1.1,x.2))
  let Ψ (x : Base n) := H (x.1.2,Φ (Q x))
  have q0 : Q 0 = 0 := Prod.ext rfl k0
  have aq : AnalyticAt ℂ Q 0 := analyticAt_fst.prod
    (ak.comp (f := fun x : Base n => (x.1.1,x.2)) (x := 0) ((analyticAt_fst.comp analyticAt_fst).prod analyticAt_snd))
  have pq : AnalyticAt ℂ (Φ ∘ Q) 0 := (show AnalyticAt ℂ Φ (Q 0) by rwa [q0]).comp aq
  have ap : AnalyticAt ℂ Ψ 0 :=
    (show AnalyticAt ℂ H (0,Φ (Q 0)) by rwa [q0,z]).comp (f := fun x : Base n => (x.1.2,Φ (Q x)))
      ((analyticAt_snd.comp analyticAt_fst).prod pq)
  refine ⟨h,k,Ψ,ah,h0,ak,k0,ap,hk.and kh,?_,?_⟩
  · have l : Tendsto (fun x : Z n => (x.1,k x)) (𝓝 0) (𝓝 0) := by
      simpa [k0] using! continuous_fst.continuousAt.tendsto.prodMk_nhds ak.continuousAt.tendsto
    have m : Tendsto (fun x : Z n => ((0,x.1),k (0,x.2))) (𝓝 0) (𝓝 (0:Base n)) := by
      have w : Tendsto (fun x : Z n => ((0:Space n),x.2)) (𝓝 0) (𝓝 0) :=
        tendsto_const_nhds.prodMk_nhds continuous_snd.continuousAt.tendsto
      have v : Tendsto k (𝓝 0) (𝓝 0) := by simpa [k0] using! ak.continuousAt.tendsto
      exact (tendsto_const_nhds.prodMk_nhds continuous_fst.continuousAt.tendsto).prodMk_nhds (v.comp w)
    have w : Tendsto (fun x : Z n => ((0:Space n),x.2)) (𝓝 0) (𝓝 0) :=
      tendsto_const_nhds.prodMk_nhds continuous_snd.continuousAt.tendsto
    have v : Tendsto k (𝓝 0) (𝓝 0) := by simpa [k0] using! ak.continuousAt.tendsto
    have tu : Tendsto U (𝓝 0) (𝓝 0) := by simpa [u0] using u.continuousAt.tendsto
    filter_upwards [hk,w.eventually hk,(tu.comp l).eventually bx,m.eventually law,
      (v.comp w).eventually ax] with x hx ex rx lx ax'
    constructor
    · change H (0,U (x.1,k x)) = x.2
      change U (0,B (0,U (x.1,k x))) = U (x.1,k x) at rx
      unfold H; rw [rx,add_comm]; exact hx
    change B (x.1,Φ ((0,x.1),k (0,x.2))) = k (0,x.2) at lx
    change B (0,U (0,k (0,x.2))) = k (0,x.2) at ax'
    change H (x.1,Φ ((0,x.1),k (0,x.2))) = x.2
    change h (0,k (0,x.2)) = x.2 at ex
    unfold H; rw [lx,add_comm]
    unfold h at ex; rw [ax'] at ex
    exact ex
  let P (x : Z n) := (x.1,conj (Φ (embed n x)))
  have tp : Tendsto P (𝓝 0) (𝓝 0) := by
    have g : ContinuousAt P 0 := continuousAt_fst.prodMk
      (conjCLE.continuousAt.comp ((show ContinuousAt Φ (embed n 0) by
        rw [map_zero]; exact a.continuousAt).comp (embed n).continuous.continuousAt))
    simpa [P,z] using! g.tendsto
  have dual (x : Z n) : conj (h x) = H (bar x.1,conj x.2) := by
    have bb : bar (bar x.1) = x.1 := by ext; simp [bar]
    have bz : bar (0:Space n) = 0 := by ext; simp [bar]
    simp [h,H,U,B,p113_l42,bb,bz]
  filter_upwards [kh,tp.eventually kh] with x kx ky
  change k (x.1,h (P x)) = (P x).2 at ky
  change _ ↔ conj (h x) = H (bar x.1,Φ (p106_l42 x.1,k (x.1,h x)))
  rw [kx]
  constructor
  · intro e; rw [← e,dual]
  intro e
  have q : conj (h x) = conj (h (P x)) := by
    rw [e,dual (P x)]
    simp [P,show embed n x = (p106_l42 x.1,x.2) from rfl]
  have r : x.2 = (P x).2 := kx.symm.trans ((congrArg (fun w => k (x.1,w))
    (conjCLE.injective q)).trans ky)
  simpa [P,show embed n x = (p106_l42 x.1,x.2) from rfl] using congrArg (conj : ℂ → ℂ) r
abbrev NormalizePolarizedAxes := @exercise_3_2_8

section AnalyticNormal

open Chapter02
open scoped ContDiff

-- The real graph parameters are (z, Re w). Complexification replaces
-- the first block by (z, ζ) and lets the real height vary in ℂ.
private def heightForm (n : ℕ) : RealForm (Space n × ℝ) (Base n) where
  e := (diagonalForm n).e.prodMap ofRealCLM
  π := (diagonalForm n).π.prodMap reCLM
  left := by
    intro x
    change ((diagonalForm n).π ((diagonalForm n).e x.1),((x.2 : ℂ)).re) = x
    rw [(diagonalForm n).left]
    rfl
  project := by
    intro z
    change ‖((diagonalForm n).e ((diagonalForm n).π z.1),(z.2.re : ℂ))‖ ≤ ‖z‖
    rw [Prod.norm_def,Prod.norm_def,Complex.norm_real,Real.norm_eq_abs]
    exact max_le_max ((diagonalForm n).project _) (abs_re_le_norm _)
  split := by
    intro z
    obtain ⟨y,e⟩ := (diagonalForm n).split z.1
    refine ⟨(y,z.2.im),Prod.ext e ?_⟩
    change z.2 = z.2.re + I * (z.2.im : ℂ)
    rw [mul_comm I,Complex.re_add_im]

private def heightFrame (n : ℕ) : Frame (heightForm n) ((Fin n ⊕ Fin n) ⊕ Unit) where
  v := Sum.elim (fun i => ((diagonalFrame n).v i,0)) (fun _ => (0,1))
  u := Sum.elim (fun i x => (diagonalFrame n).u i x.1) (fun _ x => x.2)
  c := Sum.elim (fun i => ((diagonalFrame n).c i).comp (ContinuousLinearMap.fst ℂ _ _))
    (fun _ => ContinuousLinearMap.snd ℂ _ _)
  expand := by
    intro x
    rw [Fintype.sum_sum_type]
    apply Prod.ext <;> simp [Prod.fst_sum,Prod.snd_sum]
    simpa using (diagonalFrame n).expand x.1
  trace := by
    rintro (i|i) x
    · exact (diagonalFrame n).trace i x.1
    · rfl

private lemma polarizeHeight {φ : Space n × ℝ → ℝ}
    (a : AnalyticAt ℝ φ 0) (z : φ 0 = 0) (flat : fderiv ℝ φ 0 = 0) :
    ∃ P : Base n → ℂ, AnalyticAt ℂ P 0 ∧ P 0 = 0 ∧ fderiv ℂ P 0 = 0 ∧
      ∀ᶠ x in 𝓝 (0 : Space n × ℝ), P (p106_l42 x.1,x.2) = φ x := by
  let A := heightForm n
  obtain ⟨P,ap,trace⟩ := (heightFrame n).local_extension ((ofRealCLM.analyticAt _).comp a)
  have origin : A.e 0 = 0 := map_zero _
  have eq : P ∘ A.e =ᶠ[𝓝 0] ofRealCLM ∘ φ := trace
  have h := eq.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp _ (ap.differentiableAt.restrictScalars ℝ) A.e.differentiableAt,
    ap.differentiableAt.fderiv_restrictScalars ℝ, A.e.fderiv, origin,
    fderiv_comp _ ofRealCLM.differentiableAt a.differentiableAt, flat] at h
  have van (x) : fderiv ℂ P 0 (A.e x) = 0 := by
    have hx := DFunLike.congr_fun h x
    simpa using hx
  have zero := eq.self_of_nhds
  change P (A.e 0) = (φ 0 : ℂ) at zero
  rw [origin,z,ofReal_zero] at zero
  refine ⟨P,by simpa using ap,zero,?_,trace⟩
  apply ContinuousLinearMap.ext
  intro w
  obtain ⟨y,split⟩ := A.split w
  rw [split,map_add,map_smul,van,van,smul_zero,zero_add]
  rfl

-- The unitary frame from Proposition 2.3.3 makes the last imaginary
-- axis transverse. Retraction along this axis recovers the very same
-- height function analytically, so its vanishing first jet is preserved.
private lemma analyticHeight {r : Point n → ℝ} {φ : Space n × ℝ → ℝ}
    (a : AnalyticAt ℝ r 0) (zero : r 0 = 0)
    (vertical : fderiv ℝ r 0 (0,I) ≠ 0)
    (graph : ∀ᶠ z in 𝓝 (0 : Point n), r z = 0 ↔ z.2.im = φ (z.1,z.2.re)) :
    AnalyticAt ℝ φ 0 := by
  let k := fderiv ℝ r 0 (0,I)
  have axis : fderiv ℝ r 0 (k⁻¹ • (0,I)) = 1 := by
    rw [map_smul,smul_eq_mul]
    exact inv_mul_cancel₀ vertical
  obtain ⟨T,t,tp,rt,_⟩ := retract_level a zero axis
  let P : Space n × ℝ →L[ℝ] Point n :=
    (ContinuousLinearMap.id ℝ _).prodMap ofRealCLM
  have d : AnalyticAt ℝ (T ∘ P) 0 :=
    (show AnalyticAt ℝ T (P 0) by rwa [map_zero]).comp (P.analyticAt 0)
  have s : Tendsto P (𝓝 0) (𝓝 0) := by simpa using P.continuous.tendsto 0
  have u : Tendsto (T ∘ P) (𝓝 0) (𝓝 0) := by simpa [tp] using d.continuousAt.tendsto
  have eq : φ =ᶠ[𝓝 0] fun x => (T (P x)).2.im := by
    filter_upwards [s.eventually rt,u.eventually graph] with x hx q
    obtain ⟨b,e⟩ := hx.2
    have h : (T (P x)).2.im = φ ((T (P x)).1,(T (P x)).2.re) := q.mp hx.1
    have fix : ((T (P x)).1,(T (P x)).2.re) = x := by
      rw [e]; simp [P,Complex.real_smul]
    rw [fix] at h
    exact h.symm
  exact ((imCLM.analyticAt _).comp (analyticAt_snd.comp d)).congr eq.symm

-- Multiply the complexified equation by 2i. Its derivative is simply
-- dω − dw since every first derivative of the height vanishes.
private lemma conjugateGraph {φ : Space n × ℝ → ℝ}
    (a : AnalyticAt ℝ φ 0) (z : φ 0 = 0) (flat : fderiv ℝ φ 0 = 0) :
    ∃ Φ : Base n → ℂ, AnalyticAt ℂ Φ 0 ∧ Φ 0 = 0 ∧
      (∀ v, fderiv ℂ Φ 0 v = v.2) ∧
      ∀ᶠ x in 𝓝 (0 : Point n), x.2.im = φ (x.1,x.2.re) ↔
        conj x.2 = Φ (p106_l42 x.1,x.2) := by
  obtain ⟨P,ap,p0,dp,trace⟩ := polarizeHeight a z flat
  let base := ContinuousLinearMap.fst ℂ (Base n) ℂ
  let w := (ContinuousLinearMap.snd ℂ _ _).comp base
  let height := ContinuousLinearMap.snd ℂ (Base n) ℂ
  let D := height - w
  let mid := ((ContinuousLinearMap.fst ℂ _ _).comp base).prod ((2:ℂ)⁻¹ • (w + height))
  let Q (x) := D x + 2 * I * P (mid x)
  have atMid : AnalyticAt ℂ P (mid 0) := by rwa [map_zero]
  have reg : AnalyticAt ℂ Q 0 :=
    (D.analyticAt _).add (analyticAt_const.mul (atMid.comp (mid.analyticAt 0)))
  have dQ : HasFDerivAt Q D 0 := by
    have d := D.hasFDerivAt.add
      ((atMid.differentiableAt.hasFDerivAt.comp 0 mid.hasFDerivAt).const_mul (2*I))
    rw [map_zero,dp,ContinuousLinearMap.zero_comp] at d
    have law : D + (2*I) • (0 : Base n × ℂ →L[ℂ] ℂ) = D := by
      apply ContinuousLinearMap.ext
      intro x
      change D x + (2*I) * 0 = D x
      rw [mul_zero,add_zero]
    erw [law] at d
    exact d
  have nz : fderiv ℂ Q 0 (0,1) ≠ 0 := by
    rw [dQ.fderiv]; simp [D,height,w,base]
  obtain ⟨Φ,b,h0,eq⟩ := p113_l35 reg (by simp [Q,p0]) nz
  have t : Tendsto (fun x => (x,Φ x)) (𝓝 0) (𝓝 0) := by
    simpa [h0] using! tendsto_id.prodMk_nhds b.continuousAt.tendsto
  have zero : Q ∘ (fun x => (x,Φ x)) =ᶠ[𝓝 0] fun _ => 0 := by
    filter_upwards [t.eventually eq] with x hx using hx.mpr rfl
  refine ⟨Φ,b,h0,?_,?_⟩
  · intro v
    have origin : HasFDerivAt Q D ((0 : Base n),Φ 0) := by rw [h0]; exact dQ
    have d := origin.comp 0 ((hasFDerivAt_id (𝕜 := ℂ) (0 : Base n)).prodMk
      b.differentiableAt.hasFDerivAt)
    have hv := DFunLike.congr_fun (d.unique (hasFDerivAt_zero_of_eventually_const _ zero)) v
    exact sub_eq_zero.mp hv
  · let diag := (embed n).prod (conjCLE.toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ _ _))
    let realPart := (ContinuousLinearMap.id ℝ (Space n)).prodMap reCLM
    have t₁ : Tendsto diag (𝓝 0) (𝓝 0) := by simpa using diag.continuous.tendsto 0
    have t₂ : Tendsto realPart (𝓝 0) (𝓝 0) := by simpa using realPart.continuous.tendsto 0
    filter_upwards [t₁.eventually eq,t₂.eventually trace] with x hx ex
    have mean : mid (diag x) = (p106_l42 x.1,(x.2.re : ℂ)) := by
      change (_, (2:ℂ)⁻¹ * (x.2 + conj x.2)) = _
      rw [add_conj,ofReal_mul,ofReal_ofNat,inv_mul_cancel_left₀ (by norm_num)]
      rfl
    have fact : Q (diag x) = 2 * I * ((φ (x.1,x.2.re) : ℂ) - x.2.im) := by
      unfold Q
      rw [mean,show P (p106_l42 x.1,x.2.re) = φ (x.1,x.2.re) from ex]
      change conj x.2 - x.2 + _ = _
      rw [← neg_sub,sub_conj,ofReal_mul,ofReal_ofNat]
      ring
    refine Iff.trans ?_ hx
    rw [fact,mul_eq_zero,or_iff_right (by simp),sub_eq_zero,ofReal_inj]
    exact eq_comm

theorem proposition_3_2_8 {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {M : Set E} {p : E}
    (dim : Module.finrank ℂ E = n+1) (analytic : Hypersurface ω M) (hp : p ∈ M) :
    ∃ (F : Point n ≃L[ℂ] E) (Φ : Base n → ℂ),
      (∀ x, ‖F x‖^2 = ‖euclid n x.1‖^2 + ‖x.2‖^2) ∧
      AnalyticAt ℂ Φ 0 ∧ Φ 0 = 0 ∧ (∀ v, fderiv ℂ Φ 0 v = v.2) ∧
      (∀ᶠ x in 𝓝 0, p + F x ∈ M ↔ conj x.2 = Φ (p106_l42 x.1,x.2)) ∧
      ∀ᶠ q in 𝓝 (0 : Base n), p113_l42 Φ ((q.1.2,q.1.1),Φ q) = q.2 := by
  obtain ⟨r,m,V,hV,o,d,level⟩ := analytic p hp
  have smooth : DefiningFunction ∞ M p r := ⟨m,V,hV,o,d.of_le (by simp),level⟩
  obtain ⟨F,φ,k,unitary,neg,slope,_,zero,flat,shape⟩ := hypersurfaceUnitaryGraph dim smooth
  let B := F.toContinuousLinearMap.restrictScalars ℝ
  let T := fun x => p + B x
  let R := r ∘ T
  have t0 : T 0 = p := by simp [T]
  have t : AnalyticAt ℝ T 0 := analyticAt_const.add (B.analyticAt 0)
  have dt : HasFDerivAt T B 0 := B.hasFDerivAt.const_add p
  have ar : AnalyticAt ℝ r (T 0) := by rw [t0]; exact (d.contDiffAt hV).analyticAt
  have aR : AnalyticAt ℝ R 0 := ar.comp t
  have r0 : R 0 = 0 := by
    rw [show R 0 = r (T 0) from rfl,t0]
    exact (level _ (mem_of_mem_nhds hV)).2.mp hp
  have vertical : fderiv ℝ R 0 (0,I) ≠ 0 := by
    rw [(ar.differentiableAt.hasFDerivAt.comp 0 dt).fderiv,t0]
    change fderiv ℝ r p (F (0,I)) ≠ 0
    simpa [slope] using neg.ne
  have nonzero : fderiv ℝ R 0 ≠ 0 := fun h => vertical (by rw [h]; rfl)
  have boundary : ∀ᶠ x in 𝓝 0, p + F x ∈ M ↔ R x = 0 := by
    filter_upwards [t.continuousAt.preimage_mem_nhds (show V ∈ 𝓝 (T 0) by rwa [t0])]
      with x hx using (level _ hx).2
  have chart : ∀ᶠ x in 𝓝 0, R x = 0 ↔ x.2.im = φ (x.1,x.2.re) := by
    filter_upwards [boundary,shape] with x hx sx using hx.symm.trans sx.1
  obtain ⟨Φ,b,h0,jet,matchGraph⟩ := conjugateGraph
    (analyticHeight aR r0 vertical chart) zero flat
  have graph : ∀ᶠ x in 𝓝 0, p + F x ∈ M ↔ conj x.2 = Φ (p106_l42 x.1,x.2) := by
    filter_upwards [shape,matchGraph] with x hx ex using hx.1.trans ex
  refine ⟨F,Φ,unitary,b,h0,jet,graph,(exercise_3_2_9_a_corrected b h0).mp ?_⟩
  -- Reality of the analytic defining equation gives the reflected
  -- inverse identity on a full neighborhood of the polarized origin.
  obtain ⟨U,sub,op,mem⟩ := _root_.mem_nhds_iff.mp
    (aR.eventually_analyticAt.and ((aR.fderiv.continuousAt.eventually_ne nonzero).and
      (graph.and boundary)))
  refine ⟨R,graph.self_of_nhds.mp (by simpa using hp),U,op.mem_nhds mem,op,
    fun x hx => (sub hx).1.contDiffAt.contDiffWithinAt,fun x hx => ?_⟩
  obtain ⟨_,nz,g,l⟩ := sub hx
  exact ⟨nz,g.symm.trans l⟩

abbrev PolarizedUnitaryNormalCoordinates := @proposition_3_2_8

end AnalyticNormal

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter03
