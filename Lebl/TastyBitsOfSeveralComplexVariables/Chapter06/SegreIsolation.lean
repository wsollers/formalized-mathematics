import Lebl.TastyBitsOfSeveralComplexVariables.Chapter06.Segre
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter02.Definers
import Mathlib.Analysis.Calculus.LocalExtr.Rolle

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
open Chapter01 Chapter02 Chapter03 Filter Set Metric Complex
open scoped Topology ContDiff ComplexConjugate
variable {n : ℕ} {p : Space n}

-- Rolle's theorem allows three distinct intermediate points. Compactness
-- keeps the obstruction uniform in the common direction of their chord.
private lemma isolateByJets (a b c : Space n → ℝ) (da : ContDiffAt ℝ 2 a p)
    (db : ContDiffAt ℝ 2 b p) (dc : ContDiffAt ℝ 2 c p)
    (stationary : ∀ v, fderiv ℝ c p v = 0)
    (positive : ∀ v ≠ 0, fderiv ℝ a p v = 0 → fderiv ℝ b p v = 0 →
      p058_l58 c p v v ≠ 0) :
    ∀ᶠ x in 𝓝 p, a x = a p → b x = b p → c x = c p → x = p := by
  have uniform : ∀ᶠ y in 𝓝 (p,p,p), ∀ v ∈ sphere (0 : Space n) 1,
      fderiv ℝ a y.1 v = 0 → fderiv ℝ b y.2.1 v = 0 → p058_l58 c y.2.2 v v ≠ 0 := by
    apply (isCompact_sphere _ _).eventually_forall_of_forall_eventually
    intro v hv
    have ne : v ≠ 0 := by intro e; simp [e] at hv
    let E := (Space n × Space n × Space n) × Space n
    have ca : ContinuousAt (fun y : E => fderiv ℝ a y.1.1 y.2) ((p,p,p),v) :=
      ((da.continuousAt_fderiv (by decide)).comp
        (continuousAt_fst.comp continuousAt_fst)).clm_apply continuousAt_snd
    have cb : ContinuousAt (fun y : E => fderiv ℝ b y.1.2.1 y.2) ((p,p,p),v) :=
      ((db.continuousAt_fderiv (by decide)).comp
        (continuousAt_fst.comp (continuousAt_snd.comp continuousAt_fst))).clm_apply continuousAt_snd
    have grad : ContDiffAt ℝ 1 (fderiv ℝ c) p := dc.fderiv_right (by decide)
    have cc : ContinuousAt (fun y : E => p058_l58 c y.1.2.2 y.2 y.2) ((p,p,p),v) :=
      (((grad.continuousAt_fderiv (by decide)).comp
        (continuousAt_snd.comp (continuousAt_snd.comp continuousAt_fst))).clm_apply
        continuousAt_snd).clm_apply continuousAt_snd
    by_cases u : fderiv ℝ a p v = 0
    · by_cases w : fderiv ℝ b p v = 0
      · exact (cc.eventually_ne (positive v ne u w)).mono fun _ h _ _ => h
      · exact (cb.eventually_ne w).mono fun _ h _ eq => (h eq).elim
    · exact (ca.eventually_ne u).mono fun _ h eq => (h eq).elim
  obtain ⟨A,ha,B,hb,cover⟩ := mem_nhds_prod_iff.mp uniform
  obtain ⟨Y,hy,Z,hz,pair⟩ := mem_nhds_prod_iff.mp hb
  have good := (((eventually_mem_set.mpr ha).and (eventually_mem_set.mpr hy)).and
    (eventually_mem_set.mpr hz)).and (((da.eventually (by simp)).and
    (db.eventually (by simp))).and (dc.eventually (by simp)))
  obtain ⟨ε,ep,inside⟩ := Metric.mem_nhds_iff.mp good
  filter_upwards [ball_mem_nhds p ep] with x hx
  intro ea eb ec
  by_contra ne
  let s := ‖x - p‖
  have hs : 0 < s := norm_pos_iff.mpr (sub_ne_zero.mpr ne)
  let v := s⁻¹ • (x - p)
  have unit : ‖v‖ = 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hs)]
    exact inv_mul_cancel₀ hs.ne'
  let L (t : ℝ) := p + t • v
  have origin : L 0 = p := by simp [L]
  have endpoint : L s = x := by simp [L,v,smul_smul,hs.ne']
  have small (t) (ht : t ∈ Icc 0 s) : L t ∈ ball p ε := by
    rw [mem_ball,dist_eq_norm,show L t - p = t • v by simp [L],norm_smul,unit,mul_one,
      Real.norm_eq_abs,abs_of_nonneg ht.1]
    exact ht.2.trans_lt (by simpa only [mem_ball,dist_eq_norm,s] using hx)
  have velocity (t : ℝ) : HasDerivAt L v t := by
    simpa [L] using ((hasDerivAt_id' t).smul_const v).const_add p
  have roll (f : Space n → ℝ) (equal : f x = f p)
      (reg : ∀ t ∈ Icc 0 s, ContDiffAt ℝ 2 f (L t)) :
      ∃ t ∈ Ioo 0 s, fderiv ℝ f (L t) v = 0 := by
    have jet (t) (ht : t ∈ Icc 0 s) : HasDerivAt (f ∘ L) (fderiv ℝ f (L t) v) t :=
      ((reg t ht).differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt t (velocity t)
    exact exists_hasDerivAt_eq_zero (f := f ∘ L) (f' := fun t => fderiv ℝ f (L t) v) hs
      (fun t ht => (jet t ht).continuousAt.continuousWithinAt) (by simp [origin,endpoint,equal])
      (fun t ht => jet t (Ioo_subset_Icc_self ht))
  obtain ⟨u,hu,first⟩ := roll a ea fun t ht => (inside (small t ht)).2.1.1
  obtain ⟨w,hw,second⟩ := roll b eb fun t ht => (inside (small t ht)).2.1.2
  obtain ⟨t,ht,third⟩ := roll c ec fun t ht => (inside (small t ht)).2.2
  let slope (y : ℝ) := fderiv ℝ c (L y) v
  have sub := Icc_subset_Icc (le_refl (0 : ℝ)) ht.2.le
  have deriv (y) (hy : y ∈ Icc 0 t) : HasDerivAt slope (p058_l58 c (L y) v v) y := by
    have grad : ContDiffAt ℝ 1 (fderiv ℝ c) (L y) :=
      (inside (small y (sub hy))).2.2.fderiv_right (by decide)
    have along := grad.differentiableAt_one.hasFDerivAt.comp_hasDerivAt y (velocity y)
    simpa [slope,Function.comp_def,p058_l58] using along.clm_apply (hasDerivAt_const y v)
  obtain ⟨l,hl,flat⟩ := exists_hasDerivAt_eq_zero (f := slope)
    (f' := fun y => p058_l58 c (L y) v v) ht.1
    (fun y hy => (deriv y hy).continuousAt.continuousWithinAt)
    (by simp [slope,origin,stationary,third]) (fun y hy => deriv y (Ioo_subset_Icc_self hy))
  have coords : (L u,L w,L l) ∈ A ×ˢ B :=
    ⟨(inside (small _ (Ioo_subset_Icc_self hu))).1.1.1,
      pair ⟨(inside (small _ (Ioo_subset_Icc_self hw))).1.1.2,
        (inside (small _ (sub (Ioo_subset_Icc_self hl)))).1.2⟩⟩
  exact cover coords v (by simpa [mem_sphere] using unit) first second flat


variable {r : Space n × Space n → ℂ} {ρ : Space n → ℝ} {U M : Set (Space n)}

-- Differentiate a real component of the polarization on an affine slice.
private lemma sliceJets (g : Space n → Space n × Space n)
    (L : Space n →L[ℝ] Space n × Space n) (linear : ∀ x, HasFDerivAt g L x)
    (C : ℂ →L[ℝ] ℝ) (a : AnalyticAt ℂ r (g p))
    (eq : ρ =ᶠ[𝓝 p] C ∘ r ∘ g) (v : Space n) :
    fderiv ℝ ρ p v = C (fderiv ℂ r (g p) (L v)) ∧
    p058_l58 ρ p v v = C (fderiv ℂ (fderiv ℂ r) (g p) (L v) (L v)) := by
  have first : (fun x => fderiv ℝ ρ x v) =ᶠ[𝓝 p]
      fun x => C (fderiv ℂ r (g x) (L v)) := by
    filter_upwards [eq.fderiv (𝕜 := ℝ),(linear p).continuousAt.eventually a.eventually_analyticAt]
      with x hx ar
    rw [hx,fderiv_comp _ C.differentiableAt
        ((ar.differentiableAt.restrictScalars ℝ).comp x (linear x).differentiableAt),
      fderiv_comp _ (ar.differentiableAt.restrictScalars ℝ) (linear x).differentiableAt,
      (linear x).fderiv,ContinuousLinearMap.fderiv,ar.differentiableAt.fderiv_restrictScalars ℝ]
    rfl
  refine ⟨first.self_of_nhds,?_⟩
  have smooth : ContDiffAt ℝ 2 ρ p := by
    have dg : ContDiff ℝ 2 g := by
      apply (contDiff_succ_iff_fderiv (n := 1)).mpr
      refine ⟨fun x => (linear x).differentiableAt,?_,?_⟩
      · simp
      · rw [show fderiv ℝ g = fun _ => L from funext fun x => (linear x).fderiv]
        exact contDiff_const
    exact (C.contDiff.contDiffAt.comp p
      ((a.contDiffAt.restrict_scalars ℝ).comp p dg.contDiffAt)).congr_of_eventuallyEq eq
  have grad : ContDiffAt ℝ 1 (fderiv ℝ ρ) p := smooth.fderiv_right (by decide)
  have left := grad.differentiableAt_one.hasFDerivAt.clm_apply (hasFDerivAt_const v p (𝕜 := ℝ))
  have jet := (a.fderiv.differentiableAt.restrictScalars ℝ).hasFDerivAt.comp p (linear p)
  let E := (ContinuousLinearMap.apply ℂ ℂ (L v)).restrictScalars ℝ
  have right := C.hasFDerivAt.comp p (E.hasFDerivAt.comp p jet)
  have same := left.unique (right.congr_of_eventuallyEq first)
  rw [a.fderiv.differentiableAt.fderiv_restrictScalars ℝ] at same
  simpa [p058_l58,E] using DFunLike.congr_fun same v


private lemma diffJets (a b : Space n → ℝ) (ha : ContDiffAt ℝ 2 a p)
    (hb : ContDiffAt ℝ 2 b p) (v : Space n) :
    fderiv ℝ (a-b) p v = fderiv ℝ a p v - fderiv ℝ b p v ∧
    p058_l58 (a-b) p v v = p058_l58 a p v v - p058_l58 b p v v := by
  have e : fderiv ℝ (a-b) =ᶠ[𝓝 p] fderiv ℝ a - fderiv ℝ b := by
    filter_upwards [ha.eventually (by simp), hb.eventually (by simp)] with x da db
    exact ((da.differentiableAt (by decide)).hasFDerivAt.sub
      (db.differentiableAt (by decide)).hasFDerivAt).fderiv
  refine ⟨DFunLike.congr_fun e.self_of_nhds v,?_⟩
  have first : ContDiffAt ℝ 1 (fderiv ℝ a) p := ha.fderiv_right (by decide)
  have second : ContDiffAt ℝ 1 (fderiv ℝ b) p := hb.fderiv_right (by decide)
  unfold p058_l58
  rw [e.fderiv_eq, (first.differentiableAt_one.hasFDerivAt.sub
    second.differentiableAt_one.hasFDerivAt).fderiv]
  rfl


private lemma traceDifference (H : Space n × Space n →L[ℂ] Space n × Space n →L[ℂ] ℂ)
    (v : Space n) :
    (H (p106_l42 v) (p106_l42 v)).re -
      (H (v,0) (v,0)).re - (H (0,bar v) (0,bar v)).re =
    ((H (p106_l42 v) (p106_l42 v)).re +
      (H (p106_l42 (I • v)) (p106_l42 (I • v))).re) / 2 := by
  let u : Space n × Space n := (v,0)
  let w : Space n × Space n := (0,bar v)
  have d : p106_l42 v = u + w := by simp [u,w,p106_l42]
  have j : p106_l42 (I • v) = I • (u-w) := by
    apply Prod.ext
    · simp [u,w,p106_l42]
    · funext i; simp [u,w,p106_l42,bar]
  change (H (p106_l42 v) (p106_l42 v)).re - (H u u).re - (H w w).re = _
  rw [d,j]
  simp [map_smul,smul_eq_mul]
  ring


/-- Exercise 6.8.5. Subtract the real parts of the two pure slices.
The residual Hessian on each direction is twice the Levi form. -/
theorem exercise_6_8_5 (h : p198_l20 U M ρ) (m : p ∈ M)
    (a : AnalyticOnNhd ℂ r (U ×ˢ p198_l25 U))
    (e : ∀ x ∈ U, r (x,bar x) = ρ x) (strong : leviTest true ρ p) :
    (p198_l35 U r p ∩ M : Set (Space n)) =ᶠ[𝓝 p] ({p} : Set (Space n)) := by
  obtain ⟨domain,d,level,_⟩ := h
  have base : p ∈ U ∧ ρ p = 0 := by rw [level] at m; exact m
  have smooth : ContDiffAt ℝ 2 ρ p := (d p base.1).contDiffAt
  have ar := a (p106_l42 p) ⟨base.1,reflect_mem base.1⟩
  let A (z : Space n) := (z,bar p)
  let B (z : Space n) := (p,bar z)
  let f (z) := (r (A z)).re
  let g (z) := (r (A z)).im
  have da (x) : HasFDerivAt A (ContinuousLinearMap.inl ℝ _ _) x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const (bar p) x)
  let J := (ContinuousLinearMap.inr ℝ (Space n) (Space n)).comp (conjugation n)
  have db (x) : HasFDerivAt B J x :=
    (hasFDerivAt_const p x).prodMk (conjugation n).hasFDerivAt
  have af : AnalyticAt ℂ (r ∘ A) p :=
    ar.comp (f := A) (analyticAt_id.prod analyticAt_const)
  have sf : ContDiffAt ℝ 2 f p :=
    reCLM.contDiff.contDiffAt.comp p (af.contDiffAt.restrict_scalars ℝ)
  have sg : ContDiffAt ℝ 2 g p :=
    imCLM.contDiff.contDiffAt.comp p (af.contDiffAt.restrict_scalars ℝ)
  have symm : f =ᶠ[𝓝 p] reCLM ∘ r ∘ B := by
    filter_upwards [domain.1.eventually_mem base.1] with z hz
    have flip := (exercise_6_8_4 domain a.differentiableOn (fun x hx => by
      rw [e x hx]; simp) hz base.1).1
    simpa only [conj_re] using! congrArg Complex.re flip
  have diagonal : r ∘ p106_l42 =ᶠ[𝓝 p] ofRealCLM ∘ ρ :=
    (domain.1.eventually_mem base.1).mono fun _ hz => e _ hz
  have realDiag : ρ =ᶠ[𝓝 p] reCLM ∘ r ∘ p106_l42 :=
    diagonal.mono fun _ hx => (congrArg Complex.re hx).symm
  have firstSlice (v) : (fderiv ℂ r (p106_l42 p) (v,0)) =
      ((fderiv ℝ ρ p v : ℂ) - I * (fderiv ℝ ρ p (I • v) : ℂ))/2 := by
    have j := (p108_l03 ar.differentiableAt v).2
    rw [diagonal.fderiv_eq,fderiv_comp _ ofRealCLM.differentiableAt
      (d p base.1).differentiableAt,ContinuousLinearMap.fderiv] at j
    exact j.symm
  have realJet (v) : fderiv ℝ f p v = fderiv ℝ ρ p v / 2 := by
    have j := (sliceJets A _ da reCLM ar (ρ := f) EventuallyEq.rfl v).1
    change _ = (fderiv ℂ r (p106_l42 p) (v,0)).re at j
    simpa [firstSlice] using j
  have imagJet (v) : fderiv ℝ g p v = -fderiv ℝ ρ p (I • v) / 2 := by
    have j := (sliceJets A _ da imCLM ar (ρ := g) EventuallyEq.rfl v).1
    change _ = (fderiv ℂ r (p106_l42 p) (v,0)).im at j
    simpa [firstSlice] using j
  have critical (v) : fderiv ℝ (ρ-f-f) p v = 0 := by
    rw [(diffJets (ρ-f) f (smooth.sub sf) sf v).1,(diffJets _ _ smooth sf v).1,realJet]
    ring
  have hess (v) : p058_l58 (ρ-f-f) p v v = 2 * (p066_l90 ρ p v v).re := by
    have diag (u) : p058_l58 ρ p u u =
        (fderiv ℂ (fderiv ℂ r) (p106_l42 p) (p106_l42 u) (p106_l42 u)).re :=
      (sliceJets p106_l42 (diagonalForm n).e (fun _ => (diagonalForm n).e.hasFDerivAt)
        reCLM ar realDiag u).2
    have one := (sliceJets A _ da reCLM ar (ρ := f) EventuallyEq.rfl v).2
    have two := (sliceJets B _ db reCLM ar symm v).2
    rw [(diffJets (ρ-f) f (smooth.sub sf) sf v).2,(diffJets _ _ smooth sf v).2,
      p068_l03,diag,diag]
    nth_rw 1 [one]
    rw [two]
    rw [show ∀ a b : ℝ, 2 * ((a+b)/4) = (a+b)/2 by intros; ring]
    exact traceDifference _ v
  have isolate := isolateByJets ρ g (ρ-f-f) smooth sg ((smooth.sub sf).sub sf) critical
    (fun v ne zero im => by
      rw [imagJet] at im
      have tangent : v ∈ p064_l110 ρ p := ⟨zero,by linarith⟩
      have pos : 0 < (p066_l90 ρ p v v).re := strong ⟨v,tangent⟩ ne
      rw [hess]
      positivity)
  have atCenter : r (p,bar p) = 0 := by rw [e p base.1,base.2]; simp
  filter_upwards [isolate] with x test
  apply propext
  constructor
  · rintro ⟨⟨_,fiber⟩,member⟩
    have value : ρ x = 0 := by rw [level] at member; exact member.2
    exact test (value.trans base.2.symm) (by simp [g,A,fiber,atCenter])
      (by simp [f,A,fiber,atCenter,value,base.2])
  · rintro rfl
    exact ⟨⟨base.1,atCenter⟩,m⟩
abbrev StrongSegreIsolation := @exercise_6_8_5


/-- Exercise 6.8.6. Restrict the disc to one coordinate neighborhood.
Segre isolation makes it constant there, hence on its entire domain. -/
theorem exercise_6_8_6
    (strong : ∀ q ∈ M, ∃ (W : Set (Space n)) (s : Space n → ℝ)
        (R : Space n × Space n → ℂ), q ∈ W ∧ p198_l20 W (W ∩ M) s ∧
        AnalyticOnNhd ℂ R (W ×ˢ p198_l25 W) ∧
        (∀ z ∈ W, R (z,bar z) = s z) ∧ leviTest true s q)
    {D : Set ℂ} {φ : ℂ → Space n} (domain : Chapter00.Domain D)
    (hol : DifferentiableOn ℂ φ D) (inside : MapsTo φ D M) :
    ∀ x ∈ D, ∀ y ∈ D, φ y = φ x := by
  intro x hx
  obtain ⟨W,s,R,base,definer,polar,eqn,positive⟩ := strong (φ x) (inside hx)
  have iso := exercise_6_8_5 definer ⟨base,inside hx⟩ polar eqn positive
  have cont := (hol.differentiableAt (domain.1.mem_nhds hx)).continuousAt
  obtain ⟨δ,dp,small⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (domain.1.mem_nhds hx) (cont.preimage_mem_nhds (definer.1.1.mem_nhds base)))
  have maps : MapsTo φ (ball x δ) W := fun _ ht => (small ht).2
  have sub : ball x δ ⊆ D := fun _ ht => (small ht).1
  have zero (t) (ht : t ∈ ball x δ) : R (φ t,bar (φ t)) = 0 := by
    have member : φ t ∈ W ∩ M := ⟨maps ht,inside (sub ht)⟩
    rw [definer.2.2.1] at member
    rw [eqn _ member.1,member.2]
    simp
  have fiber := proposition_6_8_4 ⟨isOpen_ball,isConnected_ball dp⟩ polar.differentiableOn
    (hol.mono sub) maps zero (mem_ball_self dp)
  have constant : φ =ᶠ[𝓝 x] fun _ => φ x := by
    filter_upwards [ball_mem_nhds x dp,cont.eventually iso] with t ht he
    have member : φ t ∈ p198_l35 W R (φ x) ∩ (W ∩ M) :=
      ⟨fiber ⟨t,ht,rfl⟩,maps ht,inside (sub ht)⟩
    exact (Iff.of_eq he).mp member
  exact fun _ hy => (hol.analyticOnNhd domain.1).eqOn_of_preconnected_of_eventuallyEq
    analyticOnNhd_const domain.2.isPreconnected hx constant hy
abbrev NoDiscInStronglyPseudoconvexHypersurface := @exercise_6_8_6


end Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
