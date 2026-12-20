import Lebl.GuideToCultivatingComplexAnalysis.Chapter06.Extremal
import Lebl.GuideToCultivatingComplexAnalysis.Chapter04.Roots
import Lebl.GuideToCultivatingComplexAnalysis.Chapter03.Entire

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter06
open Set Metric Filter Complex Chapter01 Chapter02 Chapter03 Chapter04 Chapter05
open scoped Topology
variable {U V : Set ℂ} {p q : ℂ} {f g : ℂ → ℂ}

def p157_l03 (U : Set ℂ) (p : ℂ) :=
  {f ∈ IntoDisc U | InjOn f U ∧ f p = 0}
abbrev Candidates := p157_l03

def p156_l14 (U : Set ℂ) (p : ℂ) (f : ℂ → ℂ) :=
  Biholomorphism f U disc ∧ f p = 0 ∧ ∃ r : ℝ, 0 < r ∧ deriv f p = r
abbrev RiemannMap := p156_l14

lemma center (hp : p ∈ U) (d : f ∈ IntoDisc U) (i : InjOn f U) :
    Shift (f p) ∘ f ∈ Candidates U p := by
  have b := (exercise_3_5_4_iii (d.2 hp)).1
  exact ⟨⟨fun z hz => (b.2.1 _ (d.2 hz)).comp z (d.1 z hz),b.1.mapsTo.comp d.2⟩,
    b.1.injOn.comp i d.2,(exercise_3_5_4_i (d.2 hp)).1⟩

theorem p157_l06 (p : ℂ) : Candidates univ p = ∅ := by
  apply not_nonempty_iff_eq_empty.mp
  rintro ⟨f,⟨d,m⟩,i,_⟩
  obtain ⟨a,h⟩ := boundedConstant (fun z => d z trivial) (M := 1)
    (fun z => (show ‖f z‖ < 1 from m (mem_univ z)).le)
  exact zero_ne_one (i (mem_univ 0) (mem_univ 1) ((h _).trans (h _).symm))
abbrev NoEntireCandidate := p157_l06

theorem p157_l11 (o : IsOpen U) (hp : p ∈ U) (n : q ∉ U)
    (d : Holomorphic g U) (k : ∀ z ∈ U, g z ^ 2 = z-q) :
    InjOn g U ∧ IsOpen (g '' U) ∧ (∀ x ∈ U, ∀ y ∈ U, g x ≠ -g y) ∧
      ∃ r : ℝ, 0 < r ∧ ∀ z ∈ U, r < ‖g z - (-g p)‖ := by
  have i : InjOn g U := fun x hx y hy e => sub_left_inj.mp
    ((k x hx).symm.trans ((congrArg (· ^ 2) e).trans (k y hy)))
  have a := injectiveOpen o d i
  have b (x) (hx : x ∈ U) (y) (hy : y ∈ U) (e : g x = -g y) : False := by
    have t := k x hx
    rw [e,neg_sq,k _ hy] at t
    have h : y = x := sub_left_inj.mp t
    subst y
    have j : g x = 0 := by linear_combination (norm := ring) e / 2
    exact n ((sub_eq_zero.mp (by simpa [j] using (k x hx).symm)) ▸ hx)
  refine ⟨i,a,b,?_⟩
  obtain ⟨r,t,s⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (a.mem_nhds (mem_image_of_mem g hp))
  refine ⟨r,t,fun z hz => lt_of_not_ge fun h => ?_⟩
  obtain ⟨y,hy,e⟩ := s (show -g z ∈ closedBall (g p) r from
    mem_closedBall_iff_norm.mpr (by rw [show -g z-g p = -(g z - -g p) by ring,norm_neg]; exact h))
  exact b _ hy _ hz e
abbrev AntipodalGap := @p157_l11

lemma boundedReciprocal (d : Holomorphic g U) (i : InjOn g U) {r : ℝ}
    (a : 0 < r) (s : ∀ z ∈ U, r < ‖g z-q‖) :
    (fun z => (r:ℂ)/(g z-q)) ∈ IntoDisc U ∧ InjOn (fun z => (r:ℂ)/(g z-q)) U := by
  have m (z) (hz : z ∈ U) := norm_pos_iff.mp (a.trans (s z hz))
  refine ⟨⟨fun z hz => (differentiableAt_const (r:ℂ)).div ((d z hz).sub_const _) (m z hz),
    fun z hz => ?_⟩,fun x hx y hy e => i hx hy (sub_left_inj.mp (show g x-q = g y-q from ?_))⟩
  · change ‖(r:ℂ)/(g z-q)‖ < 1
    rw [norm_div,norm_real,Real.norm_of_nonneg a.le,div_lt_one (a.trans (s z hz))]
    exact s z hz
  apply (mul_left_cancel₀ (ofReal_ne_zero.mpr a.ne' : (r:ℂ) ≠ 0))
  exact ((div_eq_div_iff (m x hx) (m y hy)).mp e).symm

theorem p157_l07 (hp : p ∈ U) (h : (interior Uᶜ).Nonempty) :
    (Candidates U p).Nonempty := by
  obtain ⟨a,w⟩ := h
  obtain ⟨r,t,s⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp w)
  obtain ⟨b,j⟩ := boundedReciprocal (g := id) (U := U) (q := a)
    (fun _ _ => differentiableAt_id) (injOn_id _) t (fun _ hz =>
      lt_of_not_ge fun u => s (mem_closedBall_iff_norm.mpr u) hz)
  exact ⟨_,center hp b j⟩
abbrev DiscOmissionSuffices := @p157_l07

theorem p157_l24 (u : PlaneDomain U) (hp : p ∈ U) (v : U ≠ univ) (k : HasRoots U 2) :
    (Candidates U p).Nonempty := by
  obtain ⟨q,n⟩ := nonempty_compl.mpr v
  obtain ⟨g,d,e⟩ := k (fun z => z-q) (fun _ _ => differentiableAt_fun_id.sub_const _)
    (fun _ hz => sub_ne_zero.mpr (fun e => n (e ▸ hz)))
  obtain ⟨i,_,_,r,a,s⟩ := p157_l11 u.1 hp n d e
  obtain ⟨b,j⟩ := boundedReciprocal d i a s
  exact ⟨_,center hp b j⟩
abbrev RootEmbedding := @p157_l24

theorem p157_l74 (h : q ∈ disc) : 2*Real.sqrt ‖q‖/(1+‖q‖) < 1 := by
  rw [div_lt_one (by positivity)]
  have n : Real.sqrt ‖q‖ ≠ 1 := by
    intro e
    nlinarith [show ‖q‖ < 1 from h,Real.sq_sqrt (norm_nonneg q)]
  nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr n),Real.sq_sqrt (norm_nonneg q)]
abbrev StrictImprovementFactor := @p157_l74

theorem p157_l29 (o : IsOpen U) (hp : p ∈ U) (k : HasRoots U 2)
    (a : f ∈ Candidates U p) (hq : q ∈ disc) (miss : q ∉ f '' U) :
    ∃ g, Holomorphic g U ∧ (∀ z ∈ U, g z^2 = Shift q (f z)) ∧ g p^2 = -q ∧
      ∃ h ∈ Candidates U p, h = Shift (g p) ∘ g ∧
        (1-(‖q‖:ℂ)^2)*deriv f p = 2*g p*(1-(‖g p‖:ℂ)^2)*deriv h p ∧
        ‖deriv f p‖ = 2*Real.sqrt ‖q‖/(1+‖q‖)*‖deriv h p‖ ∧ ‖deriv f p‖ < ‖deriv h p‖ := by
  obtain ⟨⟨d,m⟩,i,z⟩ := a
  have b := (exercise_3_5_4_iii hq).1
  obtain ⟨g,D,e⟩ := k (Shift q ∘ f) (fun x hx => (b.2.1 _ (m hx)).comp x (d x hx))
    (fun x hx w => miss ⟨x,hx,b.1.injOn (m hx) hq (w.trans (exercise_3_5_4_i hq).1.symm)⟩)
  have r : g p^2 = -q := by rw [e p hp,Function.comp_apply,z,(exercise_3_5_4_i hq).2.1]
  have G : MapsTo g U disc := by
    intro x hx
    have l : ‖g x‖^2 < 1 := by rw [← norm_pow,e _ hx]; exact b.1.mapsTo (m hx)
    change ‖g x‖ < 1; nlinarith
  have j : InjOn g U := fun x hx y hy w => i hx hy (b.1.injOn (m hx) (m hy)
    ((e _ hx).symm.trans ((congrArg (· ^ 2) w).trans (e _ hy))))
  let h := Shift (g p) ∘ g
  have t : h ∈ Candidates U p := center hp ⟨D,G⟩ j
  have l : deriv g p = (1-(‖g p‖:ℂ)^2)*deriv h p := by
    have E : g =ᶠ[𝓝 p] Shift (-g p) ∘ h :=
      (o.eventually_mem hp).mono fun x hx => (undo (G hp) (G hx)).symm
    rw [E.deriv_eq,deriv_comp p ((exercise_3_5_4_iii (negDisc (G hp))).1.2.1 _ (t.1.2 hp))
      (t.1.1 p hp),t.2.2,(exercise_3_5_4_i (negDisc (G hp))).2.2.1,norm_neg]
  have L : (1-(‖q‖:ℂ)^2)*deriv f p = 2*g p*(1-(‖g p‖:ℂ)^2)*deriv h p := by
    have E : (fun x => g x ^ 2) =ᶠ[𝓝 p] Shift q ∘ f := (o.eventually_mem hp).mono e
    have B := E.deriv_eq
    erw [deriv_comp p (b.2.1 _ (m hp)) (d p hp),z,(exercise_3_5_4_i hq).2.2.1,
      ((D p hp).hasDerivAt.pow 2).deriv,l] at B
    simpa [mul_assoc] using B.symm
  refine ⟨g,D,e,r,h,t,rfl,L,?_⟩
  have sq : ‖g p‖^2 = ‖q‖ := by rw [← norm_pow,r,norm_neg]
  have v : 0 < 1-‖q‖ := sub_pos.mpr hq
  have w : 0 < 1-‖q‖^2 := by nlinarith [show ‖q‖ < 1 from hq,norm_nonneg q]
  have E := congrArg norm L
  simp only [norm_mul,← ofReal_pow,← ofReal_one,← ofReal_sub,sq,norm_real,
    Real.norm_of_nonneg v.le,Real.norm_of_nonneg w.le,norm_ofNat] at E
  have R : ‖deriv f p‖ = 2*Real.sqrt ‖q‖/(1+‖q‖)*‖deriv h p‖ := by
    rw [show Real.sqrt ‖q‖ = ‖g p‖ by rw [← sq,Real.sqrt_sq (norm_nonneg _)]]
    rw [div_mul_eq_mul_div,eq_div_iff (by positivity)]
    apply mul_left_cancel₀ v.ne'
    linear_combination E
  exact ⟨R,R.trans_lt (mul_lt_of_lt_one_left
    (norm_pos_iff.mpr (lemma_5_6_1 o t.1.1 t.2.1 _ hp)) (p157_l74 hq))⟩
abbrev ImproveMissingValue := @p157_l29

theorem p158_l03 (u : PlaneDomain U) (hp : p ∈ U) (v : U ≠ univ) (k : HasRoots U 2) :
    ∃ F : ℕ → ℂ → ℂ, (∀ n, F n ∈ Candidates U p) ∧ ∃ f ∈ Candidates U p,
      CompactLimit F f U ∧ Tendsto (fun n => ‖deriv (F n) p‖) atTop (𝓝 (sSup (slopes (Candidates U p) p))) ∧
      ‖deriv f p‖ = sSup (slopes (Candidates U p) p) ∧ Biholomorphism f U disc := by
  obtain ⟨g,a⟩ := p157_l24 u hp v k
  obtain ⟨F,m,f,l,b,n,e,H⟩ := maximalSequence u hp
    (show Candidates U p ⊆ IntoDisc U from fun _ h => h.1)
    ⟨g,a,lemma_5_6_1 u.1 a.1.1 a.2.1 _ hp⟩
  have d := fun j => (m j).1.1
  have i := (corollary_5_4_9 u.1 u.2.isPreconnected d l (fun j => (m j).2.1)).resolve_right
    (notConstant u.1 hp n)
  have z : f p = 0 := tendsto_nhds_unique (pointLimit l hp)
    (tendsto_const_nhds.congr' (Eventually.of_forall fun j => (m j).2.2.symm))
  have c : f ∈ Candidates U p := ⟨b,i,z⟩
  have s : f '' U = disc := by
    refine Subset.antisymm b.2.image_subset fun q hq => ?_
    by_contra miss
    obtain ⟨_,_,_,_,h,t,_,_,_,r⟩ := p157_l29 u.1 hp k c hq miss
    exact r.not_ge (H h t)
  exact ⟨F,m,f,c,l,e ▸ (pointLimit (derivativeLimit u.1 d l) hp).norm,e,
    s ▸ (theorem_5_6_3 u.1 b.1 i).2.2⟩
abbrev ExtremalExistsAndCovers := @p158_l03

def align (f : ℂ → ℂ) (p : ℂ) :=
  fun z => ((‖deriv f p‖:ℂ)/deriv f p) * Shift (f p) (f z)

theorem p158_l21 (o : IsOpen U) (hp : p ∈ U) (a : Biholomorphism f U disc) :
    RiemannMap U p (align f p) := by
  have h := a.1.mapsTo hp
  have n := lemma_5_6_1 o a.2.1 a.1.injOn p hp
  let c := (‖deriv f p‖:ℂ)/deriv f p
  have r : ‖c‖ = 1 := by simp [c,norm_div,norm_ne_zero_iff.mpr n]
  have e : 0 < 1-‖f p‖^2 := sub_pos.mpr (pow_lt_one₀ (norm_nonneg _) h (by decide))
  refine ⟨composeBio (composeBio a (exercise_3_5_4_iii h).1) (Chapter03.rotation r),
    by simp [align,(exercise_3_5_4_i h).1],‖deriv f p‖/(1-‖f p‖^2),
    div_pos (norm_pos_iff.mpr n) e,?_⟩
  have D := ((((exercise_3_5_4_iii h).1.2.1 _ h).hasDerivAt.comp p
    (a.2.1 p hp).hasDerivAt).const_mul c).deriv
  rw [(exercise_3_5_4_i h).2.2.2] at D
  refine D.trans ?_
  unfold c
  push_cast
  field_simp
  <;> ring
abbrev NormalizeCoordinates := @p158_l21

lemma inverseBio (a : Biholomorphism f U V) :
    ∃ g, Biholomorphism g V U ∧ InvOn g f U V := by
  obtain ⟨b,d,g,i,t⟩ := a
  exact ⟨g,⟨⟨i.1.mapsTo b.surjOn,i.2.injOn,i.1.surjOn b.mapsTo⟩,t,f,⟨i.2,i.1⟩,d⟩,i⟩

theorem p156_l24 (o : IsOpen U) (hp : p ∈ U) (a : Biholomorphism f U disc) (z : f p = 0)
    (b : g ∈ IntoDisc U) (t : g p = 0) : ‖deriv g p‖ ≤ ‖deriv f p‖ := by
  obtain ⟨h,c,k⟩ := inverseBio a
  have j : h 0 = p := z ▸ k.1 hp
  have d : Holomorphic (g ∘ h) disc := fun x hx => (b.1 _ (c.1.mapsTo hx)).comp x (c.2.1 x hx)
  have l := (lemma_3_5_1 d (b.2.comp c.1.mapsTo) (by simp [j,t])).2.1
  have e := (p035_l26 o a.2.1 c.2.1 a.1.mapsTo k.1 hp).1
  rw [z] at e
  rw [deriv_comp _ (b.1 _ (c.1.mapsTo zeroDisc)) (c.2.1 _ zeroDisc),j,norm_mul] at l
  have t := mul_le_mul_of_nonneg_right l (norm_nonneg (deriv f p))
  rw [mul_assoc,← norm_mul,e,norm_one,mul_one,one_mul] at t
  exact t
abbrev NormalizedSlopeMaximum := @p156_l24

theorem exercise_6_3_1 (o : IsOpen U) (hp : p ∈ U) (a : RiemannMap U p f)
    (b : RiemannMap U p g) : EqOn f g U := by
  obtain ⟨A,z,r,u,v⟩ := a
  obtain ⟨B,t,s,w,y⟩ := b
  have e := le_antisymm (p156_l24 o hp A z ⟨B.2.1,B.1.mapsTo⟩ t)
    (p156_l24 o hp B t ⟨A.2.1,A.1.mapsTo⟩ z)
  simp [v,y,Real.norm_of_nonneg u.le,Real.norm_of_nonneg w.le] at e
  have l : deriv g p = deriv f p := by rw [v,y,e]
  obtain ⟨h,c,k⟩ := inverseBio A
  have j : h 0 = p := z ▸ k.1 hp
  have D := composeBio c B
  have H : deriv (g ∘ h) 0 = 1 := by
    rw [deriv_comp _ (B.2.1 _ (c.1.mapsTo zeroDisc)) (c.2.1 _ zeroDisc),j,l,mul_comm,← z]
    exact (p035_l26 o A.2.1 c.2.1 A.1.mapsTo k.1 hp).1
  obtain ⟨θ,q⟩ := (lemma_3_5_1 D.2.1 D.1.mapsTo (by simp [j,t])).2.2
    (.inr (by rw [H,norm_one]))
  have E : exp (θ*I) = 1 := by
    have hD := ((hasDerivAt_id' (0:ℂ)).const_mul (exp (θ*I))).congr_of_eventuallyEq
      (show (g ∘ h) =ᶠ[𝓝 0] fun x => exp (θ*I)*x from (discOpen.eventually_mem zeroDisc).mono q)
    simpa [H] using hD.deriv.symm
  intro x hx
  simpa [k.1 hx,E] using (q (f x) (A.1.mapsTo hx)).symm
abbrev UniqueNormalizedMap := @exercise_6_3_1

theorem remark_6_3_4 (u : PlaneDomain U) (v : U ≠ univ) :
    (HasRoots U 2 → Biholomorphic U disc) ∧ (Simply U ↔ HasRoots U 2) := by
  refine ⟨fun k => ?_,p102_l60 u (by decide)⟩
  obtain ⟨p,hp⟩ := u.2.nonempty
  obtain ⟨_,_,f,_,_,_,_,b⟩ := p158_l03 u hp v k
  exact ⟨f,b⟩
abbrev SquareRootsSuffice := @remark_6_3_4

theorem theorem_6_3_1 (s : Simply U) (v : U ≠ univ) (hp : p ∈ U) :
    ∃ f, RiemannMap U p f ∧ ∀ g, RiemannMap U p g → EqOn f g U := by
  obtain ⟨a,h⟩ := remark_6_3_4 s.1 v
  obtain ⟨f,b⟩ := a (h.mp s)
  have w := p158_l21 s.1.1 hp b
  exact ⟨_,w,fun _ => exercise_6_3_1 s.1.1 hp w⟩
abbrev RiemannMapping := @theorem_6_3_1

end Lebl.GuideToCultivatingComplexAnalysis.Chapter06
