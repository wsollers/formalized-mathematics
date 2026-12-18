import Lebl.GuideToCultivatingComplexAnalysis.Chapter10.Sheets

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter10
open Set Filter Metric Chapter01 Chapter02 Chapter04 Chapter05 Chapter06
open scoped Topology
variable {U V W : Set ℂ} {f g h : ℂ → ℂ} {x p : ℂ}

def LiftAt (h : ℂ → ℂ) (U : Set ℂ) (f : ℂ → ℂ) (p : ℂ) (g : ℂ → ℂ) :=
  AnalyticAt ℂ g p ∧ g p ∈ U ∧ h ∘ g =ᶠ[𝓝 p] f

lemma Cover.transport (c : Cover h U V) (w : IsOpen W) (d : Holomorphic f W)
    (m : MapsTo f W V) : Transport W (LiftAt h U f) := by
  intro p hp
  obtain ⟨B,b,a,_,s⟩ := c.split _ (m hp)
  let T := W ∩ f ⁻¹' B
  have o : IsOpen T := (show ContinuousOn f W from
    fun z hz => (d z hz).continuousAt.continuousWithinAt).isOpen_inter_preimage w b.1
  refine ⟨T,o.mem_nhds ⟨hp,a⟩,?_⟩
  rintro y hy g ⟨A,k,e⟩
  have eq : h (g y) = f y := e.self_of_nhds
  obtain ⟨q,u,j⟩ := s _ k (by rw [eq]; exact hy.2)
  have D : Holomorphic (q ∘ f) T := fun z hz => (u.1 _ hz.2).comp z (d z hz.1)
  have E : EqOn (h ∘ (q ∘ f)) f T := fun z hz => u.2.2 _ hz.2
  rw [eq] at j
  exact ⟨q ∘ f,c.equalNear A.continuousAt (D y hy).continuousAt k j.symm
    (e.trans (E.eventuallyEq_of_mem (o.mem_nhds hy)).symm),
    fun z hz => ⟨analytic o D _ hz,analytic o D _ hz,u.2.1 hz.2,
      E.eventuallyEq_of_mem (o.mem_nhds hz)⟩⟩

theorem proposition_10_2_11 (c : Cover f U V) (v : PlaneDomain V)
    (hx : x ∈ U) (e : f x = p) :
    ∃ B g, Unrestricted V B p g ∧ Branch f U B g ∧ g p = x ∧
      ∀ γ : Trace, γ 0 = p → InSet V γ →
        ∃ F, Continues B g γ F ∧ LiftAt f U id (γ 1) (F 1) := by
  subst p
  obtain ⟨B,b,j,i,s⟩ := c.split _ (c.maps hx)
  obtain ⟨g,u,l⟩ := s _ hx j
  have K (γ : Trace) (e : γ 0 = f x) (m : InSet V γ) :
      ∃ F, GermPath g γ F ∧ LiftAt f U id (γ 1) (F 1) := by
    have y : γ 0 ∈ B := e.symm ▸ j
    have A := analytic b.1 u.1 _ y
    exact (c.transport v.1 (fun _ _ => differentiableAt_id) (mapsTo_id : MapsTo id V V)).follow
      m A ⟨A,u.2.1 y,(b.1.eventually_mem y).mono fun _ hz => u.2.2 _ hz⟩
  refine ⟨B,g,⟨v,b,i,j,u.1,fun γ e m => ?_⟩,u,l,fun γ e m => ?_⟩
  · obtain ⟨F,a,_⟩ := K γ e m; exact ⟨F,a⟩
  obtain ⟨F,a,t⟩ := K γ e m
  exact ⟨F,(p224_l14 (b.1.mem_nhds (e.symm ▸ j))).mpr a,t⟩
abbrev ContinueChosenInverseSheet := @proposition_10_2_11

lemma Cover.lift (c : Cover h U V) (w : Simply W) (d : Holomorphic f W)
    (m : MapsTo f W V) (hp : p ∈ W) (hx : x ∈ U) (j : h x = f p) :
    ∃ g, Holomorphic g W ∧ MapsTo g W U ∧ EqOn (h ∘ g) f W ∧ g p = x := by
  obtain ⟨B,b,i,_,s⟩ := c.split _ (c.maps hx)
  obtain ⟨q,u,t⟩ := s _ hx i
  rw [j] at i t
  have A := (analytic b.1 u.1 _ i).comp (analytic w.1.1 d p hp)
  have k : LiftAt h U f p (q ∘ f) := ⟨A,u.2.1 i,by
    filter_upwards [(d _ hp).continuousAt.eventually (b.1.eventually_mem i)] with z hz
    exact u.2.2 _ hz⟩
  have H (γ : Trace) (e : γ 0 = p) (a : InSet W γ) :=
    (c.transport w.1.1 d m).follow a (f := q ∘ f) (by rwa [e]) (by rwa [e])
  obtain ⟨g,D,E,T⟩ := p229_l06 w.1 (p229_l11 w) hp (f := q ∘ f) (fun γ e a => by
    obtain ⟨F,r,_⟩ := H γ e a; exact ⟨F,r⟩)
  have eq (z) (hz : z ∈ W) : g z ∈ U ∧ h (g z) = f z := by
    obtain ⟨γ,l,r,a⟩ := connect w.1 hp hz
    obtain ⟨F,b,_,v,y⟩ := H γ l a
    rw [← r,(T γ l a F b).self_of_nhds]
    exact ⟨v,y.self_of_nhds⟩
  exact ⟨g,D,fun _ hz => (eq _ hz).1,fun _ hz => (eq _ hz).2,E.self_of_nhds.trans t⟩

theorem p229_l20 (u : PlaneDomain U) (v : IsOpen V) (d : Holomorphic f U)
    (m : MapsTo f U V) (a : Branch f U V g) :
    IsOpen (g '' V) ∧ (∀ x ∈ U, x ∈ g '' V ↔ g (f x) = x) ∧ g '' V = U := by
  have o := injectiveOpen v a.1 a.inj
  have eq (x) (hx : x ∈ U) : x ∈ g '' V ↔ g (f x) = x :=
    ⟨a.left,fun e => ⟨_,m hx,e⟩⟩
  refine ⟨o,eq,Subset.antisymm a.2.1.image_subset ?_⟩
  obtain ⟨p,hp⟩ := u.2.1
  apply u.2.2.subset_of_closure_inter_subset o ⟨_,a.2.1 (m hp),mem_image_of_mem _ (m hp)⟩
  rintro x ⟨h,k⟩
  apply (eq _ k).mpr
  by_contra n
  have c := ((a.1 _ (m k)).comp x (d x k)).continuousAt
  have t : ∀ᶠ z in 𝓝 x, g (f z) ≠ z := by
    filter_upwards [(c.sub continuousAt_id).eventually_ne (sub_ne_zero.mpr n)] with z hz
    exact sub_ne_zero.mp hz
  obtain ⟨z,r,s⟩ := ((mem_closure_iff_frequently.mp h).and_eventually t).exists
  exact s (a.left r)
abbrev GlobalSectionFillsConnectedSource := @p229_l20

theorem corollary_10_2_15 (u : PlaneDomain U) (v : Simply V) (c : Cover f U V) :
    Biholomorphism f U V := by
  obtain ⟨x,hx⟩ := u.2.1
  obtain ⟨g,d,m,e,_⟩ := c.lift v (f := id) (fun _ _ => differentiableAt_id) mapsTo_id
    (c.maps hx) hx rfl
  obtain ⟨_,b,H⟩ := p229_l20 u v.1.1 c.hol c.maps (g := g) ⟨d,m,fun _ hz => e hz⟩
  have l : LeftInvOn g f U := fun z hz => (b z hz).mp (by rwa [H])
  exact ⟨⟨c.maps,l.injOn,c.onto⟩,c.hol,g,⟨l,fun _ hz => e hz⟩,d⟩
abbrev CoverOverSimplyConnectedBase := @corollary_10_2_15

def p229_l28 (f : ℂ → ℂ) (U V : Set ℂ) := Simply U ∧ Cover f U V
abbrev Universal := p229_l28

-- A lift between two covers is evenly covered, even before proving it is onto.
lemma Cover.factor (c : Cover h U V) (a : Cover f W V) (u : PlaneDomain U)
    (n : W.Nonempty) (d : Holomorphic g W) (m : MapsTo g W U)
    (e : EqOn (h ∘ g) f W) : Cover g W U := by
  have K (x) (hx : x ∈ U) :
      ∃ T, PlaneDomain T ∧ x ∈ T ∧ T ⊆ U ∧ SplitOver g W T := by
    obtain ⟨B,b,j,_,s⟩ := a.split _ (c.maps hx)
    obtain ⟨r,l,k⟩ := Metric.mem_nhds_iff.mp ((u.1.eventually_mem hx).and
      ((c.hol _ hx).continuousAt.eventually (b.1.eventually_mem j)))
    have t := ballDomain x l
    have y : ball x r ⊆ U := fun _ hz => (k hz).1
    refine ⟨_,t,mem_ball_self l,y,fun z hz v => ?_⟩
    obtain ⟨q,w,Q⟩ := s z hz (by rw [← e hz]; exact (k v).2)
    have M : MapsTo (q ∘ h) (ball x r) W := fun _ hu => w.2.1 (k hu).2
    have A : Holomorphic (q ∘ h) (ball x r) := fun p hp =>
      (w.1 _ (k hp).2).comp p (c.hol _ (y hp))
    have J : (q ∘ h) (g z) = z := by rw [← e hz] at Q; exact Q
    refine ⟨q ∘ h,⟨A,M,?_⟩,J⟩
    have L : EqOn (g ∘ (q ∘ h)) id (ball x r) := by
      apply c.unique t (fun p hp => (d _ (M hp)).comp p (A _ hp))
        (fun _ _ => differentiableAt_id) (m.comp M) _ v (congrArg g J)
      exact fun p hp => (e (M hp)).trans (w.2.2 _ (k hp).2)
    exact fun p hp => L hp
  have localImage (x) (hx : x ∈ U) :
      ∀ᶠ z in 𝓝 x, z ∈ g '' W ↔ x ∈ g '' W := by
    obtain ⟨T,t,y,_,s⟩ := K x hx
    have fill {z} (hz : z ∈ T) (i : z ∈ g '' W) : T ⊆ g '' W := by
      obtain ⟨r,hr,rfl⟩ := i
      obtain ⟨q,j,_⟩ := s r hr hz
      exact fun w hw => ⟨q w,j.2.1 hw,j.2.2 _ hw⟩
    filter_upwards [t.1.eventually_mem y] with z hz
    exact ⟨fun i => fill hz i y,fun i => fill y i hz⟩
  obtain ⟨z,hz⟩ := n
  have o : IsOpen (g '' W) := isOpen_iff_mem_nhds.mpr fun x hx =>
    (localImage x (m.image_subset hx)).mono fun y i => i.mpr hx
  refine ⟨a.1,u.1,d,m,u.2.2.subset_of_closure_inter_subset o
    ⟨_,m hz,mem_image_of_mem _ hz⟩ ?_,K⟩
  rintro x ⟨j,k⟩
  obtain ⟨y,h,i⟩ := ((mem_closure_iff_frequently.mp j).and_eventually (localImage _ k)).exists
  exact i.mp h

theorem corollary_10_2_16 (u : PlaneDomain U) (c : Cover h U V) (a : Universal f W V) :
    ∃ g, Cover g W U ∧ EqOn f (h ∘ g) W := by
  obtain ⟨p,hp⟩ := a.1.1.2.1
  obtain ⟨x,hx,j⟩ := c.onto (a.2.maps hp)
  obtain ⟨g,d,m,e,_⟩ := c.lift a.1 a.2.hol a.2.maps hp hx j
  exact ⟨g,c.factor a.2 u a.1.1.2.1 d m e,e.symm⟩
abbrev UniversalFactorsThroughCover := @corollary_10_2_16
abbrev exercise_10_2_12 := @corollary_10_2_16
abbrev LiftUniversalProjection := @exercise_10_2_12

theorem corollary_10_2_17 (a : Universal f W V) (b : Universal h U V) :
    ∃ g, Biholomorphism g W U ∧ EqOn f (h ∘ g) W := by
  obtain ⟨g,c,e⟩ := corollary_10_2_16 b.1.1 b.2 a
  exact ⟨g,corollary_10_2_15 a.1.1 b.1 c,e⟩
abbrev UniversalCoverUniqueness := @corollary_10_2_17
abbrev exercise_10_2_13 := @corollary_10_2_17
abbrev IsomorphismOverBase := @exercise_10_2_13

theorem exercise_10_2_16 (u : PlaneDomain U) (c : Cover f U U) (n : ¬InjOn f U)
    (a : Universal g W U) (x) (hx : x ∈ U) : {z ∈ W | g z = x}.Infinite := by
  classical
  rw [Set.InjOn] at n
  push_neg at n
  obtain ⟨y,hy,z,hz,r,l⟩ := n
  obtain ⟨p,hp,e⟩ := a.2.onto (c.maps hy)
  have lift (t) (ht : t ∈ U) (j : f t = g p) :
      ∃ h, Cover h W U ∧ EqOn (f ∘ h) g W ∧ h p = t := by
    obtain ⟨h,d,m,i,b⟩ := c.lift a.1 a.2.hol a.2.maps hp ht j
    exact ⟨h,c.factor a.2 u a.1.1.2.1 d m i,i,b⟩
  obtain ⟨h,b,k,H⟩ := lift y hy e.symm
  obtain ⟨j,v,m,J⟩ := lift z hz (r.symm.trans e.symm)
  have neq (w) (hw : w ∈ W) : h w ≠ j w := by
    intro t
    exact l (H.symm.trans (((c.unique a.1.1 b.hol v.hol b.maps (k.trans m.symm) hw t) hp).trans J))
  obtain ⟨φ,B,E⟩ := corollary_10_2_17 (show Universal h W U from ⟨a.1,b⟩) a
  let S := fun q => {t ∈ W | g t = q}
  have large (N : ℕ) : ∀ q ∈ U, (S q).Finite → N ≤ (S q).ncard := by
    induction N with
    | zero => exact fun _ _ _ => Nat.zero_le _
    | succ N ih =>
      intro q hq fin
      obtain ⟨w,hw,t⟩ := a.2.onto hq
      let T := {r ∈ W | h r = h w}
      have i : T ⊆ S q := fun r hr => ⟨hr.1,(k hr.1).symm.trans
        ((congrArg f hr.2).trans ((k hw).trans t))⟩
      obtain ⟨r,hr,a'⟩ := b.onto (v.maps hw)
      have y : T ⊂ S q := ⟨i,fun sub => neq w (hw) ((sub (show r ∈ S q from
        ⟨hr,(k hr).symm.trans ((congrArg f a').trans ((m hw).trans t))⟩)).2.symm.trans a')⟩
      have e : φ '' T = S (h w) := by
        ext z
        constructor
        · rintro ⟨s,hs,rfl⟩
          exact ⟨B.1.mapsTo hs.1,(E hs.1).symm.trans hs.2⟩
        rintro ⟨hz,j⟩
        obtain ⟨r,hr,rfl⟩ := B.1.surjOn hz
        exact ⟨r,⟨hr,(E hr).trans j⟩,rfl⟩
      have t := ih (h w) (b.maps hw) (e ▸ (fin.subset i).image φ)
      rw [← e,(B.1.injOn.mono (show T ⊆ W from fun _ hz => hz.1)).ncard_image] at t
      exact Nat.succ_le_of_lt (t.trans_lt (Set.ncard_lt_ncard y fin))
  exact fun b => Nat.not_succ_le_self _ (large ((S x).ncard+1) x hx b)
abbrev NoninjectiveSelfCoverForcesInfiniteFibers := @exercise_10_2_16

end Lebl.GuideToCultivatingComplexAnalysis.Chapter10
