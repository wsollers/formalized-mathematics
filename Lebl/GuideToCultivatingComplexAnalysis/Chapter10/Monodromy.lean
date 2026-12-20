import Lebl.GuideToCultivatingComplexAnalysis.Chapter10.Transport
import Lebl.GuideToCultivatingComplexAnalysis.Chapter06.Coordinates

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter10
open Set Filter Metric Complex Chapter01 Chapter02 Chapter03 Chapter04 Chapter05 Chapter06
open scoped Topology
variable {U V W : Set ℂ} {γ σ : Trace} {F G : Family} {p q : ℂ} {f g : ℂ → ℂ}

def definition_10_2_12 (U : Set ℂ) (p q : ℂ) (γ σ : Trace) :=
  ∃ H : C(Time × Time,ℂ), (∀ x, H x ∈ U) ∧ (∀ t, H (t,0) = γ t) ∧
    (∀ t, H (t,1) = σ t) ∧ (∀ s, H (0,s) = p) ∧ ∀ s, H (1,s) = q
abbrev FixedHomotopy := definition_10_2_12

def FromTo (U : Set ℂ) (p q : ℂ) (γ : Trace) :=
  InSet U γ ∧ γ 0 = p ∧ γ 1 = q

lemma fixedIff : FixedHomotopy U p q γ σ ↔
    ContinuousMap.HomotopicWith γ σ (FromTo U p q) := by
  constructor
  · rintro ⟨H,m,a,b,l,r⟩
    exact ⟨{ toFun := fun x => H (x.2,x.1)
             continuous_toFun := by fun_prop
             map_zero_left := a
             map_one_left := b
             prop' := fun s => ⟨fun _ => m _,l s,r s⟩ }⟩
  rintro ⟨H⟩
  exact ⟨⟨fun x => H (x.2,x.1),by fun_prop⟩,fun x => (H.prop' x.2).1 x.1,
    H.map_zero_left,H.map_one_left,fun s => (H.prop' s).2.1,fun s => (H.prop' s).2.2⟩

theorem p227_l34 (U : Set ℂ) (p q : ℂ) :
    Equivalence (fun γ σ : {ρ // FromTo U p q ρ} => FixedHomotopy U p q γ.val σ.val) :=
  ⟨fun γ => fixedIff.mpr (ContinuousMap.HomotopicWith.refl _ γ.2),
    fun h => fixedIff.mpr (fixedIff.mp h).symm,
    fun h k => fixedIff.mpr ((fixedIff.mp h).trans (fixedIff.mp k))⟩
abbrev FixedEndpointEquivalence := @p227_l34

def AllHomotopic (U : Set ℂ) :=
  ∀ γ σ : Trace, InSet U γ → InSet U σ → γ 0 = σ 0 → γ 1 = σ 1 →
    FixedHomotopy U (γ 0) (γ 1) γ σ

theorem p228_l43 (c : Convex ℝ U) : AllHomotopic U := by
  intro γ σ h k a b
  let H := fun x : Time × Time => (1-x.2.val) • γ x.1 + x.2.val • σ x.1
  refine ⟨⟨H,by unfold H; fun_prop⟩,fun x =>
    c (h x.1) (k x.1) (sub_nonneg.mpr x.2.2.2) x.2.2.1 (sub_add_cancel _ _),
    fun t => by simp [H],fun t => by simp [H],?_,?_⟩
  · intro s; simp [H,a,← add_smul] <;> ring
  intro s; simp [H,b,← add_smul] <;> ring
abbrev StraightHomotopy := @p228_l43

theorem p229_l11 (u : Simply U) : AllHomotopic U := by
  obtain ⟨e⟩ := p156_l32 u
  intro γ σ h k a b
  let send (γ : Trace) (h : InSet U γ) : Trace :=
    ⟨fun t => (e ⟨γ t,h t⟩).val,continuous_subtype_val.comp
      (e.continuous.comp (γ.continuous.subtype_mk h))⟩
  have c : Convex ℝ disc := by rw [unitDisc]; exact convex_ball _ _
  obtain ⟨H,m,l,r,v,w⟩ := p228_l43 c (send γ h) (send σ k) (fun t => (e ⟨_,h t⟩).2)
    (fun t => (e ⟨_,k t⟩).2) (congrArg (fun z : U => (e z).val) (Subtype.ext a))
    (congrArg (fun z : U => (e z).val) (Subtype.ext b))
  let P := fun x => e.symm ⟨H x,m x⟩
  have E (x) (ρ : Trace) (i : InSet U ρ) (t : Time) (j : H x = send ρ i t) :
      (P x).val = ρ t := by
    have B : (⟨H x,m x⟩ : disc) = e ⟨ρ t,i t⟩ := Subtype.ext j
    simp [P,B]
  exact ⟨⟨fun x => (P x).val,continuous_subtype_val.comp
    (e.symm.continuous.comp (H.continuous.subtype_mk m))⟩,fun x => (P x).2,
    fun t => E _ γ h _ (l t),fun t => E _ σ k _ (r t),
    fun t => E _ γ h _ (v t),fun t => E _ γ h _ (w t)⟩
abbrev SimplyConnectedPathsHomotopic := @p229_l11

theorem p228_l27 (h : Everywhere U p f) (H : C(Time × Time,ℂ))
    (m : ∀ x, H x ∈ U) (a : ∀ s, H (0,s) = p) (b : ∀ s, H (1,s) = q)
    (T : Time → Family) (d : ∀ s, GermPath f ⟨fun t => H (t,s),by fun_prop⟩ (T s)) :
    ∀ g, IsLocallyConstant (fun s => T s 1 =ᶠ[𝓝 q] g) := by
  intro g
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro s
  let ρ (u : Time) : Trace := ⟨fun t => H (t,u),by fun_prop⟩
  have D (u) : Continues univ f (ρ u) (T u) := (p224_l14 univ_mem).mpr (d u)
  obtain ⟨ε,e,k⟩ := proposition_10_2_4 univ_mem (D s)
  obtain ⟨δ,v,u⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous H.continuous) ε e
  filter_upwards [ball_mem_nhds s v] with t ht
  obtain ⟨L,c,j,_⟩ := k (ρ t) ((a t).trans (a s).symm) ((b t).trans (b s).symm)
    (fun x => u (a := (x,t)) (b := (x,s)) (by
      rw [Prod.dist_eq,dist_self,max_eq_right dist_nonneg]; exact mem_ball.mp ht))
  have y := ((D t).germs.unique c.germs 1)
  rw [show ρ t 1 = q from b t] at y
  rw [show ρ s 1 = q from b s] at j
  exact propext ⟨fun z => (y.trans j).symm.trans z,fun z => (y.trans j).trans z⟩
abbrev LocallyConstantTerminalGerm := @p228_l27

theorem proposition_10_2_13 (h : Everywhere U p f) (e : FixedHomotopy U p q γ σ)
    (u : GermPath f γ F) (v : GermPath f σ G) :
    F 1 =ᶠ[𝓝 q] G 1 ∧ ContinuedValue γ F 1 = ContinuedValue σ G 1 := by
  obtain ⟨H,m,l,r,a,b⟩ := e
  let ρ (s : Time) : Trace := ⟨fun t => H (t,s),by fun_prop⟩
  choose T d using fun s => h (ρ s) (a s) (fun t => m _)
  have K := p228_l27 h H m a b T d (T 1 1)
  have E : T 0 1 =ᶠ[𝓝 q] T 1 1 := (K.apply_eq_of_preconnectedSpace 0 1).mpr .rfl
  have L := d 0
  have R := d 1
  rw [show ρ 0 = γ from ContinuousMap.ext l] at L
  rw [show ρ 1 = σ from ContinuousMap.ext r] at R
  have A := u.unique L 1
  have B := R.unique v 1
  unfold ContinuedValue p224_l18
  rw [← l 1,b] at A ⊢
  rw [← r 1,b] at B ⊢
  exact ⟨A.trans (E.trans B),(A.trans (E.trans B)).self_of_nhds⟩
abbrev HomotopyPreservesGerm := @proposition_10_2_13

theorem p229_l06 (u : PlaneDomain U) (a : AllHomotopic U)
    (hp : p ∈ U) (h : Everywhere U p f) :
    ∃ g, Holomorphic g U ∧ g =ᶠ[𝓝 p] f ∧
      ∀ γ : Trace, γ 0 = p → InSet U γ → ∀ F, GermPath f γ F → g =ᶠ[𝓝 (γ 1)] F 1 := by
  classical
  have terminal (x) (hx : x ∈ U) : ∃ z : ℂ, ∀ γ : Trace, γ 0 = p → γ 1 = x →
      InSet U γ → ∀ F, GermPath f γ F → z = F 1 x := by
    obtain ⟨ρ,l,r,i⟩ := connect u hp hx
    obtain ⟨G,c⟩ := h ρ l i
    refine ⟨G 1 x,fun γ b e j F d => ?_⟩
    have H := a ρ γ i j (l.trans b.symm) (r.trans e.symm)
    rw [l,r] at H
    exact (proposition_10_2_13 h H c d).1.self_of_nhds
  choose! g k using terminal
  have localEq (γ : Trace) (b : γ 0 = p) (i : InSet U γ) (F) (d : GermPath f γ F) :
      g =ᶠ[𝓝 (γ 1)] F 1 := by
    obtain ⟨r,j,m⟩ := Metric.mem_nhds_iff.mp
      ((u.1.eventually_mem (i 1)).and (d.atPoint 1).eventually_analyticAt)
    filter_upwards [ball_mem_nhds (γ 1) j] with x hx
    have B : PlaneDomain (ball (γ 1) r) :=
      ⟨isOpen_ball,⟨γ 1,mem_ball_self j⟩,(convex_ball _ _).isPreconnected⟩
    obtain ⟨σ,s,t,y⟩ := connect B (mem_ball_self j) hx
    obtain ⟨τ,v,A,C,L,M,R,α,β⟩ := joinTraces s.symm i (fun t => (m (y t)).1)
    have l : τ 0 = p := by rw [← L,α,b]
    have w : τ 1 = x := by rw [← R,β,t]
    obtain ⟨T,H⟩ := h τ l v
    have j := (H.retrace A α).changeStart (g := f) (by
      rw [L,← α 0,L]; exact H.2)
    have e := j.unique d 1
    change T (A 1) =ᶠ[𝓝 (γ 1)] F 1 at e
    rw [M,← s] at e
    have z := ((H.retrace C β).changeStart e).unique
      (GermPath.constant (fun t => (m (y t)).2)) 1
    change T (C 1) =ᶠ[𝓝 (σ 1)] F 1 at z
    rw [R,t] at z
    exact (k x (m hx).1 τ l w v T H).trans z.self_of_nhds
  refine ⟨g,fun x hx => ?_,?_,localEq⟩
  · obtain ⟨ρ,l,r,i⟩ := connect u hp hx
    obtain ⟨G,c⟩ := h ρ l i
    rw [← r]
    exact (c.atPoint 1).differentiableAt.congr_of_eventuallyEq (localEq ρ l i G c)
  let ρ : Trace := .const _ p
  obtain ⟨F,d⟩ := h ρ rfl (fun _ => hp)
  have A : AnalyticAt ℂ f p := (d.atPoint 0).congr d.2
  exact localEq ρ rfl (fun _ => hp) _ (GermPath.constant (fun _ => A))
abbrev GlueTerminalGerms := @p229_l06

theorem theorem_10_2_14 (s : Simply U) (h : Unrestricted U W p f) :
    ∃ g, Holomorphic g U ∧ EqOn g f W ∧
      ∀ h, Holomorphic h U → EqOn h f W → EqOn h g U := by
  obtain ⟨u,w,m,hp,d,k⟩ := h
  obtain ⟨g,H,a,_⟩ := p229_l06 u (p229_l11 s) (m hp) k
  have e := ((analytic u.1 H).mono m).eqOn_of_preconnected_of_eventuallyEq
    (analytic w.1 d) w.2.2 hp a
  exact ⟨g,H,e,fun _ b c => p220_l05 w.1 w.2.1 u m b H c e⟩
abbrev Monodromy := @theorem_10_2_14

theorem exercise_10_2_17 (u : PlaneDomain U) (h : AllHomotopic U) : AllExact U ∧ Simply U := by
  have E : AllExact U := by
    intro f d
    obtain ⟨p,hp⟩ := u.2.1
    obtain ⟨r,a,_,g,k⟩ := smallPrimitive u.1 d hp
    have L := exercise_10_2_8 u.1 d hp (g := g) (show PrimitiveNear f p g from
      (eventually_mem_set.mpr (ball_mem_nhds p a)).mono fun z hz => k z hz)
    obtain ⟨G,_,_,K⟩ := p229_l06 u h hp (f := g) (fun γ e m => by
      obtain ⟨F,b,_⟩ := L γ e m; exact ⟨F,b⟩)
    refine ⟨G,fun z hz => ?_⟩
    obtain ⟨γ,e,t,m⟩ := connect u hp hz
    obtain ⟨F,b,j⟩ := L γ e m
    rw [← t]
    have J := (show ∀ᶠ w in 𝓝 (γ 1), HasDerivAt (F 1) (f w) w from j).self_of_nhds
    exact J.congr_of_eventuallyEq (K γ e m F b)
  exact ⟨E,(proposition_4_3_6 u).1.mpr E⟩
abbrev PathHomotopyForcesPrimitives := @exercise_10_2_17

end Lebl.GuideToCultivatingComplexAnalysis.Chapter10
