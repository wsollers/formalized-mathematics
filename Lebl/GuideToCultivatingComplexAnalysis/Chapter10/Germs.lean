import Lebl.GuideToCultivatingComplexAnalysis.Chapter10.Reflection
import Lebl.GuideToCultivatingComplexAnalysis.Chapter04.Homotopy
import Mathlib.Topology.LocallyConstant.Basic

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter10
open Set Filter Metric Chapter01 Chapter02 Chapter03 Chapter04 Chapter05
open scoped Topology

abbrev Time := unitInterval
abbrev Trace := C(Time,ℂ)
abbrev Family := Time → ℂ → ℂ
variable {W U : Set ℂ} {p q : ℂ} {f g : ℂ → ℂ} {γ : Trace} {F G : Family}

theorem p224_l05 {r s : ℝ} (h : (ball p r ∩ ball q s).Nonempty) :
    IsConnected (ball p r ∩ ball q s) ∧ StarLike (ball p r ∪ ball q s) ∧
    Simply (ball p r ∪ ball q s) := by
  obtain ⟨x,hx⟩ := h
  have t : StarLike (ball p r ∪ ball q s) :=
    ⟨x,.inl hx.1,((convex_ball _ _).starConvex hx.1).union ((convex_ball _ _).starConvex hx.2)⟩
  exact ⟨⟨⟨x,hx⟩,((convex_ball _ _).inter (convex_ball _ _)).isPreconnected⟩,t,
    proposition_4_5_10 (exercise_4_5_5 (isOpen_ball.union isOpen_ball) t)⟩
abbrev MeetingDiscs := @p224_l05

theorem p224_l07 {a b : ℝ} (h : a ≤ b) (σ : C(Icc a b,ℂ)) :
    ∃ γ : Trace, γ 0 = σ (startAt h) ∧ γ 1 = σ (stopAt h) ∧ range γ = range σ := by
  let t : Time → Icc a b := fun s => ⟨a+s.val*(b-a),by
    constructor <;> nlinarith [s.property.1,s.property.2]⟩
  have c : Continuous t := by unfold t; fun_prop
  have e : t 0 = startAt h := Subtype.ext (by simp [t,startAt])
  have j : t 1 = stopAt h := Subtype.ext (by simp [t,stopAt])
  refine ⟨⟨σ ∘ t,σ.continuous.comp c⟩,congrArg σ e,congrArg σ j,?_⟩
  change range (σ ∘ t) = _
  suffices s : Function.Surjective t from s.range_comp σ
  intro x
  rcases h.eq_or_lt with r|r
  · exact ⟨0,e.trans (Subtype.ext (le_antisymm x.2.1 (x.2.2.trans r.ge)))⟩
  refine ⟨⟨(x.val-a)/(b-a),div_nonneg (sub_nonneg.mpr x.2.1) (sub_nonneg.mpr h),
    (div_le_one (sub_pos.mpr r)).mpr (sub_le_sub_right x.2.2 a)⟩,Subtype.ext ?_⟩
  simp [t,div_mul_cancel₀ _ (sub_pos.mpr r).ne']
abbrev UnitIntervalNormalization := @p224_l07

structure p224_l16 where
  domain : Set ℂ
  value : ℂ → ℂ
  region : PlaneDomain domain
  hol : Holomorphic value domain

abbrev FunctionElement := p224_l16

structure DiscPiece where
  center : ℂ
  radius : ℝ
  val : ℂ → ℂ
  hol : Holomorphic val (ball center radius)

def DiscPiece.set (D : DiscPiece) := ball D.center D.radius
lemma DiscPiece.op (D : DiscPiece) : IsOpen D.set := isOpen_ball
lemma DiscPiece.agree {A B : DiscPiece} {x : ℂ} (a : x ∈ A.set) (b : x ∈ B.set)
    (e : A.val =ᶠ[𝓝 x] B.val) : EqOn A.val B.val (A.set ∩ B.set) :=
  (analytic A.op A.hol).mono inter_subset_left |>.eqOn_of_preconnected_of_eventuallyEq
    ((analytic B.op B.hol).mono inter_subset_right)
    ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected (show x ∈ _ from ⟨a,b⟩) e

def AlongDiscs (W : Set ℂ) (f : ℂ → ℂ) (γ : Trace) (F : Family) (c : Time → ℂ) :=
  ∃ r : Time → ℝ, (∀ t, γ t ∈ ball (c t) (r t)) ∧
    (∀ t, Holomorphic (F t) (ball (c t) (r t))) ∧
    ball (c 0) (r 0) ⊆ W ∧ EqOn (F 0) f (ball (c 0) (r 0)) ∧
    ∀ s, ∀ᶠ t in 𝓝 s, EqOn (F t) (F s) (ball (c t) (r t) ∩ ball (c s) (r s))

def Continues (W : Set ℂ) (f : ℂ → ℂ) (γ : Trace) (F : Family) :=
  AlongDiscs W f γ F γ

def definition_10_2_1 (e : FunctionElement) (γ : Trace) :=
  γ 0 ∈ e.domain ∧ ∃ F, Continues e.domain e.value γ F
abbrev CanContinueAlong := definition_10_2_1

def p224_l18 (γ : Trace) (F : Family) (t : Time) := F t (γ t)
abbrev ContinuedValue := p224_l18

def Coherent (γ : Trace) (F : Family) (S : Set Time) :=
  ∀ t ∈ S, AnalyticAt ℂ (F t) (γ t) ∧ ∀ᶠ s in 𝓝[S] t, F s =ᶠ[𝓝 (γ s)] F t

def GermPath (f : ℂ → ℂ) (γ : Trace) (F : Family) :=
  Coherent γ F univ ∧ F 0 =ᶠ[𝓝 (γ 0)] f

lemma GermPath.near (h : GermPath f γ F) (t : Time) :
    ∀ᶠ s in 𝓝 t, F s =ᶠ[𝓝 (γ s)] F t := by
  simpa using (h.1 t trivial).2

lemma GermPath.atPoint (h : GermPath f γ F) (t : Time) : AnalyticAt ℂ (F t) (γ t) :=
  (h.1 t trivial).1

lemma AlongDiscs.germs {c : Time → ℂ} (h : AlongDiscs W f γ F c) : GermPath f γ F := by
  obtain ⟨r,m,d,_,a,k⟩ := h
  refine ⟨fun t _ => ⟨analytic isOpen_ball (d t) _ (m t),?_⟩,
    a.eventuallyEq_of_mem (isOpen_ball.mem_nhds (m 0))⟩
  filter_upwards [(k t).filter_mono nhdsWithin_le_nhds,
    (γ.continuous.continuousAt.eventually (isOpen_ball.eventually_mem (m t))).filter_mono
      nhdsWithin_le_nhds] with s e b
  exact e.eventuallyEq_of_mem (inter_mem (isOpen_ball.mem_nhds (m s)) (isOpen_ball.mem_nhds b))

lemma Continues.germs (h : Continues W f γ F) : GermPath f γ F :=
  AlongDiscs.germs h

lemma GermPath.discs (h : GermPath f γ F) (w : W ∈ 𝓝 (γ 0)) :
    ∃ D : Time → DiscPiece, (∀ t, (D t).center = γ t) ∧ (∀ t, (D t).val = F t) ∧
      (∀ t, γ t ∈ (D t).set) ∧ (D 0).set ⊆ W ∧ EqOn (D 0).val f (D 0).set := by
  have H (t : Time) : ∀ᶠ z in 𝓝 (γ t), AnalyticAt ℂ (F t) z ∧
      (t = 0 → z ∈ W ∧ F t z = f z) := by
    by_cases e : t = 0
    · subst t
      filter_upwards [(h.atPoint 0).eventually_analyticAt,w,h.2] with z a b c
      exact ⟨a,fun _ => ⟨b,c⟩⟩
    exact (h.atPoint t).eventually_analyticAt.mono fun _ a => ⟨a,fun b => (e b).elim⟩
  choose r a b using fun t => Metric.mem_nhds_iff.mp (H t)
  exact ⟨fun t => ⟨γ t,r t,F t,fun _ hz => (b t hz).1.differentiableAt⟩,fun _ => rfl,
    fun _ => rfl,fun t => mem_ball_self (a t),fun _ hz => ((b _ hz).2 rfl).1,
    fun _ hz => ((b _ hz).2 rfl).2⟩

theorem p224_l14 (w : W ∈ 𝓝 (γ 0)) : Continues W f γ F ↔ GermPath f γ F := by
  refine ⟨Continues.germs,fun h => ?_⟩
  obtain ⟨D,c,v,m,l,a⟩ := h.discs w
  have b (t) : (D t).set = ball (γ t) (D t).radius := by rw [DiscPiece.set,c]
  refine ⟨fun t => (D t).radius,fun t => by rw [← b]; exact m t,
    fun t => by rw [← b,← v]; exact (D t).hol,by rw [← b]; exact l,
    by rw [← b,← v]; exact a,fun t => ?_⟩
  filter_upwards [h.near t,γ.continuous.continuousAt.eventually
    ((D t).op.eventually_mem (m t))] with s e j
  rw [← b,← b,← v,← v]
  exact DiscPiece.agree (m s) j (by rwa [v,v])
abbrev CoherentGermCriterion := @p224_l14

theorem exercise_10_2_2 :
    (∃ c, AlongDiscs W f γ F c) ↔ Continues W f γ F := by
  refine ⟨?_,fun h => ⟨γ,h⟩⟩
  rintro ⟨c,a⟩
  have g := a.germs
  obtain ⟨_,m,_,l,_⟩ := a
  exact (p224_l14 (mem_of_superset (isOpen_ball.mem_nhds (m 0)) l)).mpr g
abbrev RecenterWithoutChangingFunctions := @exercise_10_2_2

lemma germMove {x : ℂ} (a : AnalyticAt ℂ f x) (b : AnalyticAt ℂ g x) :
    ∀ᶠ z in 𝓝 x, (f =ᶠ[𝓝 z] g ↔ f =ᶠ[𝓝 x] g) := by
  obtain ⟨r,j,h⟩ := Metric.mem_nhds_iff.mp
    (a.eventually_analyticAt.and b.eventually_analyticAt)
  have A : AnalyticOnNhd ℂ f (ball x r) := fun _ y => (h y).1
  have B : AnalyticOnNhd ℂ g (ball x r) := fun _ y => (h y).2
  filter_upwards [ball_mem_nhds x j] with z hz
  have t := mem_ball_self (x := x) j
  exact ⟨fun e => (A.eqOn_of_preconnected_of_eventuallyEq B
    (convex_ball _ _).isPreconnected hz e).eventuallyEq_of_mem (isOpen_ball.mem_nhds t),
    fun e => (A.eqOn_of_preconnected_of_eventuallyEq B
      (convex_ball _ _).isPreconnected t e).eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)⟩

lemma GermPath.unique (a : GermPath f γ F) (b : GermPath f γ G) (t : Time) :
    F t =ᶠ[𝓝 (γ t)] G t := by
  let P := fun s => F s =ᶠ[𝓝 (γ s)] G s
  have K : IsLocallyConstant P := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro s
    filter_upwards [a.near s,b.near s,γ.continuous.continuousAt.eventually
      (germMove (a.atPoint s) (b.atPoint s))] with u i j k
    exact propext ⟨fun e => k.mp (i.symm.trans (e.trans j)),
      fun e => i.trans ((k.mpr e).trans j.symm)⟩
  exact (K.apply_eq_of_preconnectedSpace 0 t).mp (a.2.trans b.2.symm)

theorem proposition_10_2_2 (a : Continues W f γ F) (b : Continues W f γ G) (t : Time) :
    F t =ᶠ[𝓝 (γ t)] G t ∧ ContinuedValue γ F t = ContinuedValue γ G t :=
  ⟨a.germs.unique b.germs t,(a.germs.unique b.germs t).self_of_nhds⟩
abbrev UniqueGermAlongOnePath := @proposition_10_2_2
abbrev exercise_10_2_1 := @proposition_10_2_2
abbrev UniqueContinuationValues := @exercise_10_2_1

end Lebl.GuideToCultivatingComplexAnalysis.Chapter10
