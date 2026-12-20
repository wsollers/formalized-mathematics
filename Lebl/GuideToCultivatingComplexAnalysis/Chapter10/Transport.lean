import Lebl.GuideToCultivatingComplexAnalysis.Chapter10.Chains

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter10
open Set Filter Metric Complex Chapter01 Chapter02 Chapter03 Chapter04 Chapter05
open scoped Topology
variable {U W : Set ℂ} {f g : ℂ → ℂ} {p q : ℂ} {γ : Trace} {F : Family}

def InSet (U : Set ℂ) (γ : Trace) := ∀ t, γ t ∈ U

def Everywhere (U : Set ℂ) (p : ℂ) (f : ℂ → ℂ) :=
  ∀ γ : Trace, γ 0 = p → InSet U γ → ∃ F, GermPath f γ F

def definition_10_2_5 (U W : Set ℂ) (p : ℂ) (f : ℂ → ℂ) :=
  PlaneDomain U ∧ PlaneDomain W ∧ W ⊆ U ∧ p ∈ W ∧ Holomorphic f W ∧ Everywhere U p f
abbrev Unrestricted := definition_10_2_5

lemma GermPath.constant (a : ∀ t, AnalyticAt ℂ f (γ t)) :
    GermPath f γ (fun _ => f) :=
  ⟨fun t _ => ⟨a t,Eventually.of_forall fun _ => .rfl⟩,.rfl⟩

theorem exercise_10_2_6 (u : PlaneDomain U) (w : PlaneDomain W) (m : W ⊆ U)
    (hp : p ∈ W) (d : Holomorphic f U) : Unrestricted U W p f :=
  ⟨u,w,m,hp,fun z hz => d z (m hz),fun γ _ i =>
    ⟨_,GermPath.constant fun t => analytic u.1 d _ (i t)⟩⟩
abbrev RestrictGlobalFunction := @exercise_10_2_6

lemma GermPath.pull (h : GermPath f γ F) (a : C(Time,Time)) :
    GermPath (F (a 0)) (γ.comp a) (F ∘ a) :=
  ⟨fun t _ => ⟨h.atPoint _,(a.continuous.continuousAt.eventually
    (h.near (a t))).filter_mono nhdsWithin_le_nhds⟩,.rfl⟩

lemma GermPath.changeStart (h : GermPath f γ F) (e : f =ᶠ[𝓝 (γ 0)] g) :
    GermPath g γ F := ⟨h.1,h.2.trans e⟩

lemma GermPath.retrace {σ : Trace} (h : GermPath f γ F) (a : C(Time,Time))
    (e : ∀ t, γ (a t) = σ t) : GermPath (F (a 0)) σ (F ∘ a) := by
  rw [← show γ.comp a = σ from ContinuousMap.ext e]
  exact h.pull a

lemma joinTraces {σ : Trace} (e : γ 1 = σ 0) (h : InSet U γ) (k : InSet U σ) :
    ∃ τ : Trace, InSet U τ ∧ ∃ a b : C(Time,Time), a 0 = 0 ∧ a 1 = b 0 ∧ b 1 = 1 ∧
      (∀ t, τ (a t) = γ t) ∧ ∀ t, τ (b t) = σ t := by
  let A : Path (γ 0) (γ 1) := ⟨γ,rfl,rfl⟩
  let B : Path (γ 1) (σ 1) := ⟨σ,e.symm,rfl⟩
  let a : C(Time,Time) := ⟨fun t => ⟨t.val/2,by constructor <;> linarith [t.2.1,t.2.2]⟩,by fun_prop⟩
  let b : C(Time,Time) := ⟨fun t => ⟨(t.val+1)/2,by constructor <;> linarith [t.2.1,t.2.2]⟩,by fun_prop⟩
  refine ⟨(A.trans B).toContinuousMap,?_,a,b,Subtype.ext (by simp [a]),
    Subtype.ext (by norm_num [a,b]),Subtype.ext (by norm_num [b]),?_,?_⟩
  · intro t
    change (A.trans B) t ∈ U
    rw [Path.trans_apply]; split
    · exact h _
    exact k _
  · intro t
    change (A.trans B) (a t) = A t
    rw [Path.trans_apply,dif_pos (by change t.val/2 ≤ 1/2; linarith [t.2.2])]
    exact congrArg A (Subtype.ext (by dsimp [a]; ring))
  intro t
  change (A.trans B) (b t) = B t
  rw [Path.trans_apply]
  split
  next l =>
    have q : t = 0 := Subtype.ext (by change (t.val+1)/2 ≤ 1/2 at l; change t.val = 0; linarith [t.2.1])
    subst t
    exact (congrArg A (Subtype.ext (by norm_num [b]) : _ = (1:Time))).trans
      (A.target.trans B.source.symm)
  exact congrArg B (Subtype.ext (by dsimp [b]; ring))

lemma connect (u : PlaneDomain U) (a : p ∈ U) (b : q ∈ U) :
    ∃ γ : Trace, γ 0 = p ∧ γ 1 = q ∧ InSet U γ := by
  obtain ⟨γ,h⟩ := (u.1.isConnected_iff_isPathConnected.mp u.2).joinedIn _ a _ b
  exact ⟨γ.toContinuousMap,γ.source,γ.target,h⟩

theorem exercise_10_2_7 (h : Unrestricted U W p f) (b : q ∈ W) : Unrestricted U W q f := by
  obtain ⟨u,w,m,a,d,H⟩ := h
  obtain ⟨ρ,l,r,j⟩ := connect w a b
  refine ⟨u,w,m,b,d,?_⟩
  intro γ e k
  obtain ⟨τ,t,A,B,y,z,_,L,R⟩ := joinTraces (r.trans e.symm) (fun s => m (j s)) k
  obtain ⟨F,E⟩ := H τ (by rw [← y,L,l]) t
  have K := (E.retrace A L).changeStart (g := f) (by
    rw [y,← L 0,y]; exact E.2)
  have T := K.unique (GermPath.constant (fun s => analytic w.1 d _ (j s))) 1
  change F (A 1) =ᶠ[𝓝 (ρ 1)] f at T
  rw [z,r,← e] at T
  exact ⟨_,(E.retrace B R).changeStart T⟩
abbrev MoveStartingPoint := @exercise_10_2_7

-- The local radius depends on the point, not on the incoming germ.
def Transport (U : Set ℂ) (P : ℂ → (ℂ → ℂ) → Prop) :=
  ∀ x ∈ U, ∃ V ∈ 𝓝 x, ∀ y ∈ V, ∀ g, P y g →
    ∃ h, g =ᶠ[𝓝 y] h ∧ ∀ z ∈ V, AnalyticAt ℂ h z ∧ P z h

lemma Transport.follow {P : ℂ → (ℂ → ℂ) → Prop} (H : Transport U P)
    (k : InSet U γ) (a : AnalyticAt ℂ f (γ 0)) (b : P (γ 0) f) :
    ∃ F, GermPath f γ F ∧ P (γ 1) (F 1) := by
  choose V m l using fun t => H _ (k t)
  let Q (t : Time) := ∃ F, Coherent γ F (Iic t) ∧ F 0 =ᶠ[𝓝 (γ 0)] f ∧ P (γ t) (F t)
  have r : Q 1 := by
    apply partitionInduction (V := fun t => γ ⁻¹' interior (V t))
      (fun _ => isOpen_interior.preimage γ.continuous)
      (fun t => ⟨t,mem_interior_iff_mem_nhds.mpr (m t)⟩)
    · refine ⟨fun _ => f,fun t ht => ⟨?_,Eventually.of_forall fun _ => .rfl⟩,.rfl,b⟩
      rwa [le_antisymm (show t ≤ 0 from ht) bot_le]
    rintro s t i j h ⟨F,c,u,v⟩
    have y (x) (hx : x ∈ Icc s t) := interior_subset (show γ x ∈ interior (V i) from h hx)
    obtain ⟨g,e,d⟩ := l i _ (y s (left_mem_Icc.mpr j.le)) _ v
    refine ⟨append F s g,c.append_piece j.le (fun x hx => (d _ (y x hx)).1) e,
      by simpa [append] using u,?_⟩
    rw [append,if_neg j.not_ge]
    exact (d _ (y t (right_mem_Icc.mpr j.le))).2
  obtain ⟨F,c,u,v⟩ := r
  exact ⟨F,⟨by rwa [show Iic (1 : Time) = univ from Set.eq_univ_of_forall (fun x => x.property.2)] at c,u⟩,v⟩

def PrimitiveNear (f : ℂ → ℂ) (p : ℂ) (g : ℂ → ℂ) := ∀ᶠ z in 𝓝 p, HasDerivAt g (f z) z

lemma smallPrimitive (o : IsOpen U) (d : Holomorphic f U) (hp : p ∈ U) :
    ∃ r > 0, ball p r ⊆ U ∧ IsExactOn f (ball p r) := by
  obtain ⟨r,a,m⟩ := Metric.isOpen_iff.mp o p hp
  exact ⟨r,a,m,((p027_l15 o).mp d).mono m |>.isExactOn_ball⟩

lemma primitiveTransport (o : IsOpen U) (d : Holomorphic f U) : Transport U (PrimitiveNear f) := by
  intro x hx
  obtain ⟨r,a,_,b⟩ := smallPrimitive o d hx
  refine ⟨ball x r,ball_mem_nhds x a,?_⟩
  intro y hy g h
  obtain ⟨G,e,D⟩ := b.with_val_at y (g y)
  refine ⟨G,?_,fun z hz => ⟨analytic isOpen_ball (fun w hw => (D w hw).differentiableAt) z hz,
    (isOpen_ball.eventually_mem hz).mono fun w hw => D w hw⟩⟩
  obtain ⟨t,v,s⟩ := Metric.mem_nhds_iff.mp ((isOpen_ball.eventually_mem hy).and h)
  obtain ⟨k,K⟩ := proposition_2_2_1 (f := g-G) isOpen_ball (convex_ball y t).isPreconnected
    (fun z hz => ((s hz).2.sub (D z (s hz).1)).differentiableAt)
    (fun z hz => by simpa using ((s hz).2.sub (D z (s hz).1)).deriv)
  have J := K y (mem_ball_self v)
  simp [e] at J
  filter_upwards [ball_mem_nhds y v] with z hz
  exact sub_eq_zero.mp ((K z hz).trans J.symm)

theorem exercise_10_2_8 (o : IsOpen U) (d : Holomorphic f U)
    (hp : p ∈ U) (h : PrimitiveNear f p g) :
    ∀ γ : Trace, γ 0 = p → InSet U γ → ∃ F, GermPath g γ F ∧ PrimitiveNear f (γ 1) (F 1) := by
  intro γ e k
  obtain ⟨r,a,s⟩ := Metric.mem_nhds_iff.mp h
  exact (primitiveTransport o d).follow k (by
    rw [e]; exact analytic isOpen_ball (fun z hz => (s hz).differentiableAt) _ (mem_ball_self a))
    (by rwa [e])
abbrev ContinueAnyPrimitive := @exercise_10_2_8

theorem exercise_10_2_9 (o : IsOpen U) (d : Holomorphic f U) (hp : p ∈ U) (n : f p ≠ 0) :
    let V := {z ∈ U | f z ≠ 0}
    (∃ g, AnalyticAt ℂ g p ∧ exp ∘ g =ᶠ[𝓝 p] f) ∧
    ∀ g, AnalyticAt ℂ g p → exp ∘ g =ᶠ[𝓝 p] f → Everywhere V p g := by
  intro V
  have v : IsOpen V := (show ContinuousOn f U from
    fun x hx => (d _ hx).continuousAt.continuousWithinAt).isOpen_inter_preimage o
      (isOpen_compl_singleton (x := 0))
  have z : p ∈ V := ⟨hp,n⟩
  obtain ⟨r,a,l⟩ := Metric.isOpen_iff.mp v p z
  have b := proposition_4_5_10 (exercise_4_5_5 (U := ball p r) isOpen_ball
    ⟨p,mem_ball_self a,(convex_ball _ _).starConvex (mem_ball_self a)⟩)
  obtain ⟨G,D,E⟩ := corollary_4_3_4 b f (fun w hw => d _ (l hw).1) (fun w hw => (l hw).2)
  refine ⟨⟨G,analytic isOpen_ball D _ (mem_ball_self a),E.eventuallyEq_of_mem (ball_mem_nhds _ a)⟩,?_⟩
  intro g A h γ e k
  have j : Holomorphic (fun w => deriv f w / f w) V := fun w hw =>
    ((analytic o d).deriv w hw.1).differentiableAt.div (d w hw.1) hw.2
  have H : PrimitiveNear (fun w => deriv f w / f w) p g := by
    filter_upwards [o.eventually_mem hp,A.eventually_analyticAt,h.eventuallyEq_nhds] with w hw u t
    exact HasDerivAt.of_comp_left u.continuousAt (hasDerivAt_exp (g w))
      (d w hw).hasDerivAt (exp_ne_zero _) t |>.congr_deriv (by
        rw [show exp (g w) = f w from t.self_of_nhds])
  obtain ⟨F,c,_⟩ := exercise_10_2_8 v j z H γ e k
  exact ⟨F,c⟩
abbrev LogarithmOffZeroSet := @exercise_10_2_9

end Lebl.GuideToCultivatingComplexAnalysis.Chapter10
