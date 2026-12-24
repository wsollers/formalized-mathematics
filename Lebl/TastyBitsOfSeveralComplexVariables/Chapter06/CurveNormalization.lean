import Lebl.TastyBitsOfSeveralComplexVariables.Chapter06.VerticalPlane
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter06.PuiseuxTheorem

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
open Set Filter Metric Chapter01 FiniteProjection SheetSelection LocalElimination VerticalPlane
open scoped Topology

namespace Normalization
variable {n : ℕ} {X : Set (Space n)} {Y : Set (Space (n+1))}

def Disc (X : Set (Space n)) :=
  ∃ γ, OnCurve X γ ∧ (∃ D ∈ 𝓝 0, InjOn γ D) ∧
    ∀ p : ℂ → Prop, (∀ᶠ t in 𝓝 0, p t) → ∀ᶠ z in 𝓝 0, z ∈ X → ∃ t, p t ∧ γ t = z

lemma roots {k : ℕ} (kp : 0 < k) {p : ℂ → Prop} (h : ∀ᶠ t in 𝓝 0, p t) :
    ∀ᶠ z in 𝓝 (0:ℂ), ∃ t, p t ∧ t^k = z := by
  obtain ⟨s,sp,inc⟩ := Metric.mem_nhds_iff.mp h
  filter_upwards [ball_mem_nhds 0 (pow_pos sp k)] with z hz
  obtain ⟨t,e⟩ := IsAlgClosed.exists_pow_nat_eq z kp
  refine ⟨t,inc ?_,e⟩
  rw [← e,mem_ball,dist_zero_right,norm_pow] at hz
  rw [mem_ball,dist_zero_right]
  exact lt_of_not_ge fun a => hz.not_ge (pow_le_pow_left₀ sp.le a _)

def relation (γ : ℂ → Space n) := {w : Space (n+1) | γ (w 0) = base w}

lemma graph {γ : ℂ → Space n} (h : OnCurve X γ) (inj : ∃ D ∈ 𝓝 0, InjOn γ D) :
    ∃ A : Cylinder (relation γ), ∀ᶠ t in 𝓝 0, γ t ∈ A.lower := by
  obtain ⟨D,m,i⟩ := inj
  have a : EquationsAt 0 (relation γ) := by
    obtain ⟨V,s,o,j⟩ := _root_.mem_nhds_iff.mp h.2
    let W := {z : Space (n+1) | z 0 ∈ V}
    let F := fun l (z : Space (n+1)) => γ (z 0) l - base z l
    refine ⟨W,range F,o.preimage (continuous_apply 0),j,?_,?_⟩
    · rintro _ ⟨l,rfl⟩ z hz
      exact (((differentiableAt_pi.mp (s hz).1 l).comp z (f := fun w : Space (n+1) => w 0)
        ((differentiable_apply 0 : Differentiable ℂ (fun w : Space (n+1) => w 0)) z)).sub
          (differentiableAt_pi.mp (base.differentiable z) l)).differentiableWithinAt
    intro z _
    simp only [relation,mem_setOf_eq,F,forall_mem_range,sub_eq_zero,funext_iff]
  have origin : 0 ∈ relation γ := by simp [relation,h.1]
  have vert : ∀ᶠ t in 𝓝 (0:ℂ), join ((0:Space n),t) ∈ relation γ → t = 0 := by
    filter_upwards [m] with t ht
    intro mem
    exact i ht (mem_of_mem_nhds m) (by simpa [relation,h.1] using mem)
  obtain ⟨A⟩ := prepare origin a vert
  refine ⟨A,?_⟩
  filter_upwards [(h.limit.prodMk_nhds tendsto_id).eventually (join_lim.eventually A.projectNear)]
    with t ht
  have eq := ht (by simp [relation])
  simpa using eq

lemma lift (A : Cylinder Y) (a : EquationsAt 0 Y) (m : 0 ∈ Y)
    (iso : ∀ᶠ t in 𝓝 (0:ℂ), join ((0:Space n),t) ∈ Y → t = 0)
    (prime : (VanishingIdeal 0 Y).IsPrime) (chart : Disc A.lower) :
    Disc Y := by
  obtain ⟨γ,path,⟨D,d,inj⟩,onto⟩ := chart
  obtain ⟨b,h⟩ := A.lift a path
  obtain ⟨E,e,simple⟩ := b.simple
  let g := Cylinder.lifted γ b
  have power : Tendsto (fun t : ℂ => t^b.degree) (𝓝 0) (𝓝 0) := by
    simpa [zero_pow b.positive.ne'] using! (continuous_id.pow b.degree).tendsto (0:ℂ)
  have one : ∃ V ∈ 𝓝 0, InjOn g V := by
    refine ⟨_,inter_mem e (power d),?_⟩
    intro t i u j eq
    have heights : b.height t = b.height u := congrFun eq 0
    have values : γ (t^b.degree) = γ (u^b.degree) := by
      simpa [g,Cylinder.lifted] using congrArg base eq
    exact simple i.1 j.1 (Prod.ext (inj i.2 j.2 values) heights)
  obtain ⟨C,proj⟩ := graph h one
  have all : Below 0 Y C.lower := by
    apply sameGerm a m iso prime C.baseAnalytic
    intro p hp
    have r := roots b.positive (proj.and (h.2.and (h.limit.eventually hp)))
    have lim : Tendsto (@base n) (𝓝 0) (𝓝 0) := by simpa using base.continuous.tendsto (0:Space (n+1))
    filter_upwards [A.projectNear,lim.eventually (onto _ r)] with z hz cover
    intro y
    obtain ⟨_,⟨t,⟨v,w,l⟩,rfl⟩,q⟩ := cover (hz y)
    exact ⟨g t,⟨w.2,v⟩,by simpa [g,Cylinder.lifted] using q,l⟩
  refine ⟨g,h,one,?_⟩
  intro p small
  have j : ∀ᶠ u : Space (n+1) × ℂ in 𝓝 0, p u.2 := continuous_snd.continuousAt.eventually small
  filter_upwards [all,C.liftNear j] with z sub l
  intro y
  obtain ⟨t,v,_,q⟩ := l (sub y)
  exact ⟨t,q,by simpa [relation] using v⟩


lemma carry {p : Space n} (T : Space n ≃ Space n) (d : Differentiable ℂ T)
    (e : Differentiable ℂ T.symm) (center : T 0 = p) (prime : (VanishingIdeal p X).IsPrime) :
    (VanishingIdeal 0 (T ⁻¹' X)).IsPrime := by
  subst p
  have l : Tendsto T.symm (𝓝 (T 0)) (𝓝 0) := by simpa using e.continuous.tendsto (T 0)
  let φ := Chapter06.pull T.symm l (Eventually.of_forall e)
  have eq : VanishingIdeal 0 (T ⁻¹' X) = (VanishingIdeal (T 0) X).comap φ := by
    ext u
    obtain ⟨f,h,rfl⟩ := represent u
    change (∀ᶠ z in 𝓝 0, T z ∈ X → f z = 0) ↔ ∀ᶠ x in 𝓝 (T 0), x ∈ X → f (T.symm x) = 0
    constructor
    · exact fun g => (l.eventually g).mono fun x j t => j (by simpa using t)
    intro g
    filter_upwards [(d.continuous.tendsto 0).eventually g] with z j
    simpa using j
  rw [eq]; exact prime.comap _

lemma scalar {Z : Set (Space 1)} (a : EquationsAt (0:Space 1) Z)
    (acc : ¬ ∀ᶠ z in 𝓝 0, z ∈ Z → z = 0) : Disc Z := by
  let T := PlaneBranches.scalar
  have l : Tendsto T (𝓝 0) (𝓝 0) := T.continuous.tendsto 0
  have all := (BranchProduct.dichotomy (γ := T.symm) a rfl
    (Eventually.of_forall PlaneBranches.tuple_diff)).resolve_right (by
      intro no
      apply acc
      filter_upwards [l.eventually no] with z hz
      intro m
      by_contra ne
      exact hz (fun e => ne (T.injective e)) (by simpa using m))
  refine ⟨T.symm,⟨rfl,(Eventually.of_forall PlaneBranches.tuple_diff).and all⟩,
    ⟨univ,univ_mem,T.symm.injective.injOn⟩,?_⟩
  exact fun _ h => (l.eventually h).mono fun z i _ => ⟨_,i,T.symm_apply_apply z⟩

lemma normalize (a : EquationsAt 0 X) (m : 0 ∈ X) (prime : (VanishingIdeal 0 X).IsPrime)
    (h : BoundedBy X 1) (acc : ¬ ∀ᶠ z in 𝓝 0, z ∈ X → z = 0) : Disc X := by
  induction n with
  | zero => exact (acc (.of_forall fun _ _ => Subsingleton.elim _ _)).elim
  | succ n ih =>
    by_cases small : n = 0
    · subst n; exact scalar a acc
    have upper : BoundedBy X n := h.mono fun x j l g => (j l g).trans (Nat.one_le_iff_ne_zero.mpr small)
    obtain ⟨P,isolated⟩ := VerticalPlane.choose a m (Nat.le_succ n) upper
    let H : ℂ ≃L[ℂ] Space (n+1-n) :=
      (LinearEquiv.ofFinrankEq _ _ (by simp [Space,p013_l04])).toContinuousLinearEquiv
    let L := ((ContinuousLinearEquiv.refl ℂ (Space n)).prodCongr H).trans P
    have iso : ∀ᶠ t in 𝓝 (0:ℂ), L (0,t) ∈ X → t = 0 := by
      have lt : Tendsto H (𝓝 0) (𝓝 0) := by simpa using H.continuous.tendsto 0
      exact (lt.eventually isolated).mono fun _ j i => H.injective ((j i).trans (map_zero H).symm)
    let T := AdaptedCylinder.split.trans L.toEquiv
    let Y := T ⁻¹' X
    have center : T 0 = 0 := by
      change L (AdaptedCylinder.split 0) = 0
      rw [show @AdaptedCylinder.split n 0 = 0 from Prod.ext (map_zero _) rfl,map_zero]
    have d : Differentiable ℂ T := L.differentiable.comp AdaptedCylinder.split_diff
    have di : Differentiable ℂ T.symm := join_diff.comp L.symm.differentiable
    have b : EquationsAt 0 Y := LocalElimination.pull (by rwa [center]) d
    have member : 0 ∈ Y := show T 0 ∈ X by rwa [center]
    have boundY : BoundedBy Y 1 := by
      have lim : Tendsto T (𝓝 0) (𝓝 0) := by simpa [center] using d.continuous.tendsto 0
      filter_upwards [lim.eventually h] with x hx
      intro r g
      apply hx r
      simpa [Y] using AdaptedCylinder.transport T.symm di d g
    have vertical : ∀ᶠ t in 𝓝 (0:ℂ), join ((0:Space n),t) ∈ Y → t = 0 := by
      simpa [Y,T,FiniteProjection.join] using iso
    obtain ⟨C⟩ := prepare member b vertical
    have inv : Tendsto T.symm (𝓝 0) (𝓝 0) := by
      simpa [T.symm_apply_eq.mpr center.symm] using di.continuous.tendsto 0
    have noniso : ¬ ∀ᶠ z in 𝓝 0, z ∈ Y → z = 0 := by
      intro k
      apply acc
      filter_upwards [inv.eventually k] with x hx
      intro u
      exact (T.symm_apply_eq.mp (hx (by simpa [Y] using u))).trans center
    have pr := carry T d di center prime
    have lower := ih C.baseAnalytic (C.origin member) (by change (VanishingIdeal 0 C.lower).IsPrime; rw [downstairs C]; exact pr.comap _)
      (descend C b boundY) (C.notIsolated noniso)
    obtain ⟨g,path,⟨D,i,j⟩,onto⟩ := lift C b member vertical pr lower
    refine ⟨T ∘ g,⟨by simp [path.1,center],path.2.mono fun _ r => ⟨(d _).comp _ r.1,r.2⟩⟩,
      ⟨D,i,fun _ t _ u eq => j t u (T.injective eq)⟩,?_⟩
    intro p hp
    filter_upwards [inv.eventually (onto p hp)] with z hz
    intro u
    obtain ⟨t,w,l⟩ := hz (by simpa [Y] using u)
    exact ⟨t,w,by simp [l]⟩


lemma embedding (chart : Disc X) : ∃ r : ℝ, 0 < r ∧ ∃ γ : ℂ → Space n,
    γ 0 = 0 ∧ DifferentiableOn ℂ γ (ball 0 r) ∧
    Topology.IsEmbedding (fun t : ball (0:ℂ) r => γ t) ∧
    γ '' ball 0 r ⊆ X ∧ ∀ᶠ z in 𝓝 0, z ∈ X → z ∈ γ '' ball 0 r := by
  obtain ⟨γ,path,⟨D,m,j⟩,onto⟩ := chart
  obtain ⟨r,pos,sub⟩ := nhds_basis_closedBall.eventually_iff.mp
    (path.2.and (eventually_mem_set.mpr m))
  let K := closedBall (0:ℂ) r
  letI : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have c : Continuous (fun t : K => γ t) := continuousOn_iff_continuous_restrict.mp
    (show ContinuousOn γ K from fun _ h => (sub h).1.1.continuousAt.continuousWithinAt)
  have i : Function.Injective (fun t : K => γ t) := fun x y e =>
    Subtype.ext (j (sub x.property).2 (sub y.property).2 e)
  have u : ball (0:ℂ) r ⊆ K := ball_subset_closedBall
  refine ⟨r,pos,γ,path.1,fun _ h => (sub (u h)).1.1.differentiableWithinAt,
    (c.isClosedEmbedding i).isEmbedding.comp (Topology.IsEmbedding.inclusion u),?_,?_⟩
  · rintro _ ⟨t,h,rfl⟩; exact (sub (u h)).1.2
  exact onto _ (isOpen_ball.eventually_mem (mem_ball_self pos))

end Normalization

/-- A locally irreducible complex curve is a topological surface
even at a singular point. Its disc parametrization is holomorphic
and one-to-one, with continuous inverse on the image. -/
theorem p195_l07 {n : ℕ} {X : Set (Space n)} {p : Space n}
    (a : EquationsAt p X) (dim : LocalDimension X p 1) (irr : ¬ definition_6_7_1 X p) :
    ∃ r : ℝ, 0 < r ∧ ∃ γ : ℂ → Space n, γ 0 = p ∧ DifferentiableOn ℂ γ (ball 0 r) ∧
      Topology.IsEmbedding (fun t : ball (0:ℂ) r => γ t) ∧
      γ '' ball 0 r ⊆ X ∧ ∀ᶠ z in 𝓝 p, z ∈ X → z ∈ γ '' ball 0 r := by
  cases n with
  | zero =>
    have e := dim.2.unique (p186_l28 (p185_l20 dim.1
      (.of_forall fun _ _ => Subsingleton.elim _ _))).2
    exact (one_ne_zero e).elim
  | succ n =>
    let T := Equiv.addRight p
    have d : Differentiable ℂ T := by change Differentiable ℂ (fun x => x+p); fun_prop
    have e : Differentiable ℂ T.symm := by change Differentiable ℂ (fun x => x-p); fun_prop
    have c : T 0 = p := zero_add _
    have lt : Tendsto T (𝓝 0) (𝓝 p) := by simpa [c] using d.continuous.tendsto 0
    have ls : Tendsto T.symm (𝓝 p) (𝓝 0) := by simpa [T.symm_apply_eq.mpr c.symm] using e.continuous.tendsto p
    have b : EquationsAt 0 (T ⁻¹' X) := LocalElimination.pull (by rwa [c]) d
    have m : 0 ∈ T ⁻¹' X := show T 0 ∈ X by rw [c]; exact dim.1
    have pr := Normalization.carry T d e c (exercise_6_7_1_forward a dim.1 irr)
    have h : BoundedBy (T ⁻¹' X) 1 := by
      have each (i : Fin (n+2)) :
          ∀ᶠ z in 𝓝 p, GraphAt X z i.val → i.val ≤ 1 := by
        by_cases le : i.val ≤ 1
        · exact .of_forall fun _ _ => le
        have miss : p ∉ closure {z | GraphAt X z i.val} := fun t => le (dim.2.2 t)
        exact (isClosed_closure.isOpen_compl.eventually_mem miss).mono fun _ t g =>
          (t (subset_closure g)).elim
      filter_upwards [lt.eventually (eventually_all.mpr each)] with x hx
      intro k g
      apply hx ⟨k,Nat.lt_succ_of_le (dimension_bound g)⟩
      simpa using AdaptedCylinder.transport T.symm e d g
    have acc : ¬ ∀ᶠ z in 𝓝 0, z ∈ T ⁻¹' X → z = 0 := by
      intro iso
      apply one_ne_zero (α := ℕ)
      apply dim.2.unique
      apply (p186_l28 (p185_l20 dim.1 ?_)).2
      filter_upwards [ls.eventually iso] with x hx
      exact fun i => (T.symm_apply_eq.mp (hx (by simpa using i))).trans c
    obtain ⟨r,rp,g,z,dg,embed,sub,cover⟩ :=
      Normalization.embedding (Normalization.normalize b m pr h acc)
    let H : Space (n+1) ≃ₜ Space (n+1) := ⟨T,d.continuous,e.continuous⟩
    refine ⟨r,rp,T ∘ g,by simp [z,c],d.comp_differentiableOn dg,H.isEmbedding.comp embed,?_,?_⟩
    · rintro _ ⟨t,i,rfl⟩; exact sub ⟨t,i,rfl⟩
    filter_upwards [ls.eventually cover] with x hx
    intro i
    obtain ⟨t,j,k⟩ := hx (by simpa using i)
    exact ⟨t,j,by simp [k]⟩
abbrev InjectiveAnalyticDiscAtCurvePoint := @p195_l07


end Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
