import Lebl.TastyBitsOfSeveralComplexVariables.Chapter06.GermWitness
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter06.RegularLocus

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
open Set Filter Metric Chapter01 SheetSelection FiniteProjection LocalElimination
open scoped Topology

namespace VerticalPlane
variable {n k l : ℕ} {X : Set (Space n)} {Y : Set (Space (n+1))}

def BoundedBy (X : Set (Space n)) (k : ℕ) :=
  ∀ᶠ z in 𝓝 (0:Space n), ∀ l, GraphAt X z l → l ≤ k

lemma bound (dim : LocalDimension X 0 k) : BoundedBy X k := by
  have each (i : Fin (n+1)) : ∀ᶠ z in 𝓝 (0:Space n), GraphAt X z i.val → i.val ≤ k := by
    by_cases le : i.val ≤ k
    · exact .of_forall fun _ _ => le
    have h : (0:Space n) ∉ closure {z | GraphAt X z i.val} := fun m => le (dim.2.2 m)
    exact (isClosed_closure.isOpen_compl.eventually_mem h).mono fun _ b a =>
      (b (subset_closure a)).elim
  filter_upwards [eventually_all.mpr each] with z h
  exact fun l c => h ⟨l,Nat.lt_succ_of_le (dimension_bound c)⟩ c

/-- Over a lower graph, pass to a subpatch of maximal geometric
root count. One of the separated sheets satisfies all equations,
so its lift is a graph of the same dimension upstairs. -/
lemma descend (A : Cylinder Y) (a : EquationsAt 0 Y) (h : BoundedBy Y k) :
    BoundedBy A.lower k := by
  have germ := ((around a).and h).and
    (A.projectNear.and (split_lim.eventually A.equations))
  obtain ⟨r,pos,box⟩ := Metric.mem_nhds_iff.mp (join_lim.eventually
    (eventually_eventually_nhds.mpr germ))
  let D := ball (0:ℂ) r
  have near : ∀ᶠ u : Space n × ℂ in 𝓝 0, u.2 ∈ D :=
    continuous_snd.continuousAt.eventually (isOpen_ball.eventually_mem (mem_ball_self pos))
  have data := (A.distinguished.1.eventually_mem A.distinguished.2.1).and
    ((isOpen_ball.eventually_mem (mem_ball_self pos : (0:Space n) ∈ ball 0 r)).and
      (A.liftNear near))
  filter_upwards [eventually_eventually_nhds.mpr data] with x hx
  rintro l ⟨member,i,g,chart,back⟩
  have lim : Tendsto g (𝓝 (axes i x)) (𝓝 x) := by
    simpa only [back.self_of_nhds member] using chart.self_of_nhds.1.continuousAt.tendsto
  obtain ⟨s,sp,u⟩ := Metric.mem_nhds_iff.mp (chart.and
    (lim.eventually (hx.and (eventually_eventually_nhds.mpr back))))
  let V := ball (axes i x) s
  have v : Chapter00.Domain V := ⟨isOpen_ball,isConnected_ball sp⟩
  have row {z} (b : z ∈ V) {t} (j : t ∈ D) :=
    box (show (g z,t) ∈ ball (0:Space n × ℂ) r by
      rw [mem_ball,Prod.dist_eq]; exact max_lt (u b).2.1.2.1 j)
  obtain ⟨S,f,w,inc,df,fD,inside,T,op,toT,unique⟩ := liftSheet
    (D := D) (Y := Y) A.distinguished isOpen_ball v
    (g := g) (fun _ j => (u j).1.1.differentiableWithinAt) (fun _ j => (u j).2.1.1)
    (fun _ j => by
      obtain ⟨t,m,b,e⟩ := (u j).2.1.2.2 (u j).1.2.1
      exact ⟨t,e,b,m⟩)
    (fun _ j _ b => (row j b).self_of_nhds.1.1)
  let L := fun z => join (g z,f z)
  let I : Fin l ↪ Fin (n+1) := i.trans ⟨Fin.succ,Fin.succ_injective _⟩
  obtain ⟨y,j⟩ := w.2.nonempty
  have localData := row (inc j) (fD j)
  have identity (z) (b : z ∈ S) : axes I (L z) = z := (u (inc b)).1.2.2
  apply localData.self_of_nhds.1.2 l
  refine ⟨inside _ j,I,L,?_,?_⟩
  · rw [identity y j]
    filter_upwards [w.1.eventually_mem j] with z b
    exact ⟨(join_diff _).comp _ ((u (inc b)).1.1.prodMk (df.differentiableAt (w.1.mem_nhds b))),
      inside z b,identity z b⟩
  have loc : ∀ᶠ z in 𝓝 (L y), axes I z ∈ S :=
    (axes I).continuous.continuousAt.eventually (w.1.eventually_mem ((identity y j).symm ▸ j))
  have ht : ∀ᶠ z in 𝓝 (L y), z 0 ∈ T :=
    (continuous_apply 0).continuousAt.eventually (op.eventually_mem (toT j))
  have proj : Tendsto base (𝓝 (L y)) (𝓝 (g y)) := by
    rw [← base_join (g y) (f y)]
    exact base.continuous.tendsto _
  filter_upwards [loc,ht,localData,proj.eventually (u (inc j)).2.2] with z b t d e
  intro m
  have same : g (axes I z) = base z := e (d.2.1 m)
  have root : (A.poly (base z)).eval (z 0) = 0 :=
    ((d.2.2).mp (by simpa [FiniteProjection.join] using m)).1
  have val := unique _ b _ t (by rw [same]; exact root)
  unfold L
  rw [same,← val,join_split]


def Adapted (X : Set (Space n)) (k : ℕ) :=
  ∃ L : (Space k × Space (n-k)) ≃L[ℂ] Space n,
    ∀ᶠ t in 𝓝 0, L (0,t) ∈ X → t = 0

lemma extend {L : (Space n × ℂ) ≃L[ℂ] Space (n+1)}
    (le : k ≤ n) (iso : ∀ᶠ t in 𝓝 (0:ℂ), L (0,t) ∈ Y → t = 0)
    (sub : ∀ᶠ z in 𝓝 (0:Space n × ℂ), L z ∈ Y → z.1 ∈ X)
    (h : Adapted X k) : Adapted Y k := by
  obtain ⟨P,b⟩ := h
  let V : Space (n+1-k) ≃L[ℂ] Space (n-k) × ℂ :=
    (LinearEquiv.ofFinrankEq _ _ (by simp [Space,p013_l04,Module.finrank_prod]; omega)).toContinuousLinearEquiv
  let A := ((ContinuousLinearEquiv.refl ℂ (Space k)).prodCongr V).trans
    (ContinuousLinearEquiv.prodAssoc ℂ (Space k) (Space (n-k)) ℂ).symm
  let B := P.prodCongr (ContinuousLinearEquiv.refl ℂ ℂ)
  refine ⟨(A.trans B).trans L,?_⟩
  have l : Tendsto V (𝓝 0) (𝓝 0) := by simpa using V.continuous.tendsto 0
  have g : Tendsto (fun t => (P (0,(V t).1),(V t).2)) (𝓝 0) (𝓝 0) := by
    have cont : Continuous (fun t => (P (0,(V t).1),(V t).2)) := by fun_prop
    simpa [Prod.mk_zero_zero] using cont.tendsto 0
  filter_upwards [(continuous_fst.continuousAt.tendsto.comp l).eventually b,
    (continuous_snd.continuousAt.tendsto.comp l).eventually iso,g.eventually sub] with t ht i j
  change L (P (0,(V t).1),(V t).2) ∈ Y → t = 0
  intro y
  have z : (V t).1 = 0 := ht (j y)
  simp only [z,Prod.mk_zero_zero,map_zero] at y
  exact V.injective (by rw [map_zero]; exact Prod.ext z (i y))

lemma choose (a : EquationsAt 0 X) (m : 0 ∈ X) (le : k ≤ n)
    (h : BoundedBy X k) : Adapted X k := by
  induction n with
  | zero =>
    have e : k = 0 := Nat.eq_zero_of_le_zero le
    subst k
    exact ⟨(LinearEquiv.ofFinrankEq _ _
      (by simp [Space,p013_l04,Module.finrank_prod])).toContinuousLinearEquiv,
      .of_forall fun t _ => by funext i; have := i.isLt; omega⟩
  | succ n ih =>
    by_cases full : k = n+1
    · subst k
      unfold Adapted
      exact ⟨(LinearEquiv.ofFinrankEq _ _
        (by simp [Space,p013_l04,Module.finrank_prod])).toContinuousLinearEquiv,
        .of_forall fun t _ => by funext i; have := i.isLt; omega⟩
    have proper : X ∉ 𝓝 0 := fun i => full (le.antisymm
      (Eventually.self_of_nhds h _ (interior_chart i)))
    obtain ⟨f,eq,ne⟩ := AdaptedCylinder.equationAtBoundary a proper
    obtain ⟨A,_,_,_,⟨L,e⟩,k',_,ord⟩ := AdaptedCylinder.coordinates
      (eq.mono fun _ i => i.1) (eq.self_of_nhds.2 m) ne
    have same : (A : Space n × ℂ → Space (n+1)) = L := funext fun z => (e z).trans (zero_add _)
    rw [same] at ord
    let axis := fun t : ℂ => L (0,t)
    have diff : Differentiable ℂ axis := by unfold axis; fun_prop
    have l : Tendsto axis (𝓝 0) (𝓝 0) := by simpa [axis,Prod.mk_zero_zero] using diff.continuous.tendsto 0
    have an : AnalyticAt ℂ (f ∘ axis) 0 :=
      Complex.analyticAt_iff_eventually_differentiableAt.mpr
        ((l.eventually eq).mono fun _ t => t.1.comp _ (diff _))
    have away := an.eventually_eq_zero_or_eventually_ne_zero.resolve_left (fun i => by
      have t := analyticOrderAt_eq_top.mpr i
      change analyticOrderAt (fun w => f (L (0,w))) 0 = ⊤ at t
      rw [ord] at t
      exact ENat.coe_ne_top _ t)
    have iso : ∀ᶠ t in 𝓝 (0:ℂ), L (0,t) ∈ X → t = 0 := by
      filter_upwards [eventually_nhdsWithin_iff.mp away,l.eventually eq] with t nz j
      exact fun y => by_contra fun r => nz r (j.2 y)
    let T := AdaptedCylinder.split.trans L.toEquiv
    let Y := T ⁻¹' X
    have center : T 0 = 0 := by
      change L (AdaptedCylinder.split 0) = 0
      rw [show @AdaptedCylinder.split n 0 = 0 from Prod.ext (map_zero _) rfl,map_zero]
    have d : Differentiable ℂ T := L.differentiable.comp AdaptedCylinder.split_diff
    have di : Differentiable ℂ T.symm := join_diff.comp L.symm.differentiable
    have b : EquationsAt 0 Y := LocalElimination.pull (by rwa [center]) d
    have member : 0 ∈ Y := show T 0 ∈ X by rwa [center]
    have boundY : BoundedBy Y k := by
      have lim : Tendsto T (𝓝 0) (𝓝 0) := by simpa [center] using d.continuous.tendsto 0
      filter_upwards [lim.eventually h] with x hx
      intro r g
      apply hx r
      simpa [Y] using AdaptedCylinder.transport T.symm di d g
    have vertical : ∀ᶠ t in 𝓝 (0:ℂ), join ((0:Space n),t) ∈ Y → t = 0 := by
      simpa [Y,T,FiniteProjection.join] using iso
    obtain ⟨C⟩ := prepare member b vertical
    have lt : k ≤ n := by omega
    refine extend lt iso ?_ (ih C.baseAnalytic (C.origin member) lt (descend C b boundY))
    filter_upwards [join_lim.eventually C.projectNear] with z j
    rcases z with ⟨x,t⟩
    rw [base_join] at j
    simpa [Y,T,FiniteProjection.join] using! j

end VerticalPlane

/-- A linear change puts a dimension-k germ in a position with
isolated intersection with the coordinate plane over zero. -/
theorem p194_l39 {n k : ℕ} {X : Set (Space n)}
    (a : EquationsAt 0 X) (dim : LocalDimension X 0 k) : VerticalPlane.Adapted X k := by
  obtain ⟨_,g⟩ := closure_nonempty_iff.mp
    (show (closure {z | GraphAt X z k}).Nonempty from ⟨0,dim.2.1⟩)
  exact VerticalPlane.choose a dim.1 (dimension_bound g) (VerticalPlane.bound dim)
abbrev IsolatedVerticalPlane := @p194_l39


/-- For one defining equation, isolation of the vertical zero
is precisely finiteness of its order in that variable. -/
lemma isolated_iff_finite_order {n : ℕ} {f : Space n × ℂ → ℂ}
    (d : ∀ᶠ z in 𝓝 0, DifferentiableAt ℂ f z) :
    (∀ᶠ t in 𝓝 (0:ℂ), f (0,t) = 0 → t = 0) ↔
      analyticOrderAt (fun t => f (0,t)) 0 ≠ ⊤ := by
  have lim : Tendsto (fun t : ℂ => ((0:Space n),t)) (𝓝 0) (𝓝 0) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have an : AnalyticAt ℂ (fun t => f (0,t)) 0 :=
    Complex.analyticAt_iff_eventually_differentiableAt.mpr
      ((lim.eventually d).mono fun _ h => h.comp _ (f := fun t : ℂ => ((0:Space n),t)) (by fun_prop))
  constructor
  · intro h e
    obtain ⟨t,n,i,j⟩ := (eventually_mem_nhdsWithin.and
      ((h.and (analyticOrderAt_eq_top.mp e)).filter_mono
        (nhdsWithin_le_nhds (s := {(0:ℂ)}ᶜ)))).exists
    exact n (i j)
  intro ne
  have nz := an.eventually_eq_zero_or_eventually_ne_zero.resolve_left
    (fun e => ne (analyticOrderAt_eq_top.mpr e))
  exact (eventually_nhdsWithin_iff.mp nz).mono fun _ j e => by_contra fun n => j n e


end Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
