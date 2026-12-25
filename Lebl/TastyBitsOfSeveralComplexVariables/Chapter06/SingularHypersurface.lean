import Lebl.TastyBitsOfSeveralComplexVariables.Chapter06.PrincipalHypersurface
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter06.JointDiscriminant
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter06.ProjectionFrame

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
open Set Filter Chapter01 SheetSelection Polynomial Metric
open scoped Topology

namespace ProjectionFrame
open JointDiscriminant

variable {n k : ℕ} {p : Space (n+1)} {Y : Set (Space (n+1))}
    {P : Space n → ℂ[X]} {L : Coordinates n}

def coords (p : Space (n+1)) (L : Coordinates n) (y : Space (n+1)) := L.symm (y-p)

@[simp] lemma fromCoords (p : Space (n+1)) (L : Coordinates n) (y : Space (n+1)) :
    affine p L (coords p L y) = y := by simp [coords,affine,add_comm p]

@[simp] lemma toCoords (p : Space (n+1)) (L : Coordinates n) (z : Space n × ℂ) :
    coords p L (affine p L z) = z := by simp [coords,affine]

lemma diffCoords (p : Space (n+1)) (L : Coordinates n) : Differentiable ℂ (coords p L) := by
  unfold coords
  fun_prop

/-- Off a tilted discriminant the sheet is a graph in the tilted
coordinates. Return it to the original ambient space. -/
lemma onSheet {s r : ℝ} {U : Set (Space n)} {Δ : Space (n+n) → ℂ}
    (poly : WeierstrassPolynomial U k P)
    (valid : ∀ y ∈ ball 0 s, ∀ t ∈ closedBall (0:ℂ) r, point y t ∈ U)
    (discr : p178_l09 (ball 0 s) (ball 0 r) (sample P) k Δ)
    (e : Space n) {y : Space (n+1)} (member : y ∈ Y)
    (localEq : ∀ᶠ z in 𝓝 y, z ∈ Y ↔ (P (coords p L z).1).eval (coords p L z).2 = 0)
    (heightIn : (coords p L y).2 ∈ ball (0:ℂ) r)
    (inside : offset e (coords p L y) ∈ ball 0 s) (nz : Δ (offset e (coords p L y)) ≠ 0) :
    GraphAt Y y n := by
  let A : Space (n+1) ≃ Space (n+1) :=
    ⟨fun z => AdaptedCylinder.split.symm (tilt e (coords p L z)),
      fun z => affine p L ((tilt e).symm (AdaptedCylinder.split z)),
      fun z => by simp,fun z => by simp⟩
  have da : Differentiable ℂ A :=
    AdaptedCylinder.join_diff.comp ((tilt e).differentiable.comp (diffCoords p L))
  have db : Differentiable ℂ A.symm :=
    (show Differentiable ℂ (affine p L) by unfold affine; fun_prop).comp
      ((tilt e).symm.differentiable.comp AdaptedCylinder.split_diff)
  have ax (z) : axis e (base (A z)) = offset e (coords p L z) := by
    have b : base (A z) = (tilt e (coords p L z)).1 :=
      congrArg Prod.fst (AdaptedCylinder.split.apply_symm_apply _)
    rw [b]; rfl
  have eq (z) : sample P (axis e (base (A z)),A z 0) =
      (P (coords p L z).1).eval (coords p L z).2 := by
    rw [ax,show A z 0 = (coords p L z).2 from rfl]
    simp [sample,offset]
  have chart := JointDiscriminant.regular poly valid discr e (A y)
    (by rw [ax]; exact inside) (by rw [ax]; exact nz) heightIn
    ((eq y).trans (localEq.self_of_nhds.mp member))
  have carried := AdaptedCylinder.transport A da db chart
  rw [A.symm_apply_apply] at carried
  apply graph_germ _ carried
  filter_upwards [localEq] with z hz
  exact propext ((eq z).symm ▸ hz.symm : sample P (axis e (base (A z)),A z 0) = 0 ↔ z ∈ Y)


def test (V Y : Set (Space (n+1))) (g : Space (n+1) → ℂ) :=
  ∀ z ∈ V, DifferentiableAt ℂ g z ∧ (z ∈ Sing Y → g z = 0)

lemma rectangle {A B C : Type} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace C] {a : A} {b : B} {g : A × B → C} {S : Set C}
    (cg : Continuous g) (m : S ∈ 𝓝 (g (a,b))) :
    ∃ W ∈ 𝓝 a, ∃ V ∈ 𝓝 b, ∀ x ∈ W, ∀ y ∈ V, g (x,y) ∈ S := by
  obtain ⟨W,mw,V,mv,sub⟩ := mem_nhds_prod_iff.mp ((cg.tendsto (a,b)) m)
  exact ⟨W,mw,V,mv,fun x hx y hy => sub (show (x,y) ∈ W ×ˢ V from ⟨hx,hy⟩)⟩

lemma window (p : Space (n+1)) (L : Coordinates n) {s : ℝ} (sp : 0 < s) :
    ∃ W ∈ 𝓝 (0:Space n), ∃ V ∈ 𝓝 p, ∀ e ∈ W, ∀ y ∈ V, offset e (coords p L y) ∈ ball 0 s := by
  have joint : Continuous (fun z : Space n × Space (n+1) => offset z.1 (coords p L z.2)) := by
    unfold offset axis coords
    fun_prop
  refine rectangle (a := (0:Space n)) (b := p) (S := ball 0 s) joint ?_
  change ball (0:Space (n+n)) s ∈ 𝓝 (offset 0 (coords p L p))
  have start : offset (0:Space n) (coords p L p) = 0 := by
    simp only [coords,sub_self,map_zero,offset,axis,Prod.fst_zero,Prod.snd_zero,zero_smul,add_zero]
    exact map_zero (params n).symm
  rw [start]
  exact ball_mem_nhds _ sp

/-- The actual projection test used on pp. 191–192. The sampled
polynomial cuts out the variety along the entire tilted fiber in
the preparation disc. The discriminant is evaluated at the tilt
and the corresponding intercept. -/
def ProjectionAlong (p : Space (n+1)) (V Y : Set (Space (n+1)))
    (g : Space (n+1) → ℂ) (v : Space (n+1)) : Prop :=
  ∃ (L : Coordinates n) (e : Space n) (U : Set (Space n)) (k : ℕ)
    (P : Space n → ℂ[X]) (s r : ℝ) (Δ : Space (n+n) → ℂ),
    v = L (-e,1) ∧ 0 < s ∧ 0 < r ∧ WeierstrassPolynomial U k P ∧
    p178_l09 (ball 0 s) (ball 0 r) (sample P) k Δ ∧
    (∀ x ∈ ball 0 s, ∀ t ∈ ball (0:ℂ) r,
      point x t ∈ U ∧ (affine p L (point x t,t) ∈ Y ↔ sample P (x,t) = 0)) ∧
    ∀ z ∈ V, offset e (coords p L z) ∈ ball 0 s ∧ (coords p L z).2 ∈ ball (0:ℂ) r ∧
      g z = Δ (offset e (coords p L z))

lemma ProjectionAlong.restrict {W V : Set (Space (n+1))} {v : Space (n+1)} {g : Space (n+1) → ℂ}
    (projection : ProjectionAlong p W Y g v) (sub : V ⊆ W) : ProjectionAlong p V Y g v := by
  obtain ⟨L,e,U,k,P,s,r,Δ,dir,sp,rp,poly,discr,cut,hit⟩ := projection
  exact ⟨L,e,U,k,P,s,r,Δ,dir,sp,rp,poly,discr,cut,fun z m => hit z (sub m)⟩

def IsProjectionTest (p : Space (n+1)) (V Y : Set (Space (n+1)))
    (g : Space (n+1) → ℂ) : Prop :=
  ∃ v, ProjectionAlong p V Y g v

/-- Retain both the common tilt domain and the actual directions of
the fibers. The new direction of a tilt by e is L(-e,1). -/
lemma familyAlong {f : Space (n+1) → ℂ} (df : ∀ᶠ z in 𝓝 p, DifferentiableAt ℂ f z)
    (zset : Y =ᶠ[𝓝 p] {z | f z = 0}) (order : good f p L) :
    ∃ V ∈ 𝓝 p, ∃ (D : Set (Space n)) (G : Space n → Space (n+1) → ℂ),
      Chapter00.Domain D ∧ (∀ z ∈ V, DifferentiableOn ℂ (fun e => G e z) D) ∧
      (∀ e ∈ D, test V Y (G e) ∧ ProjectionAlong p V Y (G e) (L (-e,1))) ∧
      ∀ y ∈ V, y ∈ Y → ∀ h : Space (n+1) → ℂ,
      (∀ᶠ z in 𝓝 y, DifferentiableAt ℂ h z ∧ (z ∈ Y → h z = 0)) →
      fderiv ℂ h y (L (0,1)) ≠ 0 → ∃ e ∈ D, G e y ≠ 0 := by
  obtain ⟨k,_,ord⟩ := order
  have da : Differentiable ℂ (affine p L) := by unfold affine; fun_prop
  have lim : Tendsto (affine p L) (𝓝 0) (𝓝 p) := by
    simpa [affine] using da.continuous.tendsto 0
  have hol : ∀ᶠ z in 𝓝 0, DifferentiableAt ℂ (f ∘ affine p L) z :=
    (lim.eventually df).mono fun _ b => b.comp _ (da _)
  obtain ⟨m,a,r₀,B,Q,ap,rp₀,_,dense,poly,simple,eq⟩ := TiltedLines.sheetModel hol ord
  -- Shrink both radii to ensure the equation represents Y on the whole fiber.
  obtain ⟨δ,pos,localEq⟩ := Metric.mem_nhds_iff.mp (lim.eventually zset)
  let r := min r₀ δ
  have rp : 0 < r := lt_min rp₀ pos
  obtain ⟨b,bp,sub⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (inter_mem (ball_mem_nhds (0:Space n) ap) (ball_mem_nhds (0:Space n) pos))
      (p170_l18 poly rp))
  let U := ball (0:Space n) b
  have dist : WeierstrassPolynomial U m Q :=
    ⟨isOpen_ball,mem_ball_self bp,fun _ hx => poly.2.2.1 _ (sub hx).1.1,poly.2.2.2.1,
      fun i hi => (poly.2.2.2.2 i hi).mono fun _ hx => (sub hx).1.1⟩
  have near : U ⊆ closure B := fun _ hx => dense (sub hx).1.1
  have roots := fun x (hx : x ∈ U) => (sub hx).2
  obtain ⟨s,Δ,sp,valid,discr⟩ := family dist near simple rp roots
  have dc := diffCoords p L
  have lc : Tendsto (coords p L) (𝓝 p) (𝓝 0) := by
    simpa [coords] using dc.continuous.tendsto p
  obtain ⟨W,mw,V,mv,small⟩ := window p L sp
  have dom : ∀ᶠ y in 𝓝 p, (coords p L y).1 ∈ U ∧ (coords p L y).2 ∈ ball (0:ℂ) r :=
    lc.eventually ((isOpen_ball.prod isOpen_ball).eventually_mem
      (show (0:Space n × ℂ) ∈ U ×ˢ ball (0:ℂ) r from ⟨mem_ball_self bp,mem_ball_self rp⟩))
  have rep : ∀ᶠ y in 𝓝 p, y ∈ Y ↔ (Q (coords p L y).1).eval (coords p L y).2 = 0 := by
    filter_upwards [dom,zset] with y h t
    have e := eq (coords p L y) ⟨(sub h.1).1.1,ball_subset_ball (min_le_left r₀ δ) h.2⟩
    rw [Function.comp_apply,fromCoords] at e
    exact (iff_of_eq t).trans e.symm
  let A := {y ∈ V | (coords p L y).1 ∈ U ∧ (coords p L y).2 ∈ ball (0:ℂ) r ∧
    ∀ᶠ z in 𝓝 y, z ∈ Y ↔ (Q (coords p L z).1).eval (coords p L z).2 = 0}
  have hit {e y} (he : e ∈ W) (hy : y ∈ A) : offset e (coords p L y) ∈ ball 0 s :=
    small e he y hy.1
  obtain ⟨t,tp,smallTilt⟩ := Metric.mem_nhds_iff.mp mw
  let G (e : Space n) (z) := Δ (offset e (coords p L z))
  refine ⟨A,?_,ball 0 t,G,⟨isOpen_ball,isConnected_ball tp⟩,?_,?_,?_⟩
  · filter_upwards [mv,dom,eventually_eventually_nhds.mpr rep] with y h t v
    exact ⟨h,t.1,t.2,v⟩
  · intro z hz e he
    have d : Differentiable ℂ (fun e => offset e (coords p L z)) := by
      unfold offset axis
      fun_prop
    exact ((discr.1.differentiableAt (isOpen_ball.mem_nhds
      (hit (smallTilt he) hz))).comp e (d e)).differentiableWithinAt
  · intro e i
    have he := smallTilt i
    refine ⟨?_,L,e,U,m,Q,s,r,Δ,rfl,sp,rp,dist,discr,?_,fun z hz => ⟨hit he hz,hz.2.2.1,rfl⟩⟩
    · intro z hz
      constructor
      · have d : Differentiable ℂ (fun z => offset e (coords p L z)) := by
          unfold offset axis coords
          fun_prop
        exact (discr.1.differentiableAt (isOpen_ball.mem_nhds (hit he hz))).comp z (d z)
      · intro singular
        by_contra bad
        exact singular.2 ⟨n,onSheet dist valid discr e singular.1 hz.2.2.2 hz.2.2.1 (hit he hz) bad⟩
    intro x hx w hw
    have baseIn := valid x hx w (ball_subset_closedBall hw)
    have inDomain : (point x w,w) ∈ ball (0:Space n × ℂ) δ := by
      rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff]
      exact ⟨(sub baseIn).1.2,ball_subset_ball (min_le_right r₀ δ) hw⟩
    exact ⟨baseIn,(iff_of_eq (localEq inDomain)).trans
      (eq (point x w,w) ⟨(sub baseIn).1.1,ball_subset_ball (min_le_left r₀ δ) hw⟩).symm⟩
  intro y hy mem h dh trans
  have root := hy.2.2.2.self_of_nhds.mp mem
  have one : (Q (coords p L y).1).rootMultiplicity (coords p L y).2 = 1 := by
    apply simpleRoot (p := p) dist near simple hy.2.1 root L (h := h)
    · rw [fromCoords]; exact dh.mono fun _ t => t.1
    · have atY : Tendsto (affine p L) (𝓝 (coords p L y)) (𝓝 y) := by
        simpa only [fromCoords] using da.continuous.tendsto (coords p L y)
      filter_upwards [atY.eventually hy.2.2.2,atY.eventually dh] with z t m
      rw [toCoords] at t
      exact m.2 ∘ t.mpr
    · rw [fromCoords]; exact trans
  exact separate dist near simple rp roots discr hy.2.1 root one (ball_mem_nhds _ tp)
    (fun _ m => hit (smallTilt m) hy)

lemma testFamily {f : Space (n+1) → ℂ} (df : ∀ᶠ z in 𝓝 p, DifferentiableAt ℂ f z)
    (zset : Y =ᶠ[𝓝 p] {z | f z = 0}) (order : good f p L) :
    ∃ V ∈ 𝓝 p, ∃ (D : Set (Space n)) (G : Space n → Space (n+1) → ℂ),
      Chapter00.Domain D ∧ (∀ z ∈ V, DifferentiableOn ℂ (fun e => G e z) D) ∧
      (∀ e ∈ D, test V Y (G e) ∧ IsProjectionTest p V Y (G e)) ∧
      ∀ y ∈ V, y ∈ Y → ∀ h : Space (n+1) → ℂ,
      (∀ᶠ z in 𝓝 y, DifferentiableAt ℂ h z ∧ (z ∈ Y → h z = 0)) →
      fderiv ℂ h y (L (0,1)) ≠ 0 → ∃ e ∈ D, G e y ≠ 0 := by
  obtain ⟨V,near,D,G,dom,hol,tests,detect⟩ := familyAlong df zset order
  exact ⟨V,near,D,G,dom,hol,fun e i => ⟨(tests e i).1,_,(tests e i).2⟩,detect⟩

lemma tests {f : Space (n+1) → ℂ} (df : ∀ᶠ z in 𝓝 p, DifferentiableAt ℂ f z)
    (zset : Y =ᶠ[𝓝 p] {z | f z = 0}) (order : good f p L) :
    ∃ V ∈ 𝓝 p, ∀ y ∈ V, y ∈ Y → ∀ h : Space (n+1) → ℂ,
      (∀ᶠ z in 𝓝 y, DifferentiableAt ℂ h z ∧ (z ∈ Y → h z = 0)) →
      fderiv ℂ h y (L (0,1)) ≠ 0 → ∃ g, test V Y g ∧ g y ≠ 0 := by
  obtain ⟨V,near,D,G,_,_,tests,detect⟩ := testFamily df zset order
  refine ⟨V,near,?_⟩
  intro y hy member h dh trans
  obtain ⟨e,i,nz⟩ := detect y hy member h dh trans
  exact ⟨G e,(tests e i).1,nz⟩


lemma equations {U : Set (Space (n+1))} (analytic : Subvariety U Y)
    (pure : PureDimension Y n) (hp : p ∈ U) : EquationsAt p (Sing Y) := by
  by_cases member : p ∈ Y
  · obtain ⟨f,df,same,_⟩ := theorem_6_6_1
      (show PureGerm p Y n from ⟨U,Y,hp,analytic,EventuallyEq.rfl,pure⟩)
    have nonzero : ¬ f =ᶠ[𝓝 p] 0 := by
      intro zero
      have inside : Y ∈ 𝓝 p := by
        filter_upwards [same,zero] with z hz h
        exact Eq.mpr hz h
      have chart := interior_chart inside
      exact Nat.succ_ne_self n (exercise_6_5_6 chart (pure p ⟨_,chart⟩))
    obtain ⟨S,span,order⟩ := frame df (Eq.mp same.self_of_nhds member) nonzero
    choose L dir goodL using fun v : S => order v v.property
    choose W near separateAt using fun v => tests df same (goodL v)
    obtain ⟨V,sub,op,m⟩ := _root_.mem_nhds_iff.mp
      ((df.and same).and (eventually_all.mpr fun v => eventually_mem_set.mpr (near v)))
    have cut : test V Y f := fun z hz => ⟨(sub hz).1.1,fun a => Eq.mp (sub hz).1.2 a.1⟩
    refine ⟨V,{g | test V Y g},op,m,fun g hg z hz => (hg z hz).1.differentiableWithinAt,?_⟩
    intro y hy
    refine ⟨fun sing g hg => (hg y hy).2 sing,?_⟩
    intro all
    have mem : y ∈ Y := Eq.mpr (sub hy).1.2 (all f cut)
    refine ⟨mem,?_⟩
    intro reg
    obtain ⟨h,dh,ne⟩ := normal (pure y reg)
    obtain ⟨v,hv,trans⟩ := transverse span ne
    let i : S := ⟨v,hv⟩
    obtain ⟨g,van,nz⟩ := separateAt i y ((sub hy).2 i) mem h dh (by rw [dir]; exact trans)
    exact nz (all g fun z hz => van z ((sub hz).2 i))
  · have outside : p ∈ (closure Y)ᶜ := fun m => member (p183_l15 analytic ⟨hp,m⟩)
    refine ⟨_,{fun _ => 1},isClosed_closure.isOpen_compl,outside,?_,?_⟩
    · rintro _ ⟨⟩
      exact differentiableOn_const _
    · intro z hz
      exact ⟨fun m => (hz (subset_closure m.1)).elim,fun h =>
        (one_ne_zero (h _ rfl)).elim⟩

end ProjectionFrame

/-- Lebl's Theorem 6.6.5. In ambient dimension n+1 the singular
locus is analytic, and every regular patch of it has dimension
strictly below n. This formulation includes the empty locus. -/
theorem theorem_6_6_5 {n : ℕ} {U Y : Set (Space (n+1))}
    (analytic : Subvariety U Y) (pure : PureDimension Y n) :
    Subvariety U (Sing Y) ∧
    (Sing Y = ∅ ∨ ∃ l, GlobalDimension (Sing Y) l ∧ l + 2 ≤ n+1) := by
  have variety : Subvariety U (Sing Y) :=
    ⟨analytic.1,fun _ h => analytic.2.1 h.1,fun _ hp => ProjectionFrame.equations analytic pure hp⟩
  refine ⟨variety,?_⟩
  rcases (Sing Y).eq_empty_or_nonempty with h|m
  · exact Or.inl h
  obtain ⟨l,d,_⟩ := p186_l40 variety m
  obtain ⟨_,chart⟩ := d.1
  have lt := ExceptionalSet.singular analytic pure chart
  exact Or.inr ⟨l,d,by omega⟩
abbrev HypersurfaceSingularLocus := @theorem_6_6_5


end Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
