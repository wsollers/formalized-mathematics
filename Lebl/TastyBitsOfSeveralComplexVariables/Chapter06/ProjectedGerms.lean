import Lebl.TastyBitsOfSeveralComplexVariables.Chapter06.SingularDimension

/-!
## Finite projection of an analytic germ

The base is fixed. First eliminate the vertical variables successively,
then retain a scalar function of them by adding its graph before
elimination. Over a k-dimensional base each k-dimensional regular
chart projects to a set with nonempty interior. The projected analytic
germ must therefore fill a neighborhood of zero.
-/

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
open Set Filter Metric Chapter01 FiniteProjection SheetSelection
open scoped Topology

namespace SimultaneousPreparation

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] {m n k : ℕ}

lemma pull {X : Set F} {f : E → F} (analytic : EquationsAt (f 0) X)
    (d : Differentiable ℂ f) : EquationsAt 0 (f ⁻¹' X) := by
  obtain ⟨V,S,o,t,a,e⟩ := analytic
  refine ⟨_,(fun g => g ∘ f) '' S,o.preimage d.continuous,t,?_,?_⟩
  · rintro _ ⟨g,i,rfl⟩
    exact (a g i).comp d.differentiableOn (fun _ j => j)
  intro y j
  rw [mem_preimage,e _ j]
  simp

/-- Eliminate one coordinate at a time. The two neighborhood conditions
identify the projected germ, independently of how small a neighborhood
upstairs is prescribed. -/
lemma eliminate [FiniteDimensional ℂ E] {Y : Set (E × Space m)} (a : EquationsAt 0 Y)
    (center : 0 ∈ Y) (iso : ∀ᶠ t in 𝓝 0, ((0:E),t) ∈ Y → t = 0) :
    ∃ Z : Set E, EquationsAt 0 Z ∧
      (∀ᶠ z in 𝓝 0, z ∈ Y → z.1 ∈ Z) ∧
      ∀ p : E × Space m → Prop, (∀ᶠ z in 𝓝 0, p z) →
        ∀ᶠ x in 𝓝 0, x ∈ Z → ∃ t, (x,t) ∈ Y ∧ p (x,t) := by
  induction m with
  | zero =>
    let f := fun x : E => (x,(0:Space 0))
    have diff : Differentiable ℂ f := by unfold f; fun_prop
    refine ⟨f ⁻¹' Y,pull a diff,.of_forall fun x i => ?_,?_⟩
    · exact (show f x.1 = x from Prod.ext rfl (Subsingleton.elim _ _)).symm ▸ i
    intro p h
    exact ((diff.continuous.tendsto 0).eventually h).mono fun _ i j => ⟨0,j,i⟩
  | succ m ih =>
    -- Use the elementary one-coordinate elimination theorem in the
    -- frame consisting of the base and all remaining vertical axes.
    let n := Module.finrank ℂ (E × Space m)
    let L : (E × Space m) ≃L[ℂ] Space n :=
      (LinearEquiv.ofFinrankEq _ _ (by simp [Space,p013_l04,n])).toContinuousLinearEquiv
    let T (z : Space (n+1)) := ((L.symm (base z)).1,join ((L.symm (base z)).2,z 0))
    have diff : Differentiable ℂ T :=
      (L.symm.differentiable.comp base.differentiable).fst.prodMk
        (join_diff.comp ((L.symm.differentiable.comp base.differentiable).snd.prodMk
          (differentiable_apply 0)))
    have cen : T 0 = 0 := by simp [T,Prod.mk_zero_zero,show @join m 0 = 0 from join_zero]
    have ax : Tendsto (fun t : ℂ => ((0:Space m),t)) (𝓝 0) (𝓝 0) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    have v : ∀ᶠ t in 𝓝 (0:ℂ), join ((0:Space n),t) ∈ T ⁻¹' Y → t = 0 := by
      filter_upwards [(join_lim.comp ax).eventually iso] with t h
      intro j
      have e : join ((0:Space m),t) = 0 := h (by simpa [T] using j)
      simpa using congrArg (fun z => z 0) e
    have data : EquationsAt 0 (T ⁻¹' Y) := pull (by rwa [cen]) diff
    obtain ⟨A⟩ := prepare (show T 0 ∈ Y by rwa [cen]) data v
    let W := L ⁻¹' A.lower
    have eq : EquationsAt 0 W :=
      pull (by rw [map_zero];exact A.baseAnalytic) L.differentiable
    have orig : 0 ∈ W := by
      rw [show W = L ⁻¹' A.lower from rfl,mem_preimage,map_zero]
      exact A.origin (show T 0 ∈ Y by rwa [cen])
    have ll : Tendsto L (𝓝 0) (𝓝 0) := by simpa using L.continuous.tendsto 0
    have lift (p : E × Space (m+1) → Prop) (h : ∀ᶠ z in 𝓝 0, p z) :
        ∀ᶠ z in 𝓝 0, z ∈ W → ∃ t, (z.1,join (z.2,t)) ∈ Y ∧ p (z.1,join (z.2,t)) := by
      have tl : Tendsto T (𝓝 0) (𝓝 0) := by simpa [cen] using diff.continuous.tendsto 0
      filter_upwards [ll.eventually (A.liftNear ((tl.comp join_lim).eventually h))] with z i
      intro j
      obtain ⟨t,b,_,c⟩ := i j
      exact ⟨t,by simpa [T] using b,by simpa [T] using c⟩
    have axial : Tendsto (fun u : Space m => ((0:E),u)) (𝓝 0) (𝓝 0) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    -- A point in the lower central fiber lifts to the original central
    -- fiber, so the isolation hypothesis survives this projection.
    have isolated : ∀ᶠ u in 𝓝 0, ((0:E),u) ∈ W → u = 0 := by
      filter_upwards [axial.eventually (lift (fun z => ((0:E),z.2) ∈ Y → z.2 = 0)
        ((continuous_snd.tendsto (0:E × Space (m+1))).eventually iso))] with u i
      intro m
      obtain ⟨t,y,b⟩ := i m
      simpa using congrArg base (b y)
    obtain ⟨Z,hol,proj,up⟩ := ih eq orig isolated
    refine ⟨Z,hol,?_,?_⟩
    · let H (z : E × Space (m+1)) := (z.1,base z.2)
      have c : Continuous H := continuous_fst.prodMk (base.continuous.comp continuous_snd)
      have lim : Tendsto H (𝓝 0) (𝓝 0) := by simpa [H,Prod.mk_zero_zero] using c.tendsto 0
      have l := (ll.comp lim).prodMk_nhds ((continuous_apply 0).comp
        (continuous_snd (X := E) (Y := Space (m+1))) |>.tendsto 0)
      filter_upwards [lim.eventually proj,(join_lim.comp l).eventually A.projectNear] with z i j
      intro m
      apply i
      have mem : join (L (H z),z.2 0) ∈ T ⁻¹' Y := by simpa [T,H] using m
      simpa [W] using j mem
    intro p h
    filter_upwards [up _ (lift p h)] with x i
    intro b
    obtain ⟨u,g,j⟩ := i b
    obtain ⟨t,m,h⟩ := j g
    exact ⟨join (u,t),m,h⟩

/-- Add one scalar coordinate before projecting. The resulting image
germ is analytic and its vertical axis still meets it only at zero. -/
lemma scalarImage {Y : Set (Space k × Space m)} (a : EquationsAt 0 Y)
    (center : 0 ∈ Y) (iso : ∀ᶠ t in 𝓝 0, ((0:Space k),t) ∈ Y → t = 0)
    (f : Space m → ℂ) (d : Differentiable ℂ f) (zero : f 0 = 0) :
    ∃ Z : Set (Space k × ℂ), EquationsAt 0 Z ∧ 0 ∈ Z ∧
      (∀ᶠ z in 𝓝 0, z ∈ Y → (z.1,f z.2) ∈ Z) ∧
      ∀ᶠ t in 𝓝 0, ((0:Space k),t) ∈ Z → t = 0 := by
  let L (z : (Space k × ℂ) × Space m) := (z.1.1,z.2)
  let g (z : (Space k × ℂ) × Space m) := z.1.2 - f z.2
  let W := (L ⁻¹' Y) ∩ {z | g z = 0}
  have h : EquationsAt 0 W := meet_equations (pull a (by unfold L;fun_prop))
    (equation_germ (.of_forall fun _ => by unfold g;fun_prop))
  have mem : 0 ∈ W := ⟨center,by simp [g,zero]⟩
  obtain ⟨Z,analytic,proj,lift⟩ := eliminate h mem (iso.mono fun _ t b => t b.1)
  have c : Continuous (fun z : Space k × Space m => ((z.1,f z.2),z.2)) := by have := d.continuous;fun_prop
  have l : Tendsto (fun z : Space k × Space m => ((z.1,f z.2),z.2)) (𝓝 0) (𝓝 0) := by
    simpa [zero,Prod.mk_zero_zero] using c.tendsto 0
  refine ⟨Z,analytic,proj.self_of_nhds mem,?_,?_⟩
  · filter_upwards [l.eventually proj] with z h
    exact fun i => h ⟨i,sub_self _⟩
  have axis : Tendsto (fun t : ℂ => ((0:Space k),t)) (𝓝 0) (𝓝 0) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  filter_upwards [axis.eventually (lift (fun z => ((0:Space k),z.2) ∈ Y → z.2 = 0)
    ((continuous_snd.tendsto (0:(Space k × ℂ) × Space m)).eventually iso))] with t i
  intro b
  obtain ⟨u,⟨v,q⟩,r⟩ := i b
  have eu : u = 0 := r v
  change t - f u = 0 at q
  simpa [eu,zero] using q

/-- Prepare one equation for the projected analytic germ. -/
lemma scalarPolynomial {Y : Set (Space k × Space m)} (a : EquationsAt 0 Y)
    (center : 0 ∈ Y) (iso : ∀ᶠ t in 𝓝 0, ((0:Space k),t) ∈ Y → t = 0)
    (f : Space m → ℂ) (d : Differentiable ℂ f) (zero : f 0 = 0) :
    ∃ (V : Set (Space k)) (r : ℕ) (P : Space k → Polynomial ℂ),
      0 < r ∧ WeierstrassPolynomial V r P ∧
      ∀ᶠ z in 𝓝 0, z ∈ Y → (P z.1).eval (f z.2) = 0 := by
  obtain ⟨Z,h,mem,proj,tiny⟩ := scalarImage a center iso f d zero
  let T := @AdaptedCylinder.split k
  have e : T 0 = 0 := Prod.ext (map_zero _) rfl
  have eq : EquationsAt 0 (T ⁻¹' Z) := pull (by rwa [e]) AdaptedCylinder.split_diff
  have origin : T 0 ∈ Z := by rwa [e]
  have iv : ∀ᶠ t in 𝓝 (0:ℂ), join ((0:Space k),t) ∈ T ⁻¹' Z → t = 0 := by
    simpa [T,FiniteProjection.join] using tiny
  obtain ⟨A⟩ := prepare (Y := T ⁻¹' Z) origin eq iv
  have c : Continuous (fun z : Space k × Space m => (z.1,f z.2)) := by have := d.continuous;fun_prop
  have lim : Tendsto (fun z : Space k × Space m => (z.1,f z.2)) (𝓝 0) (𝓝 0) := by
    simpa [zero,Prod.mk_zero_zero] using c.tendsto 0
  refine ⟨A.domain,A.degree,A.poly,A.positive,A.distinguished,?_⟩
  filter_upwards [proj,lim.eventually A.equations] with z i j
  intro b
  exact (j.mp (by simpa [T,FiniteProjection.join] using i b)).1

/-- Inside any nonempty open parameter patch, a coordinate constrained
by a monic polynomial becomes single-valued over the projected patch
after a further restriction. Subtract its current value to make it
the root of height zero. -/
lemma separate {V U : Set (Space k)} {b : Space k → Space k} {h : Space k → ℂ}
    {P : Space k → Polynomial ℂ} {r : ℕ}
    (o : IsOpen U) (ne : U.Nonempty) (db : DifferentiableOn ℂ b U)
    (dh : DifferentiableOn ℂ h U) (into : MapsTo b U V)
    (poly : WeierstrassPolynomial V r P) (root : ∀ x ∈ U, (P (b x)).eval (h x) = 0) :
    ∃ W ⊆ U, IsOpen W ∧ W.Nonempty ∧ ∀ x ∈ W, ∀ y ∈ W, b x = b y → h x = h y := by
  let F (z : Space k × ℂ) := (P (b z.1)).eval (z.2 + h z.1)
  have hol : DifferentiableOn ℂ F (U ×ˢ ball 0 1) :=
    (weier_diff poly univ).comp
      (show DifferentiableOn ℂ (fun z : Space k × ℂ => (b z.1,z.2 + h z.1))
        (U ×ˢ ball 0 1) from
        (db.comp differentiableOn_fst (fun _ t => t.1)).prodMk
          (differentiableOn_snd.add (dh.comp differentiableOn_fst (fun _ t => t.1))))
      (fun _ t => ⟨into t.1,trivial⟩)
  obtain ⟨a,ha⟩ := ne
  obtain ⟨t,ht,away⟩ : ∃ t ∈ ball (0:ℂ) 1, F (a,t) ≠ 0 := by
    by_contra! all
    apply infinite_of_mem_nhds (0:ℂ) (ball_mem_nhds _ one_pos)
    have fin := (P (b a)).roots.toFinset.finite_toSet.preimage
      (Set.injOn_of_injective (f := fun t : ℂ => t+h a) (fun _ _ q => add_right_cancel q))
    exact fin.subset fun t i => Multiset.mem_toFinset.mpr
      ((Polynomial.mem_roots (poly.2.2.1 _ (into ha)).1.ne_zero).mpr (all t i))
  obtain ⟨p,hp,unique⟩ := separateSection o one_pos hol
    (fun x i => by simpa [F] using root x i) ha ht away
  let L (z : Space k × Space k) := (z.1,h z.2 - h z.1)
  have c : ContinuousAt h p := dh.continuousOn.continuousAt (o.mem_nhds hp)
  have lim : Tendsto L (𝓝 (p,p)) (𝓝 (p,0)) := by
    have t : ContinuousAt L (p,p) := continuousAt_fst.prodMk
      ((c.comp continuousAt_snd).sub (c.comp continuousAt_fst))
    simpa [L] using t.tendsto
  obtain ⟨s,pos,sub⟩ := Metric.mem_nhds_iff.mp (lim.eventually unique)
  let W := U ∩ ball p s
  have inside : p ∈ W := ⟨hp,mem_ball_self pos⟩
  refine ⟨W,inter_subset_left,o.inter isOpen_ball,⟨p,inside⟩,?_⟩
  intro x hx y hy same
  have u := sub (show (x,y) ∈ ball (p,p) s by rw [mem_ball,Prod.dist_eq];exact max_lt hx.2 hy.2)
  exact (sub_eq_zero.mp (show h y - h x = 0 from
    u (by simp [F,L,same,root y hy.1]))).symm

/-- Separate the roots one coordinate at a time, retaining a nonempty
open parameter patch at each step. On the last patch the base map is
injective, so the holomorphic inverse theorem supplies an open image. -/
lemma openImage {U : Set (Space k)} {b : Space k → Space k} {h : Space k → Space m}
    {V : Fin m → Set (Space k)} {r : Fin m → ℕ} {P : Fin m → Space k → Polynomial ℂ}
    (o : IsOpen U) (ne : U.Nonempty) (db : DifferentiableOn ℂ b U)
    (dh : DifferentiableOn ℂ h U) (inj : InjOn (fun z => (b z,h z)) U)
    (into : ∀ i, MapsTo b U (V i)) (poly : ∀ i, WeierstrassPolynomial (V i) (r i) (P i))
    (root : ∀ x ∈ U, ∀ i, (P i (b x)).eval (h x i) = 0) :
    ∃ W ⊆ b '' U, IsOpen W ∧ W.Nonempty := by
  have select (s : Finset (Fin m)) : ∃ W ⊆ U, IsOpen W ∧ W.Nonempty ∧
      ∀ x ∈ W, ∀ y ∈ W, b x = b y → ∀ i ∈ s, h x i = h y i := by
    induction s using Finset.induction_on with
    | empty => exact ⟨U,Subset.rfl,o,ne,by simp⟩
    | @insert i s _ ih =>
      obtain ⟨D,inc,op,mbr,prev⟩ := ih
      obtain ⟨W,sub,w,v,eq⟩ := separate op mbr (db.mono inc)
        ((differentiableOn_pi.mp dh i).mono inc) (fun _ m => into i (inc m)) (poly i)
        (fun x j => root x (inc j) i)
      refine ⟨W,sub.trans inc,w,v,?_⟩
      intro x hx y hy same j mem
      rcases Finset.mem_insert.mp mem with rfl|t
      · exact eq _ hx _ hy same
      exact prev _ (sub hx) _ (sub hy) same j t
  obtain ⟨D,inc,op,⟨a,ha⟩,eq⟩ := select Finset.univ
  have one : InjOn b D := fun x i y j same =>
    inj (inc i) (inc j) (Prod.ext same (funext fun l => eq x i y j same l (Finset.mem_univ _)))
  have hol := (map_iff op).mpr (db.mono inc)
  obtain ⟨A,B,g,_,w,_,m,sub,_,_,_,maps,_,inv⟩ :=
    exercise_1_3_6 op hol ha (theorem_1_6_6 op hol one _ ha)
  exact ⟨B,fun z j => ⟨g z,inc (sub (maps j)),inv j⟩,w,⟨_,m⟩⟩

/-- Any regular chart in the original germ sees a nonempty open
set in the base. -/
lemma chartImage {X : Set (Space n)} {p : Space n} {q : Space n} (chart : GraphAt X q k)
    (L : (Space k × Space m) ≃L[ℂ] Space n)
    {V : Fin m → Set (Space k)} {r : Fin m → ℕ} {P : Fin m → Space k → Polynomial ℂ}
    (poly : ∀ i, WeierstrassPolynomial (V i) (r i) (P i))
    {B : Set (Space k)}
    (good : ∀ᶠ y in 𝓝 (L.symm (q-p)), p + L y ∈ X →
      y.1 ∈ B ∧ ∀ i, y.1 ∈ V i ∧ (P i y.1).eval (y.2 i) = 0) :
    ∃ W ⊆ B, IsOpen W ∧ W.Nonempty := by
  obtain ⟨mbr,j,g,d,left⟩ := chart
  let G := fun x => L.symm (g x-p)
  let c := axes j q
  have center : g c = q := left.self_of_nhds mbr
  have lim : Tendsto g (𝓝 c) (𝓝 q) := by
    simpa only [center] using (show ContinuousAt g c from d.self_of_nhds.1.continuousAt).tendsto
  have gl : Tendsto G (𝓝 c) (𝓝 (L.symm (q-p))) :=
    L.symm.continuous.continuousAt.tendsto.comp (lim.sub_const p)
  obtain ⟨U,h,o,a⟩ := _root_.mem_nhds_iff.mp (d.and (gl.eventually good))
  have dg : DifferentiableOn ℂ G U := fun x i =>
    (L.symm.differentiableAt.comp _ ((h i).1.1.sub_const p)).differentiableWithinAt
  have one : InjOn G U := by
    intro x i y l eq
    have same := sub_left_inj.mp (L.symm.injective eq)
    exact (h i).1.2.2.symm.trans (by rw [same];exact (h l).1.2.2)
  have all (x) (i : x ∈ U) : (G x).1 ∈ B ∧ ∀ t, (G x).1 ∈ V t ∧
      (P t (G x).1).eval ((G x).2 t) = 0 := by
    apply (h i).2
    simpa [G,add_comm p] using (h i).1.2.1
  obtain ⟨W,sub,w,ne⟩ := openImage o ⟨c,a⟩ dg.fst dg.snd one
    (fun t x i => ((all x i).2 t).1) poly (fun x i t => ((all x i).2 t).2)
  exact ⟨W,sub.trans (image_subset_iff.mpr fun x i => (all x i).1),w,ne⟩

/-- Every local equation of the projected germ vanishes on an open
subset of the defining ball. Hence it vanishes throughout that ball. -/
lemma fullBase {X : Set (Space n)} {p : Space n}
    (dense : p ∈ closure {q | GraphAt X q k}) (L : (Space k × Space m) ≃L[ℂ] Space n)
    {V : Fin m → Set (Space k)} {r : Fin m → ℕ} {P : Fin m → Space k → Polynomial ℂ}
    (poly : ∀ i, WeierstrassPolynomial (V i) (r i) (P i))
    (root : ∀ᶠ z in 𝓝 0, p + L z ∈ X → ∀ i, (P i z.1).eval (z.2 i) = 0)
    {Z : Set (Space k)} (a : EquationsAt 0 Z)
    (proj : ∀ᶠ z in 𝓝 0, p + L z ∈ X → z.1 ∈ Z) : Z ∈ 𝓝 0 := by
  obtain ⟨U,F,o,zero,d,e⟩ := a
  obtain ⟨s,pos,inc⟩ := Metric.mem_nhds_iff.mp (o.mem_nhds zero)
  let B := ball (0 : Space k) s
  have va : ∀ᶠ x in 𝓝 (0 : Space k), ∀ i, x ∈ V i :=
    eventually_all.mpr fun i => (poly i).1.eventually_mem (poly i).2.1
  have g : ∀ᶠ y in 𝓝 (0 : Space k × Space m), p + L y ∈ X →
      y.1 ∈ B ∩ Z ∧ ∀ i, y.1 ∈ V i ∧ (P i y.1).eval (y.2 i) = 0 := by
    filter_upwards [proj,root,(continuous_fst.tendsto (0:Space k × Space m)).eventually
      (va.and (isOpen_ball.eventually_mem (mem_ball_self pos)))] with y i h u
    exact fun j => ⟨⟨u.2,i j⟩,fun t => ⟨u.1 t,h j t⟩⟩
  have l : Tendsto (fun q => L.symm (q-p)) (𝓝 p) (𝓝 0) := by
    simpa using (show Continuous (fun q => L.symm (q-p)) by fun_prop).tendsto p
  obtain ⟨q,near,chart⟩ := mem_closure_iff_nhds.mp dense _ (l.eventually g.eventually_nhds)
  obtain ⟨W,sub,w,⟨x,t⟩⟩ := chartImage chart L poly near
  filter_upwards [ball_mem_nhds 0 pos] with y j
  apply (e y (inc j)).mpr
  intro f i
  apply Chapter03.extend_germ ⟨isOpen_ball,isConnected_ball pos⟩
    ((d f i).mono inc) (differentiableOn_const 0) (sub t).1 _ j
  exact (w.eventually_mem t).mono fun z hz => (e z (inc (sub hz).1)).mp (sub hz).2 f i

end SimultaneousPreparation
end Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
