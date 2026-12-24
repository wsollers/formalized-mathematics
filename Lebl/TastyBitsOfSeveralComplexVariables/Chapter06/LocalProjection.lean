import Lebl.TastyBitsOfSeveralComplexVariables.Chapter06.SmallRepresentatives
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter06.GlobalSheets

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
open Chapter01 Set Filter SheetSelection Polynomial Metric
open scoped Topology
variable {n m k : ℕ} {U : Set (Space n)} {D : Set ℂ} {V Y Z : Set (Space (n+1))}
  {P : Space n → ℂ[X]} {Δ : Space n → ℂ}

namespace LocalProjection

lemma oneFactor {r : ℕ} (analytic : Subvariety V Y) (member : 0 ∈ Y)
    (irr : ¬ definition_6_7_1 Y 0)
    (A : Space (n+1) ≃ Space (n+1)) (center : A 0 = 0)
    (da : Differentiable ℂ A) (db : Differentiable ℂ A.symm)
    (inside : 0 ∈ tube U D) (opened : IsOpen (tube U D))
    (F : Fin r → Space (n+1) → ℂ) (d : ∀ i, DifferentiableOn ℂ (F i) (tube U D))
    (equation : ∀ z ∈ tube U D, (∏ i, F i z) = 0 ↔ A z ∈ Y) :
    ∃ i, ∀ᶠ z in 𝓝 0, A z ∈ Y → F i z = 0 := by
  let S := fun i => {x | F i (A.symm x) = 0}
  have inv : A.symm 0 = 0 := A.symm_apply_eq.mpr center.symm
  have near := db.continuous.continuousAt.preimage_mem_nhds
    (opened.mem_nhds (show A.symm 0 ∈ tube U D by rwa [inv]))
  have localData (i) : EquationsAt 0 (S i) := by
    apply equation_germ (f := fun x => F i (A.symm x))
    filter_upwards [near] with z hz
    exact ((d i).differentiableAt (opened.mem_nhds hz)).comp _ (db z)
  have cover : Y =ᶠ[𝓝 0] (⋃ i, S i : Set (Space (n+1))) := by
    filter_upwards [near] with z hz
    have h := equation _ hz
    rw [A.apply_symm_apply] at h
    change (z ∈ Y) = (z ∈ ⋃ i, S i)
    exact propext (h.symm.trans (by simp [Finset.prod_eq_zero_iff,S]))
  obtain ⟨i,eq⟩ := SmallRepresentatives.capture (analytic.2.2 _ (analytic.2.1 member))
    member irr localData cover
  have lim : Tendsto A (𝓝 0) (𝓝 0) := by simpa [center] using da.continuous.tendsto 0
  refine ⟨i,?_⟩
  filter_upwards [lim.eventually eq] with z hz
  intro h
  simpa [S] using (show A z ∈ S i from Eq.mpr hz h)


/-- All component polynomials specialize to powers of the vertical
variable. Each component therefore approaches the origin, where the
single factor obtained by primality already cuts out the whole germ. -/
lemma connected (analytic : Subvariety V Y) (member : 0 ∈ Y)
    (irr : ¬ definition_6_7_1 Y 0)
    (A : Space (n+1) ≃ Space (n+1)) (center : A 0 = 0)
    (da : Differentiable ℂ A) (db : Differentiable ℂ A.symm)
    (u : Chapter00.Domain U) (d : Chapter00.Domain D) (inside : 0 ∈ tube U D)
    (bounded : Bornology.IsBounded D) (poly : WeierstrassPolynomial U m P)
    (hyper : Hypervariety (tube U D) Z) (eq : Z = tube U D ∩ A ⁻¹' Y)
    (cut : ∀ z ∈ Z, (P (base z)).eval (z 0) = 0)
    (discr : p178_l09 U D (fun z => (P z.1).eval z.2) k Δ) :
    let B := regularSet U Δ
    let H := Z ∩ tube B D
    Z ⊆ closure H ∧ IsConnected H ∧ ∃ Q : Space n → ℂ[X],
      DifferentiableOn ℂ (fun z => (Q z.1).eval z.2) (B ×ˢ D) ∧
      ∀ x ∈ B, ∀ t : ℂ, (Q x).eval t = 0 ↔ t ∈ values H x := by
  intro B H
  obtain ⟨dense,r,_,S,Q,degree,_,all,factors,_,zero⟩ :=
    p188_l54 u d bounded poly hyper.1 hyper.2 cut discr
  let F := fun i (z : Space (n+1)) => (Q i (base z)).eval (z 0)
  have diff (i) : DifferentiableOn ℂ (F i) (tube U D) :=
    (weier_diff (factors i).2.1 D).comp
      (base.differentiable.prodMk (differentiable_apply 0)).differentiableOn fun _ h => h
  obtain ⟨i,near⟩ := oneFactor analytic member irr A center da db inside hyper.1.1 F diff
    (fun z hz => (zero _ hz).trans (by rw [eq,mem_inter_iff,and_iff_right hz,mem_preimage]))
  obtain ⟨p,hp,comp⟩ := all.subset (mem_range_self i)
  have whole : H = S i := by
    refine Subset.antisymm ?_ (comp ▸ connectedComponentIn_subset H p)
    intro z hz
    obtain ⟨j,hj⟩ := all.symm.subset (mem_image_of_mem (connectedComponentIn H) hz)
    have above : 0 ∈ closure (S j) := by
      apply ((factors j).2.2.2 0 inside).mp
      simp [map_zero,(factors j).2.1.2.2.2.1,zero_pow (factors j).1.ne']
    obtain ⟨y,hy,loc⟩ := (mem_closure_iff_frequently.mp above).and_eventually near |>.exists
    have my : y ∈ connectedComponentIn H z := hj.subset hy
    have h : y ∈ H := connectedComponentIn_subset _ _ my
    have root := loc (show A y ∈ Y from (eq.subset h.1).2)
    have sy := ((factors i).2.2.1 _ h.2.1).2 (y 0) |>.mp root
    rw [ComponentFactor.join_base] at sy
    have py : y ∈ connectedComponentIn H p := comp.symm.subset sy
    rw [← comp,connectedComponentIn_eq py,← connectedComponentIn_eq my]
    exact mem_connectedComponentIn hz
  refine ⟨dense,?_,Q i,(weier_diff (factors i).2.1 D).mono
    (Set.prod_mono inter_subset_left Subset.rfl),?_⟩
  · rw [whole,← comp]
    exact isConnected_connectedComponentIn_iff.mpr hp
  · rw [whole]
    exact fun x hx => ((factors i).2.2.1 x hx).2


lemma proper (analytic : Subvariety (tube U D) Z) (bounded : Bornology.IsBounded D)
    (avoid : ∀ z ∈ closure Z, base z ∈ U → z 0 ∉ frontier D) :
    properOn Z U base := by
  refine ⟨base.continuous.continuousOn,fun _ h => (analytic.2.1 h).1,?_⟩
  intro K sub compact
  have eq : Z ∩ base ⁻¹' K = closure Z ∩ tube K (closure D) := by
    ext z
    refine ⟨fun h => ⟨subset_closure h.1,h.2,subset_closure (analytic.2.1 h.1).2⟩,?_⟩
    rintro ⟨mem,x,t⟩
    have vertical : z 0 ∈ D := by
      by_contra ne
      exact avoid z mem (sub x) ⟨t,fun h => ne (interior_subset h)⟩
    exact ⟨p183_l15 analytic ⟨⟨sub x,vertical⟩,mem⟩,x⟩
  have image : tube K (closure D) =
      (@AdaptedCylinder.split n).symm '' (K ×ˢ closure D) := by
    rw [Equiv.image_symm_eq_preimage]
    rfl
  rw [eq,image]
  exact ((compact.prod bounded.isCompact_closure).image
    AdaptedCylinder.join_diff.continuous).inter_left isClosed_closure

lemma covering {B : Set (Space n)} {H : Set (Space (n+1))} {Q : Space n → ℂ[X]}
    (op : IsOpen B) (d : IsOpen D) (sub : H ⊆ tube B D)
    (diff : DifferentiableOn ℂ (fun z => (Q z.1).eval z.2) (B ×ˢ D))
    (roots : ∀ x ∈ B, ∀ t : ℂ, (Q x).eval t = 0 ↔ t ∈ values H x)
    (counts : ∀ x ∈ B, (values H x).ncard = k ∧
      ∃ W, Chapter00.Domain W ∧ x ∈ W ∧ W ⊆ B ∧ ordered H W k) :
    IsCoveringMapOn (fun z : H => base z.val) B := by
  let F := fun z : Space n × ℂ => (Q z.1).eval z.2
  let π : RootSheets.Graph D F → Space n := RootSheets.base
  have count (x) (hx : x ∈ B) : (zerosAt F D x).Finite ∧ (zerosAt F D x).ncard = k := by
    have e : zerosAt F D x = values H x := by
      ext t
      exact ⟨fun h => (roots _ hx _).mp h.2,fun h => ⟨(sub h).2,(roots _ hx _).mpr h⟩⟩
    rw [e]
    obtain ⟨card,W,_,mem,_,β,_,all⟩ := counts _ hx
    exact ⟨(all _ mem).2.symm ▸ finite_range _,card⟩
  have cov : IsCoveringMapOn π B := RootSheets.covering op d diff count
  have root (z : H) : F (AdaptedCylinder.split z.val) = 0 := by
    apply (roots _ (sub z.property).1 _).mpr
    change Fin.cons (z.val 0) (base z.val) ∈ H
    rw [ComponentFactor.join_base]
    exact z.property
  let e : H ≃ₜ (π ⁻¹' B) :=
    { toFun := fun z => ⟨⟨AdaptedCylinder.split z.val,(sub z.property).2,root z⟩,(sub z.property).1⟩
      invFun := fun y => ⟨AdaptedCylinder.split.symm y.val.val,
        (roots _ y.property _).mp y.val.property.2⟩
      left_inv := fun z => Subtype.ext (AdaptedCylinder.split.symm_apply_apply z.val)
      right_inv := fun y => Subtype.ext (Subtype.ext (AdaptedCylinder.split.apply_symm_apply y.val.val))
      continuous_toFun := ((AdaptedCylinder.split_diff.continuous.comp
        continuous_subtype_val).subtype_mk _).subtype_mk _
      continuous_invFun := (AdaptedCylinder.join_diff.continuous.comp
        (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _ }
  exact IsCoveringMapOn.of_isCoveringMap_subtype op (fun z => (sub z.property).1)
    (cov.isCoveringMap_restrictPreimage.comp_homeomorph e)


end LocalProjection

/-- Exercise 6.7.4. Supplied proof of all three conclusions of local
parametrization in pure codimension one. The inverse branches are
the distinct holomorphic graphs in the local orderings. -/
theorem exercise_6_7_4 (h : PureGerm 0 Y n) (member : 0 ∈ Y)
    (irr : ¬ definition_6_7_1 Y 0) :
    ∃ (L : (Space n × ℂ) ≃L[ℂ] Space (n+1)) (s r : ℝ) (Δ : Space n → ℂ),
      let U := ball (0:Space n) s
      let D := ball (0:ℂ) r
      let W := tube U D
      let Z := W ∩ (fun z => L (AdaptedCylinder.split z)) ⁻¹' Y
      let B := regularSet U Δ
      let H := Z ∩ tube B D
      0 < s ∧ 0 < r ∧ Hypervariety W Z ∧
      (∀ z ∈ closure Z, base z ∈ U → z 0 ∉ frontier D) ∧
      DifferentiableOn ℂ Δ U ∧ ¬ EqOn Δ 0 U ∧ Subvariety U (U ∩ Δ ⁻¹' {0}) ∧
      IsConnected H ∧ H ⊆ {z | GraphAt H z n} ∧ Z ⊆ closure H ∧
      (∃ l : ℕ, 0 < l ∧ ∀ x ∈ B, (values H x).ncard = l ∧
        ∃ T, Chapter00.Domain T ∧ x ∈ T ∧ T ⊆ B ∧ ordered H T l) ∧
      IsCoveringMapOn (fun z : H => base z.val) B ∧ properOn Z U base := by
  obtain ⟨V,X,hv,analytic,same,pure⟩ := h
  obtain ⟨N,agree,op,hn⟩ := _root_.mem_nhds_iff.mp same
  let J := V ∩ N
  let R := J ∩ X
  have hj : 0 ∈ J := ⟨hv,hn⟩
  have oj := analytic.1.inter op
  have rep : Hypervariety J R :=
    SmallRepresentatives.restrict ⟨analytic,pure⟩ oj inter_subset_left
  have eq : R =ᶠ[𝓝 0] Y := by
    filter_upwards [oj.mem_nhds hj] with z hz
    exact (propext (and_iff_right hz)).trans (agree hz.2)
  have mem : 0 ∈ R := Eq.mpr eq.self_of_nhds member
  have irreducible : ¬ definition_6_7_1 R 0 := by
    rintro ⟨⟨O,F,o,m,d,e⟩,S,T,a,b,union,ne⟩
    apply irr
    refine ⟨⟨O ∩ J,F,o.inter oj,⟨m,hj⟩,fun _ hf => (d _ hf).mono inter_subset_left,?_⟩,
      S,T,a,b,eq.symm.trans union,ne⟩
    intro z hz
    rw [← e z hz.1]
    exact (iff_of_eq (agree hz.2.2)).symm.trans (and_iff_right hz.2).symm
  obtain ⟨A,s,r,m,P,k,Δ,center,da,db,sp,rp,poly,discr,⟨L,affine⟩,face,into,hyper,cut⟩ :=
    AdaptedCylinder.prepareWithBoundary rep.1 rep.2 mem
  let U := ball (0 : Space n) s
  let D := ball (0 : ℂ) r
  let W := tube U D
  let M := (@AdaptedCylinder.split n).trans A
  let Z := W ∩ M ⁻¹' R
  let B := regularSet U Δ
  let H := Z ∩ tube B D
  have equal : W ∩ (fun z => L (AdaptedCylinder.split z)) ⁻¹' Y = Z := by
    ext z
    refine and_congr_right fun hz => ?_
    have j : M z ∈ J := into hz
    have e : M z = L (AdaptedCylinder.split z) := (affine _).trans (zero_add _)
    change L _ ∈ Y ↔ M z ∈ J ∧ M z ∈ X
    rw [← e,and_iff_right j]
    exact (iff_of_eq (agree j.2)).symm
  have avoidance : ∀ z ∈ closure Z, base z ∈ U → z 0 ∉ frontier D := by
    intro z hz hx t
    apply face _ hx _ t
    exact (AdaptedCylinder.split_diff.continuous.closure_preimage_subset _)
      (closure_mono (show Z ⊆ AdaptedCylinder.split ⁻¹'
        fiberZeros U D (fun z => (P z.1).eval z.2) from fun y hy => ⟨hy.1,cut y hy⟩) hz)
  have origin : M 0 = 0 := by
    change A (base 0,0) = 0
    rw [map_zero]
    exact center
  have inW : 0 ∈ W := ⟨by rw [map_zero]; exact mem_ball_self sp,mem_ball_self rp⟩
  have u : Chapter00.Domain U := ⟨isOpen_ball,isConnected_ball sp⟩
  obtain ⟨dense,conn,Q,diff,roots⟩ := LocalProjection.connected rep.1 mem irreducible M origin
    (da.comp AdaptedCylinder.split_diff) (AdaptedCylinder.join_diff.comp db) u
    ⟨isOpen_ball,isConnected_ball rp⟩ inW isBounded_ball poly hyper rfl cut discr
  obtain ⟨p,hp⟩ := conn.nonempty
  obtain ⟨charts,⟨l,⟨positive,counts⟩,_⟩⟩ := p188_l23 hyper.1 hyper.2 u isOpen_ball Subset.rfl
    (weier_diff poly D) (fun z _ hz => cut z hz) discr hp
  have whole : selected (tube (ball 0 s) (ball 0 r) ∩ (fun z => A (AdaptedCylinder.split z)) ⁻¹' R)
      (regularSet U Δ) (ball 0 r) p = H := conn.isPreconnected.connectedComponentIn hp
  rw [whole] at charts counts
  have opened := (p041_l37 u (of_joint u.1 discr.1) discr.2.1).1
  refine ⟨L,s,r,Δ,?_⟩
  dsimp only
  erw [equal]
  refine ⟨sp,rp,hyper,avoidance,discr.1,discr.2.1,
    single_eqn u.1 inter_subset_left Δ discr.1 (fun _ hx => and_iff_right hx),
    conn,?_,dense,⟨l,positive,counts⟩,
    LocalProjection.covering opened isOpen_ball inter_subset_right diff roots counts,
    LocalProjection.proper hyper.1 isBounded_ball avoidance⟩
  intro z hz
  apply graph_germ (X := Z) _ (charts hz)
  filter_upwards [(openTube opened isOpen_ball).mem_nhds hz.2] with y hy
  exact propext (and_iff_left hy).symm
abbrev HypersurfaceLocalParametrization := @exercise_6_7_4


end Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
