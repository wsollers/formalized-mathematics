import Lebl.TastyBitsOfSeveralComplexVariables.Chapter06.AdaptedCylinder

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
open Set Filter Chapter01 SheetSelection ComponentRecovery Polynomial Metric
open scoped Topology
variable {n k m : ℕ} {U : Set (Space n)} {D : Set ℂ} {Y : Set (Space (n+1))}
    {P : Space n → ℂ[X]} {Δ : Space n → ℂ}

namespace ConnectedSheets

lemma localComponent {E : Set (Space n)} {p q : Space n} {Z S : Set (Space n)}
    (op : IsOpen E) (selected : q ∈ connectedComponentIn (S ∩ E) p)
    (chart : GraphAt S q k) (sub : connectedComponentIn (S ∩ E) p ⊆ Z) (inside : Z ⊆ S) :
    GraphAt Z q k := by
  apply graph_germ _ chart
  obtain ⟨mq,i,g,d,left⟩ := chart
  have atCenter := left.self_of_nhds mq
  have inE := (connectedComponentIn_subset _ _ selected).2
  have near := d.self_of_nhds.1.continuousAt.eventually
    (op.eventually_mem (show g (axes i q) ∈ E from atCenter.symm ▸ inE))
  obtain ⟨r,pos,ballSub⟩ := Metric.mem_nhds_iff.mp (d.and near)
  have conn := isPreconnected_ball (x := axes i q) (r := r)
  have cont : ContinuousOn g (ball (axes i q) r) :=
    fun _ h => (ballSub h).1.1.continuousAt.continuousWithinAt
  have part : g '' ball (axes i q) r ⊆ S ∩ E := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨(ballSub hx).1.2.1,(ballSub hx).2⟩
  have piece := (conn.image _ cont).subset_connectedComponentIn
    (show q ∈ g '' ball (axes i q) r from ⟨_,mem_ball_self pos,atCenter⟩) part
  rw [← connectedComponentIn_eq selected] at piece
  filter_upwards [left,(axes i).continuous.continuousAt.preimage_mem_nhds
    (ball_mem_nhds (axes i q) pos)] with z hz small
  exact propext ⟨fun h => sub (piece ⟨_,small,hz h⟩),fun h => inside h⟩

lemma connectedClosure {S Z : Set (Space n)} (conn : IsConnected S)
    (charts : ∀ q ∈ S, GraphAt Z q k) (dense : Z ⊆ closure S) :
    p186_l44 Z k ∧ IsConnected (Reg Z) := by
  constructor
  · rintro p ⟨l,chart⟩
    obtain ⟨q,near,mem⟩ := mem_closure_iff_nhds.mp (dense chart.1) _ (p185_l17 chart)
    have h := charts q mem
    exact (exercise_6_5_6 (near h.1) h) ▸ chart
  · apply conn.subset_closure (t := Reg Z) (fun q h => ⟨k,charts q h⟩)
    rintro q ⟨_,h⟩
    exact dense h.1


lemma adapted (u : Chapter00.Domain U) (d : Chapter00.Domain D)
    (bounded : Bornology.IsBounded D) (poly : WeierstrassPolynomial U m P)
    (variety : Subvariety (tube U D) Y) (pure : p186_l44 Y n)
    (cut : ∀ z ∈ Y, (P (base z)).eval (z 0) = 0)
    (discr : p178_l09 U D (fun z => (P z.1).eval z.2) k Δ) :
    ∃ r : ℕ, ∃ Z : Fin r → Set (Space (n+1)), Y = ⋃ i, Z i ∧
      ∀ i, Hypervariety (tube U D) (Z i) ∧ IsConnected (Reg (Z i)) := by
  obtain ⟨_,r,_,S,Q,degree,_,all,factors,_,zero⟩ := p188_l54 u d bounded poly variety pure cut discr
  let W := tube U D
  let E := tube (regularSet U Δ) D
  have op := openTube (p041_l37 u (of_joint u.1 discr.1) discr.2.1).1 d.1
  let f := fun i (z : Space (n+1)) => (Q i (base z)).eval (z 0)
  let Z i := {z ∈ W | f i z = 0}
  have union : Y = ⋃ i, Z i := by
    ext z
    rw [mem_iUnion]
    constructor
    · intro mem
      have hz := variety.2.1 mem
      obtain ⟨i,_,root⟩ := Finset.prod_eq_zero_iff.mp ((zero z hz).mpr mem)
      exact ⟨i,hz,root⟩
    · rintro ⟨i,hz,root⟩
      exact (zero z hz).mp (Finset.prod_eq_zero_iff.mpr ⟨i,Finset.mem_univ i,root⟩)
  refine ⟨r,Z,union,?_⟩
  intro i
  have dist := (factors i).2.1
  have diff : DifferentiableOn ℂ (f i) W :=
    (weier_diff dist D).comp
      (base.differentiable.prodMk (differentiable_apply 0)).differentiableOn fun _ h => h
  have analytic : Subvariety W (Z i) :=
    single_eqn variety.1 (fun _ h => h.1) (f i) diff (fun _ hz => and_iff_right hz)
  obtain ⟨p,hp,eq⟩ := all.subset (mem_range_self i)
  have connected : IsConnected (S i) := eq ▸ isConnected_connectedComponentIn_iff.mpr hp
  have dense : Z i ⊆ closure (S i) :=
    fun z h => ((factors i).2.2.2 z h.1).mp h.2
  have sub : S i ⊆ Z i := by
    intro z hz
    have hy := (connectedComponentIn_subset _ _ (eq.symm.subset hz)).1
    have hw := variety.2.1 hy
    exact ⟨hw,((factors i).2.2.2 z hw).mpr (subset_closure hz)⟩
  have contained : Z i ⊆ Y := (subset_iUnion Z i).trans union.symm.subset
  have regular := (p188_l23 variety pure u d.1 Subset.rfl (weier_diff poly D)
    (fun z _ hz => cut z hz) discr hp).1
  have charts (q) (hq : q ∈ S i) : GraphAt (Z i) q n := by
    have mem : q ∈ connectedComponentIn (Y ∩ E) p := eq.symm.subset hq
    exact localComponent op mem (regular mem) (eq.subset.trans sub) contained
  obtain ⟨dim,reg⟩ := connectedClosure connected charts dense
  exact ⟨⟨analytic,dim⟩,reg⟩


lemma pullback {V Z : Set (Space (n+1))}
    (L : Space (n+1) ≃ Space (n+1)) (dl : Differentiable ℂ L) (db : Differentiable ℂ L.symm)
    (v : Hypervariety V Z) : Hypervariety (L ⁻¹' V) (L ⁻¹' Z) := by
  refine ⟨⟨v.1.1.preimage dl.continuous,preimage_mono v.1.2.1,?_⟩,?_⟩
  · intro z hz
    obtain ⟨B,F,b,m,diff,e⟩ := v.1.2.2 _ hz
    refine ⟨L ⁻¹' B,(fun f => f ∘ L) '' F,b.preimage dl.continuous,m,?_,?_⟩
    · rintro _ ⟨f,hf,rfl⟩
      exact (diff _ hf).comp dl.differentiableOn (fun _ h => h)
    · intro y hy
      rw [mem_preimage,e _ hy]
      simp
  · rintro z ⟨l,chart⟩
    have pulled := AdaptedCylinder.transport L.symm db dl chart
    have reg : GraphAt Z (L z) l := by simpa using pulled
    simpa using AdaptedCylinder.transport L dl db (v.2 _ ⟨l,reg⟩)

lemma pullConnected {Z : Set (Space (n+1))}
    (L : Space (n+1) ≃ Space (n+1)) (dl : Differentiable ℂ L) (db : Differentiable ℂ L.symm)
    (conn : IsConnected (Reg Z)) : IsConnected (Reg (L ⁻¹' Z)) := by
  have eq : Reg (L ⁻¹' Z) = L.symm '' Reg Z := by
    ext z
    constructor
    · rintro ⟨l,chart⟩
      exact ⟨L z,⟨l,by simpa using AdaptedCylinder.transport L.symm db dl chart⟩,
        L.symm_apply_apply z⟩
    · rintro ⟨y,⟨l,chart⟩,rfl⟩
      exact ⟨l,AdaptedCylinder.transport L dl db chart⟩
  rw [eq]
  exact conn.image _ db.continuous.continuousOn

end ConnectedSheets

/-- Corollary 6.6.3. Each regular locus is connected because it
contains the connected component off the discriminant densely. -/
theorem corollary_6_6_3 {p : Space (n+1)} (h : PureGerm p Y n) :
    ∃ V Z, p ∈ V ∧ Hypervariety V Z ∧ Z =ᶠ[𝓝 p] Y ∧
      ∃ k : ℕ, ∃ pieces : Fin k → Set (Space (n+1)), Z = ⋃ i, pieces i ∧
        ∀ i, Hypervariety V (pieces i) ∧ IsConnected (Reg (pieces i)) := by
  obtain ⟨V,Z,hp,analytic,same,pure⟩ := h
  by_cases member : p ∈ Z
  case neg =>
    have outside : p ∉ closure Z := fun a => member (p183_l15 analytic ⟨hp,a⟩)
    refine ⟨univ,∅,trivial,⟨(example_6_5_2 _).2.2,?_⟩,?_,0,fun _ => ∅,by simp,
      fun i => Fin.elim0 i⟩
    · rintro z ⟨_,chart⟩
      exact chart.1.elim
    · refine EventuallyEq.trans ?_ same
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds outside] with z hz
      exact propext ⟨False.elim,fun h => (hz (subset_closure h)).elim⟩
  obtain ⟨A,s,r,m,P,k,Δ,center,da,db,sp,rp,poly,discr,hyper,cut⟩ :=
    AdaptedCylinder.prepare analytic pure member
  let L := (@AdaptedCylinder.split n).trans A
  have dl : Differentiable ℂ L := da.comp AdaptedCylinder.split_diff
  have dinv : Differentiable ℂ L.symm := AdaptedCylinder.join_diff.comp db
  let W := tube (ball (0:Space n) s) (ball (0:ℂ) r)
  have atZero : L 0 = p := by
    change A (base 0,0) = p
    rw [map_zero]
    exact center
  have inside : p ∈ L.symm ⁻¹' W := by
    rw [mem_preimage,← atZero,L.symm_apply_apply]
    exact ⟨by simpa using (mem_ball_self (x := (0:Space n)) sp),mem_ball_self rp⟩
  obtain ⟨l,S,union,data⟩ := ConnectedSheets.adapted ⟨isOpen_ball,isConnected_ball sp⟩
    ⟨isOpen_ball,isConnected_ball rp⟩ isBounded_ball poly hyper.1 hyper.2 cut discr
  have rep := ConnectedSheets.pullback L.symm dinv dl hyper
  refine ⟨_,_,inside,rep,?_,l,fun i => L.symm ⁻¹' S i,?_,fun i =>
    ⟨ConnectedSheets.pullback L.symm dinv dl (data i).1,
      ConnectedSheets.pullConnected L.symm dinv dl (data i).2⟩⟩
  · refine EventuallyEq.trans ?_ same
    filter_upwards [rep.1.1.mem_nhds inside] with z hz
    change (L.symm z ∈ W ∧ L (L.symm z) ∈ Z) = (z ∈ Z)
    rw [L.apply_symm_apply,and_iff_right (show L.symm z ∈ W from hz)]
  · rw [union,preimage_iUnion]
abbrev ConnectedRegularHypersurfacePieces := @corollary_6_6_3


end Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
