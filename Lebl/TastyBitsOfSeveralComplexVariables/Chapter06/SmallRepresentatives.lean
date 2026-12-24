import Lebl.TastyBitsOfSeveralComplexVariables.Chapter06.ConnectedSheets
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter06.Decomposition

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
open Set Filter Chapter01 SheetSelection Metric
open scoped Topology
variable {n : ℕ} {X V Z : Set (Space (n+1))} {p : Space (n+1)}

namespace SmallRepresentatives

lemma restrict {W : Set (Space (n+1))} (h : Hypervariety V X)
    (o : IsOpen W) (sub : W ⊆ V) : Hypervariety W (W ∩ X) := by
  have same {z} (hz : z ∈ W) : (W ∩ X : Set (Space (n+1))) =ᶠ[𝓝 z] X :=
    (o.eventually_mem hz).mono fun _ hw => propext (and_iff_right hw)
  refine ⟨⟨o,inter_subset_left,?_⟩,?_⟩
  · intro z hz
    obtain ⟨U,F,u,m,d,e⟩ := h.1.2.2 z (sub hz)
    exact ⟨W ∩ U,F,o.inter u,⟨hz,m⟩,fun _ a => (d _ a).mono inter_subset_right,
      fun y hy => (and_iff_right hy.1).trans (e y hy.2)⟩
  · rintro z ⟨k,c⟩
    have eq := same c.1.1
    exact graph_germ eq.symm (h.2 _ ⟨k,graph_germ eq c⟩)

lemma capture {r : ℕ} {S : Fin r → Set (Space (n+1))} (a : EquationsAt p X)
    (member : p ∈ X) (irr : ¬ definition_6_7_1 X p)
    (localData : ∀ i, EquationsAt p (S i)) (cover : X =ᶠ[𝓝 p] (⋃ i, S i : Set (Space (n+1)))) :
    ∃ i, S i =ᶠ[𝓝 p] X := by
  have bound : Finset.univ.inf (fun i => VanishingIdeal p (S i)) ≤ VanishingIdeal p X := by
    intro g hg
    obtain ⟨f,d,rfl⟩ := represent g
    have vanishes (i) : ∀ᶠ z in 𝓝 p, z ∈ S i → f z = 0 := mem_van.mp
      ((show Finset.univ.inf (fun i => VanishingIdeal p (S i)) ≤ VanishingIdeal p (S i)
        from Finset.inf_le (Finset.mem_univ i)) hg)
    apply mem_van.mpr
    filter_upwards [cover,eventually_all.mpr vanishes] with z eq all
    intro m
    obtain ⟨i,hi⟩ := mem_iUnion.mp (Eq.mp eq m)
    exact all i hi
  obtain ⟨i,_,sub⟩ := (exercise_6_7_1_forward a member irr).inf_le'.mp bound
  refine ⟨i,?_⟩
  filter_upwards [cover,(below_iff (localData i)).mpr sub] with z eq incl
  exact propext ⟨fun h => Eq.mpr eq (mem_iUnion.mpr ⟨i,h⟩),incl⟩


lemma small (analytic : Subvariety V Z) (pure : p186_l44 Z n) (member : p ∈ Z)
    (same : Z =ᶠ[𝓝 p] X) (irr : ¬ definition_6_7_1 X p) :
    ∃ W Y, p ∈ W ∧ W ⊆ V ∧ Y ⊆ Z ∧ Hypervariety W Y ∧
      Y =ᶠ[𝓝 p] X ∧ IsConnected (Reg Y) := by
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
  let B := L.symm ⁻¹' W
  let T := fun i => L.symm ⁻¹' S i
  have included (i) : T i ⊆ Z := by
    intro z hz
    have h := (union.symm.subset (mem_iUnion.mpr ⟨i,show L.symm z ∈ S i from hz⟩)).2
    change L (L.symm z) ∈ Z at h
    simpa using h
  have pieces (i) : Hypervariety B (T i) := ConnectedSheets.pullback L.symm dinv dl (data i).1
  have germCover : X =ᶠ[𝓝 p] (⋃ i, T i : Set (Space (n+1))) := by
    refine same.symm.trans ?_
    change Z =ᶠ[𝓝 p] (⋃ i, L.symm ⁻¹' S i : Set (Space (n+1)))
    rw [← preimage_iUnion,← union]
    filter_upwards [rep.1.1.mem_nhds inside] with z hz
    change (z ∈ Z) = (L.symm z ∈ W ∧ L (L.symm z) ∈ Z)
    rw [L.apply_symm_apply,and_iff_right (show L.symm z ∈ W from hz)]
  have atX : EquationsAt p X := by
    obtain ⟨O,F,o,h,d,e⟩ := analytic.2.2 _ (analytic.2.1 member)
    obtain ⟨N,sub,op,m⟩ := _root_.mem_nhds_iff.mp same
    refine ⟨N ∩ O,F,op.inter o,⟨m,h⟩,fun _ a => (d _ a).mono inter_subset_right,?_⟩
    intro z hz
    exact (iff_of_eq (sub hz.1)).symm.trans (e z hz.2)
  obtain ⟨i,eq⟩ := capture atX (Eq.mp same.self_of_nhds member) irr
    (fun j => (pieces j).1.2.2 p inside) germCover
  refine ⟨B ∩ V,T i,⟨inside,analytic.2.1 member⟩,inter_subset_right,included i,
    ⟨⟨rep.1.1.inter analytic.1,?_,fun _ h => (pieces i).1.2.2 _ h.1⟩,(pieces i).2⟩,eq,
    ConnectedSheets.pullConnected L.symm dinv dl (data i).2⟩
  exact fun _ h => ⟨(pieces i).1.2.1 h,analytic.2.1 (included i h)⟩


end SmallRepresentatives

/-- Exercise 6.7.2. Inside every representative, in every prescribed
neighborhood, one can take a smaller representative with no separation
of its regular locus. For a germ through the point this locus is nonempty. -/
theorem exercise_6_7_2 (h : PureGerm p X n) :
    ¬ definition_6_7_1 X p ↔
      ∀ Y : Set (Space (n+1)), Y =ᶠ[𝓝 p] X → ∀ N ∈ 𝓝 p, ∃ W B,
        p ∈ W ∧ W ⊆ N ∧ B ⊆ Y ∧ Hypervariety W B ∧ B =ᶠ[𝓝 p] X ∧
        IsPreconnected (Reg B) ∧ (p ∈ X → IsConnected (Reg B)) := by
  obtain ⟨V,Z,hp,analytic,same,pure⟩ := h
  by_cases member : p ∈ Z
  case neg =>
    have outside : p ∉ closure Z := fun e => member (p183_l15 analytic ⟨hp,e⟩)
    have empty : (∅ : Set (Space (n+1))) =ᶠ[𝓝 p] X := by
      refine EventuallyEq.trans ?_ same
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds outside] with z hz
      exact propext ⟨False.elim,fun h => (hz (subset_closure h)).elim⟩
    have noReg : Reg (∅ : Set (Space (n+1))) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro z ⟨_,chart⟩
      exact chart.1
    constructor
    · intro _ Y _ N hN
      obtain ⟨W,sub,o,m⟩ := _root_.mem_nhds_iff.mp hN
      have a : Hypervariety univ (∅ : Set (Space (n+1))) :=
        ⟨(example_6_5_2 _).2.2,by rintro z ⟨_,chart⟩; exact chart.1.elim⟩
      refine ⟨W,∅,m,sub,empty_subset _,?_,empty,by rw [noReg]; exact isPreconnected_empty,?_⟩
      · simpa using SmallRepresentatives.restrict a o (subset_univ W)
      · exact fun mem => (member (Eq.mpr same.self_of_nhds mem)).elim
    · rintro _ ⟨_,A,B,_,_,eq,proper,_⟩
      apply proper
      filter_upwards [empty.trans eq] with z hz
      exact fun ha => (show z ∈ (∅ : Set (Space (n+1))) from Eq.mpr hz (Or.inl ha)).elim
  have atX : p ∈ X := Eq.mp same.self_of_nhds member
  constructor
  · intro irr Y agrees N hN
    obtain ⟨W,sub,op,m⟩ := _root_.mem_nhds_iff.mp
      (((analytic.1.eventually_mem hp).and hN).and (same.trans agrees.symm))
    have into : W ⊆ V := fun _ hz => (sub hz).1.1
    have localData := SmallRepresentatives.restrict ⟨analytic,pure⟩ op into
    have eq : (W ∩ Z : Set (Space (n+1))) =ᶠ[𝓝 p] X := by
      refine EventuallyEq.trans ?_ same
      filter_upwards [op.mem_nhds m] with z hz
      exact propext (and_iff_right hz)
    obtain ⟨A,B,point,inW,inZ,hyper,rep,conn⟩ :=
      SmallRepresentatives.small localData.1 localData.2 ⟨m,member⟩ eq irr
    exact ⟨A,B,point,fun _ hz => (sub (inW hz)).1.2,
      fun _ hz => Eq.mp (sub (inZ hz).1).2 (inZ hz).2,hyper,rep,conn.isPreconnected,fun _ => conn⟩
  · intro cofinal
    apply exercise_6_7_2_connected
    intro N hN
    obtain ⟨W,B,m,sub,inX,hyper,eq,_,conn⟩ := cofinal X EventuallyEq.rfl N hN
    exact ⟨W,B,m,sub,inX,hyper.1,eq,conn atX⟩
abbrev IrreducibleGermConnectedRepresentatives := @exercise_6_7_2


end Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
