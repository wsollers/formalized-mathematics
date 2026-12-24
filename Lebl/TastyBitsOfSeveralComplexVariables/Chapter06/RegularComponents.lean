import Lebl.TastyBitsOfSeveralComplexVariables.Chapter06.ConnectedSheets
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter06.Components

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
open Set Filter Chapter01 SheetSelection ComponentRecovery Polynomial Metric
open scoped Topology
variable {n k m : ℕ} {X H V : Set (Space (n+1))} {p : Space (n+1)}

namespace RegularComponents

def Saturated (X H : Set (Space (n+1))) :=
  H ⊆ Reg X ∧ ∀ p ∈ H, connectedComponentIn (Reg X) p ⊆ H

lemma nearComponent {X : Set (Space n)} {q} (reg : q ∈ Reg X) :
    ∀ᶠ z in 𝓝 q, z ∈ X → z ∈ connectedComponentIn (Reg X) q := by
  obtain ⟨k,chart⟩ := reg
  have near := p185_l17 chart
  obtain ⟨mq,i,g,d,left⟩ := chart
  have center := left.self_of_nhds mq
  have lim : Tendsto g (𝓝 (axes i q)) (𝓝 q) := by
    simpa only [center] using d.self_of_nhds.1.continuousAt.tendsto
  obtain ⟨r,pos,sub⟩ := Metric.mem_nhds_iff.mp (d.and (lim.eventually near))
  have cont : ContinuousOn g (ball (axes i q) r) :=
    fun _ h => (sub h).1.1.continuousAt.continuousWithinAt
  have regular : g '' ball (axes i q) r ⊆ Reg X := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨k,(sub hx).2 (sub hx).1.2.1⟩
  have piece := (isPreconnected_ball.image _ cont).subset_connectedComponentIn
    (show q ∈ g '' ball (axes i q) r from ⟨_,mem_ball_self pos,center⟩) regular
  filter_upwards [left,(axes i).continuous.continuousAt.preimage_mem_nhds
    (ball_mem_nhds (axes i q) pos)] with z hz small
  exact fun h => piece ⟨_,small,hz h⟩

lemma nearMember (sat : Saturated X H) (hp : p ∈ H) :
    ∀ᶠ z in 𝓝 p, z ∈ X → z ∈ H :=
  (nearComponent (sat.1 hp)).mono fun _ h m => sat.2 p hp (h m)

lemma underlying {z : Space (n+1)} (sat : Saturated X H) (h : z ∈ H) : z ∈ X := by
  obtain ⟨_,chart⟩ := sat.1 h
  exact chart.1

lemma locallyPure (sat : Saturated X H) (a : Hypervariety V X) :
    p186_l44 (V ∩ closure H) n := by
  have sub : V ∩ closure H ⊆ X :=
    fun _ h => p183_l15 a.1 ⟨h.1,closure_mono (fun _ m => underlying sat m) h.2⟩
  have onH (q) (h : q ∈ H) : GraphAt (V ∩ closure H) q n := by
    refine graph_germ ?_ (a.2 q (sat.1 h))
    filter_upwards [nearMember sat h] with z e
    exact propext ⟨fun m => ⟨a.1.2.1 m,subset_closure (e m)⟩,fun m => sub m⟩
  rintro z ⟨j,chart⟩
  obtain ⟨q,near,m⟩ := mem_closure_iff_nhds.mp chart.1.2 _ (p185_l17 chart)
  exact (exercise_6_5_6 (near (onH q m).1) (onH q m)) ▸ chart


lemma selection {r : ℕ} {W : Set (Space (n+1))}
    (L : Space (n+1) ≃ Space (n+1)) (dl : Differentiable ℂ L) (db : Differentiable ℂ L.symm)
    (o : IsOpen W) (sat : Saturated X H)
    (S : Fin r → Set (Space (n+1))) (conn : ∀ i, IsConnected (S i))
    (regular : ∀ i, MapsTo L (S i) (Reg X))
    (dense : W ∩ L ⁻¹' X ⊆ closure (⋃ i, S i))
    (f : Fin r → Space (n+1) → ℂ)
    (diff : ∀ i, DifferentiableOn ℂ (f i) W)
    (zero : ∀ i z, z ∈ W → (f i z = 0 ↔ z ∈ closure (S i))) :
    ∃ F : Space (n+1) → ℂ, DifferentiableOn ℂ F W ∧
      ∀ z ∈ W, F z = 0 ↔ L z ∈ closure H := by
  classical
  let I := Finset.univ.filter (fun i => MapsTo L (S i) H)
  let F := fun z => ∏ i ∈ I, f i z
  have hol : DifferentiableOn ℂ F W := by
    suffices h : ∀ s : Finset (Fin r), DifferentiableOn ℂ (fun z => ∏ i ∈ s, f i z) W from h I
    intro s
    induction s using Finset.induction_on with
    | empty => simp only [Finset.prod_empty]; exact differentiableOn_const _
    | @insert i s hi ih =>
      simp only [Finset.prod_insert hi]
      exact (diff i).mul ih
  have vanishes {z} (hz : z ∈ W) (inH : L z ∈ H) : F z = 0 := by
    have mem := dense (show z ∈ W ∩ L ⁻¹' X from ⟨hz,underlying (z := L z) sat inH⟩)
    rw [closure_iUnion_of_finite] at mem
    obtain ⟨i,limit⟩ := mem_iUnion.mp mem
    obtain ⟨q,near,member⟩ := mem_closure_iff_nhds.mp limit _
      (dl.continuous.continuousAt.eventually (nearMember sat inH))
    obtain ⟨_,chart⟩ := regular i member
    have hq : L q ∈ H := near chart.1
    have sub := (conn i).isPreconnected.image L dl.continuous.continuousOn
    have whole : MapsTo L (S i) H := mapsTo_iff_image_subset.mpr
      ((sub.subset_connectedComponentIn (mem_image_of_mem L member)
        (regular i).image_subset).trans (sat.2 _ hq))
    exact Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ i,whole⟩)
      ((zero i z hz).mpr limit)
  refine ⟨F,hol,?_⟩
  intro z hz
  constructor
  · intro h
    obtain ⟨i,hi,root⟩ := Finset.prod_eq_zero_iff.mp h
    have maps : MapsTo L (S i) H := (Finset.mem_filter.mp hi).2
    exact maps.closure dl.continuous ((zero i z hz).mp root)
  · intro limit
    by_contra nz
    have avoids := (hol.continuousOn.continuousAt (o.mem_nhds hz)).eventually_ne nz
    have lim : Tendsto L.symm (𝓝 (L z)) (𝓝 z) := by
      simpa using db.continuous.tendsto (L z)
    obtain ⟨w,⟨hw,ne⟩,m⟩ := mem_closure_iff_nhds.mp limit _
      (lim.eventually ((o.eventually_mem hz).and avoids))
    exact ne (vanishes hw (by simpa using m))


lemma localEquation (a : Hypervariety V X) (sat : Saturated X H)
    (member : p ∈ X) :
    ∃ F : Space (n+1) → ℂ, ∀ᶠ z in 𝓝 p, DifferentiableAt ℂ F z ∧
      (z ∈ closure H ↔ F z = 0) := by
  obtain ⟨A,s,r,m,P,k,Δ,center,da,db,sp,rp,poly,discr,⟨analytic,dim⟩,cut⟩ :=
    AdaptedCylinder.prepare a.1 a.2 member
  let L := (@AdaptedCylinder.split n).trans A
  have dl : Differentiable ℂ L := da.comp AdaptedCylinder.split_diff
  have dinv : Differentiable ℂ L.symm := AdaptedCylinder.join_diff.comp db
  let U := ball (0:Space n) s
  let D := ball (0:ℂ) r
  let W := tube U D
  have op : IsOpen W := openTube isOpen_ball isOpen_ball
  let Y := W ∩ L ⁻¹' X
  let J := Y ∩ tube (regularSet U Δ) D
  have u : Chapter00.Domain U := ⟨isOpen_ball,isConnected_ball sp⟩
  obtain ⟨dense,l,_,S,Q,_,_,cover,factors,_,_⟩ :=
    p188_l54 u ⟨isOpen_ball,isConnected_ball rp⟩ isBounded_ball poly analytic dim cut discr
  have piece (i) : S i ∈ pieces J := cover.subset (mem_range_self i)
  have conn (i) : IsConnected (S i) := by
    obtain ⟨q,hq,e⟩ := piece i
    exact e ▸ isConnected_connectedComponentIn_iff.mpr hq
  have reg (i) : MapsTo L (S i) (Reg X) := by
    intro z hz
    obtain ⟨q,hq,e⟩ := piece i
    have chart : GraphAt Y z n := (p188_l23 analytic dim u isOpen_ball Subset.rfl
      (weier_diff poly D) (fun z _ h => cut z h) discr hq).1 (e.symm.subset hz)
    have eq : Y =ᶠ[𝓝 z] L ⁻¹' X :=
      (op.eventually_mem chart.1.1).mono fun _ h => propext (and_iff_right h)
    exact ⟨n,by simpa using AdaptedCylinder.transport L.symm dinv dl (graph_germ eq chart)⟩
  have denseS : Y ⊆ closure (⋃ i, S i) := by
    apply Subset.trans (show Y ⊆ closure J from dense)
    apply closure_mono
    intro z hz
    obtain ⟨i,e⟩ := cover.symm.subset (show connectedComponentIn J z ∈ pieces J from
      mem_image_of_mem _ hz)
    exact mem_iUnion.mpr ⟨i,e.symm.subset (mem_connectedComponentIn hz)⟩
  let f := fun i (z : Space (n+1)) => (Q i (base z)).eval (z 0)
  have diff (i) : DifferentiableOn ℂ (f i) W :=
    (weier_diff (factors i).2.1 D).comp
      (base.differentiable.prodMk (differentiable_apply 0)).differentiableOn fun _ h => h
  obtain ⟨F,hol,zeros⟩ := selection L dl dinv op sat S conn reg denseS f diff
    (fun i => (factors i).2.2.2)
  have atZero : L 0 = p := by
    change A (base 0,0) = p
    rw [map_zero]
    exact center
  have inside : L.symm p ∈ W := by
    rw [← atZero,L.symm_apply_apply]
    exact ⟨by simpa [U] using (mem_ball_self (x := (0:Space n)) sp),mem_ball_self rp⟩
  refine ⟨F ∘ L.symm,?_⟩
  filter_upwards [dinv.continuous.continuousAt.preimage_mem_nhds (op.mem_nhds inside)] with z hz
  exact ⟨(hol.differentiableAt (op.mem_nhds hz)).comp _ (dinv _),
    by simpa using (zeros _ hz).symm⟩


lemma analyticClosure (a : Hypervariety V X) (sat : Saturated X H) :
    Hypervariety V (V ∩ closure H) := by
  refine ⟨⟨a.1.1,inter_subset_left,?_⟩,locallyPure sat a⟩
  intro z hz
  obtain ⟨F,h⟩ : ∃ F : Space (n+1) → ℂ, ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ F w ∧
      (w ∈ closure H ↔ F w = 0) := by
    by_cases limit : z ∈ closure H
    · exact localEquation a sat (p183_l15 a.1
        ⟨hz,closure_mono (fun _ m => underlying sat m) limit⟩)
    · refine ⟨fun _ => 1,?_⟩
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds limit] with w hw
      exact ⟨differentiableAt_const _,iff_of_false hw one_ne_zero⟩
  obtain ⟨W,sub,op,mem⟩ := _root_.mem_nhds_iff.mp ((a.1.1.eventually_mem hz).and h)
  refine ⟨W,{F},op,mem,?_,?_⟩
  · rintro _ rfl
    exact fun _ hx => (sub hx).2.1.differentiableWithinAt
  · intro w hw
    simp only [mem_inter_iff,and_iff_right (sub hw).1,mem_singleton_iff,forall_eq]
    exact (sub hw).2.2

end RegularComponents

/-- Exercise 6.6.6. Take closure relative to the ambient open set. -/
theorem exercise_6_6_6 (a : Hypervariety V X) (_hp : p ∈ Reg X) :
    Hypervariety V (V ∩ closure (connectedComponentIn (Reg X) p)) := by
  apply RegularComponents.analyticClosure a
  refine ⟨connectedComponentIn_subset _ _,fun q hq => ?_⟩
  exact (connectedComponentIn_eq hq).symm.subset
abbrev RegularComponentClosure := @exercise_6_6_6


namespace RegularComponents

lemma complement (sat : Saturated X H) : Saturated X (Reg X \ H) := by
  refine ⟨sdiff_subset,?_⟩
  rintro q ⟨_,outside⟩ z hz
  exact ⟨connectedComponentIn_subset _ _ hz,fun mem => outside (sat.2 _ mem
    ((connectedComponentIn_eq hz).subset (mem_connectedComponentIn
      (connectedComponentIn_nonempty_iff.mp ⟨z,hz⟩))))⟩

lemma misses (sat : Saturated X H) (reg : p ∈ Reg X) (outside : p ∉ H) :
    p ∉ closure H := by
  intro limit
  obtain ⟨z,near,mem⟩ := mem_closure_iff_nhds.mp limit _
    (nearMember (complement sat) (show p ∈ Reg X \ H from ⟨reg,outside⟩))
  exact (near (underlying sat mem)).2 mem

lemma irreducible (a : Hypervariety V X) (irr : ¬ p193_l15 V X) (reg : p ∈ Reg X) :
    Reg X = connectedComponentIn (Reg X) p := by
  let C := connectedComponentIn (Reg X) p
  let D := Reg X \ C
  have sat : Saturated X C :=
    ⟨connectedComponentIn_subset _ _,fun _ h => (connectedComponentIn_eq h).symm.subset⟩
  have rest : Saturated X D := complement sat
  refine Subset.antisymm ?_ sat.1
  intro q hq
  by_contra out
  have mem : p ∈ C := mem_connectedComponentIn reg
  apply irr
  refine ⟨a.1,V ∩ closure C,V ∩ closure D,(exercise_6_6_6 a reg).1,
    (analyticClosure a rest).1,?_,?_,?_⟩
  · have dense := (lemma_6_5_10_nonempty a.1 ⟨p,underlying sat mem⟩).2.2
    have union : C ∪ D = Reg X := union_sdiff_cancel sat.1
    rw [← inter_union_distrib_left,← closure_union,union]
    exact Subset.antisymm (fun z hz => ⟨a.1.2.1 hz,dense hz⟩)
      (fun _ hz => p183_l15 a.1 ⟨hz.1,closure_mono (by
        rintro w ⟨_,h⟩
        exact h.1) hz.2⟩)
  · intro sub
    exact misses rest reg (fun h => h.2 mem)
      (sub ⟨a.1.2.1 (underlying sat mem),subset_closure mem⟩).2
  · intro sub
    have other : q ∈ D := ⟨hq,out⟩
    exact misses sat hq out (sub ⟨a.1.2.1 (underlying rest other),subset_closure other⟩).2

end RegularComponents

/-- Exercise 6.7.3. Express connectedness as absence of a separation,
and give the nonempty version with `IsConnected` explicitly. -/
theorem exercise_6_7_3 (a : Hypervariety V X) :
    (¬ p193_l15 V X ↔ IsPreconnected (Reg X)) ∧
    (X.Nonempty → (¬ p193_l15 V X ↔ IsConnected (Reg X))) := by
  have equiv : ¬ p193_l15 V X ↔ IsPreconnected (Reg X) := by
    constructor
    · intro irr
      rcases (Reg X).eq_empty_or_nonempty with e | ⟨q,reg⟩
      · rw [e]; exact isPreconnected_empty
      exact (RegularComponents.irreducible a irr reg).symm ▸ isPreconnected_connectedComponentIn
    · intro conn
      rcases X.eq_empty_or_nonempty with empty | mem
      · rintro ⟨_,Y,Z,_,_,eq,proper,_⟩
        exact proper fun y hy => (Set.notMem_empty y
          (empty.subset (eq.symm.subset (Or.inl hy)))).elim
      exact exercise_6_7_3_connected ⟨(lemma_6_5_10_nonempty a.1 mem).1,conn⟩
  exact ⟨equiv,fun mem => equiv.trans ⟨fun h => ⟨(lemma_6_5_10_nonempty a.1 mem).1,h⟩,
    IsConnected.isPreconnected⟩⟩
abbrev IrreducibleIffRegularConnected := @exercise_6_7_3


end Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
