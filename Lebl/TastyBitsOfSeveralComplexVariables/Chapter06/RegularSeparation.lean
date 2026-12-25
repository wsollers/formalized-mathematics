import Lebl.TastyBitsOfSeveralComplexVariables.Chapter06.IrreduciblePatches

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
open Set Filter Metric Chapter01
open scoped Topology

namespace RegularSeparation
variable {n k : ℕ} {C H D X Y R U : Set (Space n)} {p : Space n}

/-- On a connected smooth piece, a proper analytic exception cannot
separate the complement. Near any limit of the chosen side, select one
equation of the exception which fails at a nearby point on that side.
Its nonzero locus in a chart is dense and connected. -/
lemma sideDense (conn : IsConnected C) (smooth : ∀ q ∈ C, GraphAt C q k)
    (a : ∀ q ∈ C, EquationsAt q R)
    (o : IsOpen H) (v : IsOpen D) (dis : ∀ x ∈ C \ R, x ∈ H → x ∉ D)
    (cover : C \ R ⊆ H ∪ D) (hit : ((C \ R) ∩ H).Nonempty) :
    C ⊆ closure ((C \ R) ∩ H) := by
  let B := (C \ R) ∩ H
  let W := interior {z | z ∈ C → z ∈ closure B}
  have step : C ∩ closure B ⊆ W := by
    rintro q ⟨j,e⟩
    obtain ⟨V,F,b,m,d,eq⟩ := a q j
    obtain ⟨_,i,g,h,u⟩ := smooth q j
    have center := u.self_of_nhds j
    have lim : Tendsto g (𝓝 (axes i q)) (𝓝 q) := by
      simpa only [center] using h.self_of_nhds.1.continuousAt.tendsto
    obtain ⟨r,rp,t⟩ := Metric.mem_nhds_iff.mp (h.and (lim.eventually (b.eventually_mem m)))
    let A := ball (axes i q) r
    have near : ∀ᶠ z in 𝓝 q, axes i z ∈ A := (axes i).continuous.continuousAt.preimage_mem_nhds
      (ball_mem_nhds _ rp)
    obtain ⟨z,⟨hz,w⟩,⟨⟨c,out⟩,inH⟩⟩ := mem_closure_iff_nhds.mp e _ (near.and u)
    have cz := w c
    have outside : ¬ ∀ f ∈ F, f (g (axes i z)) = 0 := by
      rw [← eq _ (t hz).2,cz]; exact out
    push Not at outside
    obtain ⟨f,ff,nz⟩ := outside
    have gd : DifferentiableOn ℂ g A := fun _ j => (t j).1.1.differentiableWithinAt
    have fd : DifferentiableOn ℂ (f ∘ g) A := (d f ff).comp gd (fun _ j => (t j).2)
    obtain ⟨dom,dense⟩ := p178_l08 ⟨isOpen_ball,isConnected_ball rp⟩ fd (fun same => nz (same hz))
    let S := regularSet A (f ∘ g)
    have maps : MapsTo g S (C \ R) := fun x y => ⟨(t y.1).1.2.1,
      fun l => y.2 ((eq _ (t y.1).2).mp l f ff)⟩
    have con := dom.2.isPreconnected.image g (gd.continuousOn.mono inter_subset_left)
    have all : g '' S ⊆ H :=
      (isPreconnected_iff_subset_of_disjoint.mp con _ _ o v
        (maps.image_subset.trans cover) (eq_empty_iff_forall_notMem.mpr
          fun _ j => dis _ (maps.image_subset j.1) j.2.1 j.2.2)).resolve_right
          (fun r => dis z ⟨c,out⟩ inH (r ⟨_,⟨hz,nz⟩,cz⟩))
    have image : g '' S ⊆ B := subset_inter maps.image_subset all
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [near,u] with y l w
    intro h
    rw [← w h]
    apply mem_closure_iff_nhds.mpr
    intro N nh
    obtain ⟨x,hx,i⟩ := mem_closure_iff_nhds.mp (dense l) _
      ((t l).1.1.continuousAt.preimage_mem_nhds nh)
    exact ⟨g x,hx,image (mem_image_of_mem g i)⟩
  have incl : C ⊆ W ∪ (closure B)ᶜ :=
    fun _ h => or_iff_not_imp_right.mpr fun e => step ⟨h,not_not.mp e⟩
  obtain ⟨q,b⟩ := hit
  intro z j
  by_contra out
  obtain ⟨_,m,t,l⟩ := conn.isPreconnected _ _ isOpen_interior isClosed_closure.isOpen_compl
    incl ⟨q,b.1.1,step ⟨b.1.1,subset_closure b⟩⟩ ⟨z,j,out⟩
  exact l (interior_subset t m)

lemma finiteUnionEquations (s : Finset (Set (Space n))) (a : ∀ Y ∈ s, EquationsAt p Y) :
    EquationsAt p {z | ∃ Y ∈ s, z ∈ Y} := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (LocalElimination.empty (x := p))
  | @insert Y s _ ih =>
    have eq : {z | ∃ T ∈ insert Y s, z ∈ T} = Y ∪ {z | ∃ T ∈ s, z ∈ T} := by
      ext z; simp [or_and_right,exists_or]
    rw [eq]
    exact LocalElimination.union (a _ (Finset.mem_insert_self _ _))
      (ih fun _ i => a _ (Finset.mem_insert_of_mem i))

lemma closedNear (a : EquationsAt p Y) : Below p (closure Y) Y := by
  obtain ⟨V,F,o,m,d,e⟩ := a
  filter_upwards [o.eventually_mem m] with z j
  intro c
  apply (e _ j).mpr
  intro f i
  by_contra ne
  obtain ⟨x,⟨b,n⟩,y⟩ := mem_closure_iff_nhds.mp c _
    ((o.eventually_mem j).and (((d f i).continuousOn.continuousAt (o.mem_nhds j)).eventually_ne ne))
  exact n ((e _ b).mp y f i)

/-- Select one regular point whose side in any separation contains
the given local irreducible component in its closure. Removing the
other germs supplies such a point even at a singular center. -/
def HasRegularWitness (X Y : Set (Space n)) (p : Space n) :=
  ∃ q ∈ Reg X, ∀ H D, IsOpen H → IsOpen D → (∀ x ∈ Reg X, x ∈ H → x ∉ D) →
    Reg X ⊆ H ∪ D → q ∈ H → Below p Y (closure (Reg X ∩ H))

lemma regularWitness (a : EquationsAt p Y) (m : p ∈ Y)
    (irr : ¬ ReducibleGerm Y p) (other : EquationsAt p R)
    (proper : ¬ Below p Y R) (eq : X =ᶠ[𝓝 p] (Y ∪ R : Set (Space n))) :
    HasRegularWitness X Y p := by
  obtain ⟨k,V,Z,_,j,_,b,d,_,same⟩ := irreducibleRepresentative a m irr univ_mem
  have pureY : PureGerm p Y k := ⟨V,Z,j,b,same,d⟩
  have good : ∀ᶠ z in 𝓝 p, EquationsAt z R ∧ X =ᶠ[𝓝 z] (Y ∪ R : Set (Space n)) :=
    (LocalElimination.around other).and eq.eventually_nhds
  obtain ⟨_,_,_,_,_,_,_,_,C,sub,conn,g,below⟩ :=
    PureEnvelope.selectPiece a m irr pureY (.of_forall fun _ h => h) good
  have reg : C \ R ⊆ Reg X := by
    rintro q ⟨t,u⟩
    have off : q ∉ closure R := fun h => u ((closedNear (sub t).1).self_of_nhds h)
    refine ⟨k,graph_germ ?_ (g q t).2⟩
    filter_upwards [(sub t).2,isClosed_closure.isOpen_compl.eventually_mem off] with z e w
    exact Eq.trans (propext ⟨Or.inl,fun h => h.resolve_right (fun h => w (subset_closure h))⟩) e.symm
  have ne : (C \ R).Nonempty := by
    by_contra empty
    have incl : C ⊆ R := fun _ h => by_contra fun e => empty ⟨_,h,e⟩
    exact proper ((below.trans (.of_forall fun _ h => closure_mono incl h)).trans (closedNear other))
  obtain ⟨q,hq⟩ := ne
  have transfer {S : Set (Space n)} (s : C ⊆ closure ((C \ R) ∩ S)) :
      Below p Y (closure (Reg X ∩ S)) := by
    have inc := closure_minimal (s.trans (closure_mono (inter_subset_inter_left S reg))) isClosed_closure
    exact below.trans (.of_forall fun _ h => inc h)
  refine ⟨q,reg hq,?_⟩
  intro H D o v dis cover left
  exact transfer (sideDense conn (fun z h => (g z h).1) (fun _ i => (sub i).1) o v
    (fun _ i => dis _ (reg i)) (reg.trans cover) ⟨q,hq,left⟩)

lemma classify (o : IsOpen H) (v : IsOpen D) (dis : ∀ x ∈ Reg X, x ∈ H → x ∉ D)
    (cover : Reg X ⊆ H ∪ D) (a : EquationsAt p Y) (m : p ∈ Y)
    (irr : ¬ ReducibleGerm Y p) (other : EquationsAt p R)
    (proper : ¬ Below p Y R) (eq : X =ᶠ[𝓝 p] (Y ∪ R : Set (Space n))) :
    Below p Y (closure (Reg X ∩ H)) ∨ Below p Y (closure (Reg X ∩ D)) := by
  obtain ⟨q,j,side⟩ := regularWitness a m irr other proper eq
  rcases cover j with left|right
  · exact Or.inl (side H D o v dis cover left)
  exact Or.inr (side D H v o (fun x i d h => dis x i h d)
    (cover.trans (union_comm _ _).subset) right)

lemma pieceWitness {s : Finset (Set (Space n))} (data : Pieces p X s)
    (ir : Irredundant p s) (i : Y ∈ s) : HasRegularWitness X Y p := by
  classical
  obtain ⟨a,m,r⟩ := data.1 Y i
  let t := s.erase Y
  let R := {z | ∃ T ∈ t, z ∈ T}
  have eq : X =ᶠ[𝓝 p] (Y ∪ R : Set (Space n)) := by
    filter_upwards [data.2] with z e
    apply propext
    refine e.trans ?_
    constructor
    · rintro ⟨T,j,h⟩
      by_cases l : T = Y
      · exact Or.inl (l ▸ h)
      exact Or.inr ⟨T,Finset.mem_erase.mpr ⟨l,j⟩,h⟩
    rintro (h | ⟨T,j,h⟩)
    · exact ⟨Y,i,h⟩
    exact ⟨T,Finset.mem_of_mem_erase j,h⟩
  have ana (T) (j : T ∈ t) := (data.1 T (Finset.mem_of_mem_erase j)).1
  refine regularWitness a m r (finiteUnionEquations t ana) ?_ eq
  intro sub
  obtain ⟨T,j,h⟩ := PureEnvelope.capture a m r t id ana sub
  exact (Finset.mem_erase.mp j).1 (ir Y i T (Finset.mem_of_mem_erase j) h).symm

lemma dichotomy (o : IsOpen H) (v : IsOpen D) (dis : ∀ x ∈ Reg X, x ∈ H → x ∉ D)
    (cover : Reg X ⊆ H ∪ D)
    {s : Finset (Set (Space n))} (data : Pieces p X s) (ir : Irredundant p s)
    (i : Y ∈ s) : Below p Y (closure (Reg X ∩ H)) ∨ Below p Y (closure (Reg X ∩ D)) := by
  obtain ⟨q,j,side⟩ := pieceWitness data ir i
  rcases cover j with left|right
  · exact Or.inl (side H D o v dis cover left)
  exact Or.inr (side D H v o (fun x i d h => dis x i h d)
    (cover.trans (union_comm _ _).subset) right)

lemma avoids (o : IsOpen H) (dis : ∀ x ∈ Reg X, x ∈ H → x ∉ D)
    (m : p ∈ H) : p ∉ closure (Reg X ∩ D) := by
  intro h
  obtain ⟨_,j,t,d⟩ := _root_.mem_closure_iff.mp h _ o m
  exact dis _ t j d

/-- The relative closure of each side is locally the union of the
irreducible germs assigned to that side. -/
lemma analytic (a : Subvariety U X) (o : IsOpen H) (v : IsOpen D)
    (dis : ∀ x ∈ Reg X, x ∈ H → x ∉ D) (cover : Reg X ⊆ H ∪ D) :
    Subvariety U (U ∩ closure (Reg X ∩ H)) := by
  classical
  refine ⟨a.1,inter_subset_left,fun p m => ?_⟩
  obtain ⟨s,data,ir⟩ := proposition_6_7_3 (a.2.2 p m)
  let t := s.filter (fun Y => Below p Y (closure (Reg X ∩ H)))
  let Z := {z | ∃ Y ∈ t, z ∈ Y}
  have eq : EquationsAt p Z := finiteUnionEquations t fun Y i => (data.1 Y (Finset.mem_filter.mp i).1).1
  have forward : Below p Z (closure (Reg X ∩ H)) := by
    have each (Y) (i : Y ∈ t) : ∀ᶠ z in 𝓝 p, z ∈ Y → z ∈ closure (Reg X ∩ H) :=
      (Finset.mem_filter.mp i).2
    filter_upwards [(eventually_all_finset t).mpr each] with z h
    rintro ⟨Y,j,b⟩
    exact h Y j b
  have reverse : ∀ᶠ z in 𝓝 p, z ∈ Reg X ∩ H → z ∈ Z := by
    have each (Y) (i : Y ∈ s) : ∀ᶠ z in 𝓝 p, z ∈ Y → z ∈ H → z ∈ Z := by
      rcases dichotomy o v dis cover data ir i with l|r
      · exact .of_forall fun _ j _ => ⟨Y,Finset.mem_filter.mpr ⟨i,l⟩,j⟩
      filter_upwards [r] with z j using fun b h => (avoids o dis h (j b)).elim
    filter_upwards [data.2,(eventually_all_finset s).mpr each] with z h j
    rintro ⟨⟨_,g⟩,b⟩
    obtain ⟨Y,i,c⟩ := h.mp g.1
    exact j Y i c b
  apply LocalElimination.changeSet eq
  filter_upwards [a.1.eventually_mem m,forward,reverse.eventually_nhds,closedNear eq] with z j h u c
  refine ⟨fun b => ⟨j,h b⟩,fun b => c (mem_closure_iff_nhds.mpr ?_)⟩
  intro W w
  obtain ⟨y,⟨i,l⟩,e⟩ := mem_closure_iff_nhds.mp b.2 _ (inter_mem w u)
  exact ⟨y,i,l e⟩

end RegularSeparation

/-- Page 194, lines 3–6. The supplied proof treats arbitrary nonempty
analytic sets, allowing the dimensions of the local components to vary. -/
theorem p194_l03 {n : ℕ} {U X : Set (Space n)}
    (a : Subvariety U X) (ne : X.Nonempty) :
    ¬ GloballyReducible U X ↔ IsConnected (Reg X) := by
  obtain ⟨mem,_,dense⟩ := lemma_6_5_10_nonempty a ne
  refine ⟨fun irr => ⟨mem,?_⟩,exercise_6_7_3_connected⟩
  intro H D o v cover left right
  by_contra bad
  have dis : ∀ x ∈ Reg X, x ∈ H → x ∉ D := fun _ i j b => bad ⟨_,i,j,b⟩
  have flip : ∀ x ∈ Reg X, x ∈ D → x ∉ H := fun _ i b j => dis _ i j b
  have incl : Reg X ⊆ X := by
    rintro _ ⟨_,g⟩
    exact g.1
  apply irr
  refine ⟨a,_,_,RegularSeparation.analytic a o v dis cover,
    RegularSeparation.analytic a v o flip (cover.trans (union_comm _ _).subset),?_,?_,?_⟩
  · have split : (Reg X ∩ H) ∪ (Reg X ∩ D) = Reg X := by
      rw [← inter_union_distrib_left,inter_eq_self_of_subset_left cover]
    rw [← inter_union_distrib_left,← closure_union,split]
    exact Subset.antisymm (fun _ h => ⟨a.2.1 h,dense h⟩)
      (fun _ h => p183_l15 a ⟨h.1,closure_mono incl h.2⟩)
  · obtain ⟨p,r,h⟩ := left
    exact fun sub => RegularSeparation.avoids o dis h
      (sub ⟨a.2.1 (incl r),subset_closure ⟨r,h⟩⟩).2
  obtain ⟨p,r,h⟩ := right
  exact fun sub => RegularSeparation.avoids v flip h
    (sub ⟨a.2.1 (incl r),subset_closure ⟨r,h⟩⟩).2
abbrev GlobalIrreducibilityCriterion := @p194_l03

/-- Page 194, lines 3–6, with the no-separation convention of Exercise
6.7.3. The empty variety has no splitting into incomparable analytic
sets, and its regular locus has no separation. -/
theorem p194_l03_preconnected {n : ℕ} {U X : Set (Space n)}
    (analytic : Subvariety U X) :
    ¬ GloballyReducible U X ↔ IsPreconnected (Reg X) := by
  rcases X.eq_empty_or_nonempty with empty | inhabited
  · have regularEmpty : Reg X = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro point ⟨_,chart⟩
      exact Set.notMem_empty point (empty.subset chart.1)
    have irreducible : ¬ GloballyReducible U X := by
      rintro ⟨_,Y,Z,_,_,cover,incomparable,_⟩
      apply incomparable
      intro point member
      have inX := cover.symm.subset (Or.inl member)
      exact (Set.notMem_empty point (empty.subset inX)).elim
    rw [regularEmpty]
    exact iff_of_true irreducible isPreconnected_empty
  have regularInhabited := (lemma_6_5_10_nonempty analytic inhabited).1
  exact (p194_l03 analytic inhabited).trans
    ⟨IsConnected.isPreconnected,fun noSeparation => ⟨regularInhabited,noSeparation⟩⟩
abbrev IrreducibleIffRegularPreconnected := @p194_l03_preconnected

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
