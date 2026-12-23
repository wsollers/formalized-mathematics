import Lebl.TastyBitsOfSeveralComplexVariables.Chapter06.Sheets
import Mathlib.Topology.Homotopy.Lifting

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
open Chapter01 Set Filter Function
open scoped Topology
variable {n m : ℕ} {U : Set (Space n)} {D : Set ℂ} {F : Space n × ℂ → ℂ}

namespace RootSheets

def Graph (D : Set ℂ) (F : Space n × ℂ → ℂ) :=
  {y : Space n × ℂ | y.2 ∈ D ∧ F y = 0}

def base (y : Graph D F) := y.val.1

/-- Each tube singles out one zero. Its index is locally constant
on the graph and supplies the discrete coordinate of a covering chart. -/
lemma covering (o : IsOpen U) (d : IsOpen D)
    (h : DifferentiableOn ℂ F (U ×ˢ D))
    (count : ∀ x ∈ U, (zerosAt F D x).Finite ∧ (zerosAt F D x).ncard = m) :
    IsCoveringMapOn (base (D := D) (F := F)) U := by
  classical
  intro p hp
  obtain ⟨V,T,α,_,_,v,hp,_,dis,all,tube⟩ := exercise_6_3_2 o d h hp count
  let π : Graph D F → Space n := base
  have cont : Continuous π := continuous_subtype_val.fst
  suffices IsEvenlyCovered π p (Fin m) from this.to_isEvenlyCovered_preimage
  refine ⟨inferInstance,V,hp,v.1,v.1.preimage cont,?_⟩
  have label (y : π ⁻¹' V) : ∃ i, α i (π y.val) = y.val.val.2 :=
    (all _ y.property).subset y.val.property
  choose index root using label
  have inTube (y : π ⁻¹' V) : y.val.val.2 ∈ T (index y) := by
    rw [← root y]
    exact (tube _).2.2.1 y.property
  have unique (y : π ⁻¹' V) (i : Fin m) (hy : y.val.val.2 ∈ T i) : index y = i := by
    by_contra ne
    exact disjoint_left.mp (dis ne) (inTube y) hy
  have ci : Continuous index := by
    apply continuous_iff_continuousAt.mpr
    intro y
    have c : Continuous (fun z : π ⁻¹' V => z.val.val.2) :=
      (continuous_subtype_val.comp continuous_subtype_val).snd
    apply (show ContinuousAt (fun _ => index y) y from continuousAt_const).congr_of_eventuallyEq
    filter_upwards [c.continuousAt.preimage_mem_nhds
      ((tube (index y)).1.mem_nhds (inTube y))] with z hz using unique z _ hz
  let sheet (x : V × Fin m) : π ⁻¹' V :=
    ⟨⟨(x.1.val, α x.2 x.1.val), (all _ x.1.property).symm.subset ⟨x.2,rfl⟩⟩,x.1.property⟩
  have cs : Continuous sheet := by
    have cc (i : Fin m) : Continuous (fun x : V => α i x.val) :=
      continuousOn_iff_continuous_restrict.mp (tube i).2.2.2.1.continuousOn
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    apply Continuous.prodMk (continuous_subtype_val.comp continuous_fst)
    apply continuous_iff_continuousAt.mpr
    intro x
    apply ((cc x.2).comp continuous_fst).continuousAt.congr_of_eventuallyEq
    filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
      (isOpen_discrete ({x.2} : Set (Fin m)) |>.mem_nhds (mem_singleton _))]
      with y hy using congrArg (fun i => α i y.1.val) (show y.2 = x.2 from hy)
  refine ⟨{ toFun := fun y => (⟨π y.val,y.property⟩,index y)
            invFun := sheet
            left_inv := ?_
            right_inv := ?_
            continuous_toFun := ((cont.comp continuous_subtype_val).subtype_mk _).prodMk ci
            continuous_invFun := cs },fun _ => rfl⟩
  · intro y
    exact Subtype.ext (Subtype.ext (Prod.ext rfl (root y)))
  · intro x
    exact Prod.ext rfl (unique (sheet x) _ ((tube x.2).2.2.1 x.1.property))

/-- Continuity forces any choice of root to agree locally with its
unique sheet, hence to be holomorphic. -/
lemma holomorphic (o : IsOpen U) (d : IsOpen D)
    (h : DifferentiableOn ℂ F (U ×ˢ D))
    (count : ∀ x ∈ U, (zerosAt F D x).Finite ∧ (zerosAt F D x).ncard = m)
    {g : Space n → ℂ} (cont : ContinuousOn g U) (root : ∀ x ∈ U, g x ∈ zerosAt F D x) :
    DifferentiableOn ℂ g U := by
  intro p hp
  obtain ⟨V,T,α,_,_,v,hp,inc,dis,all,tube⟩ := exercise_6_3_2 o d h hp count
  obtain ⟨i, hi⟩ := (all p hp).subset (root p (inc hp))
  have inner : g p ∈ T i := hi ▸ (tube i).2.2.1 hp
  apply DifferentiableAt.differentiableWithinAt
  apply ((tube i).2.2.2.1.differentiableAt (v.1.mem_nhds hp)).congr_of_eventuallyEq
  filter_upwards [v.1.mem_nhds hp, (cont.continuousAt (o.mem_nhds (inc hp))).preimage_mem_nhds
    ((tube i).1.mem_nhds inner)] with x hx t
  obtain ⟨j, hj⟩ := (all x hx).subset (root x (inc hx))
  have same : j = i := by
    by_contra ne
    change α j x = g x at hj
    exact disjoint_left.mp (dis ne) ((tube j).2.2.1 hx) (by rw [hj]; exact t)
  exact same ▸ hj.symm

end RootSheets
open RootSheets

/-- Continue the m roots from a single fiber. Simple connectivity
makes the continuation independent of the path. Uniqueness prevents
two of the continued sheets from ever colliding. -/
theorem p177_l33 (o : Chapter00.Domain U) (d : Chapter00.Domain D)
    (s : IsSimplyConnected U) (h : DifferentiableOn ℂ F (U ×ˢ D))
    (count : ∀ x ∈ U, (zerosAt F D x).Finite ∧ (zerosAt F D x).ncard = m) :
    ∃ α : Fin m → Space n → ℂ,
      (∀ i, MapsTo (α i) U D ∧ DifferentiableOn ℂ (α i) U) ∧
      ∀ x ∈ U, Injective (fun i => α i x) ∧ zerosAt F D x = range (fun i => α i x) := by
  classical
  letI : SimplyConnectedSpace U := s
  letI : LocallyPathConnectedSpace U := o.1.locallyPathConnectedSpace
  obtain ⟨p,hp⟩ := o.2.nonempty
  letI := (count p hp).1.fintype
  let labels : Fin m ≃ zerosAt F D p :=
    (Fintype.equivFinOfCardEq ((fintypeCard_eq_ncard _).trans (count p hp).2)).symm
  let start (i : Fin m) : Graph D F := ⟨(p,(labels i).val),(labels i).property⟩
  let idU : C(U, Space n) := ⟨Subtype.val,continuous_subtype_val⟩
  have cov := covering o.1 d.1 h count
  have lifts (i : Fin m) := (cov.existsUnique_continuousMap_lifts idU
    (a₀ := ⟨p,hp⟩) (e₀ := start i) rfl fun x => x.property).exists
  choose G lift using lifts
  have onBase (i) (x : U) : (G i x).val.1 = x.val := congrFun (lift i).2 x
  let α (i : Fin m) (x : Space n) := if hx : x ∈ U then (G i ⟨x,hx⟩).val.2 else 0
  have value (i) (x : U) : α i x.val = (G i x).val.2 := dif_pos x.property
  have root (i) (x) (hx : x ∈ U) : α i x ∈ zerosAt F D x := by
    rw [show α i x = _ from value i ⟨x,hx⟩]
    have mem : (G i ⟨x,hx⟩).val.2 ∈ zerosAt F D (G i ⟨x,hx⟩).val.1 :=
      (G i ⟨x,hx⟩).property
    rwa [onBase] at mem
  refine ⟨α,fun i => ⟨fun x hx => (root i x hx).1,holomorphic o.1 d.1 h count ?_ (root i)⟩,?_⟩
  · rw [continuousOn_iff_continuous_restrict]
    exact (continuous_subtype_val.comp (G i).continuous).snd.congr fun x => (value i x).symm
  intro x hx
  let y : U := ⟨x,hx⟩
  have inj : Injective (fun i => α i x) := by
    intro i j eq
    have same : G i y = G j y := Subtype.ext (Prod.ext
      ((onBase i y).trans (onBase j y).symm) (((value i y).symm.trans eq).trans (value j y)))
    have identical := (cov.existsUnique_continuousMap_lifts idU
      (a₀ := y) (e₀ := G j y) (onBase j y) fun z => z.property).unique
      (y₁ := G i) (y₂ := G j) ⟨same,(lift i).2⟩ ⟨rfl,(lift j).2⟩
    have initial : start i = start j := (lift i).1.symm.trans
      ((congrArg (fun g : C(U, Graph D F) => g ⟨p,hp⟩) identical).trans (lift j).1)
    exact labels.injective (Subtype.ext (congrArg (fun z => z.val.2) initial))
  refine ⟨inj,(eq_of_subset_of_ncard_le ?_ ?_ (count x hx).1).symm⟩
  · rintro _ ⟨i,rfl⟩
    exact root i x hx
  · rw [ncard_range_of_injective inj,(count x hx).2]
    simp

abbrev GlobalHolomorphicRootOrdering := @p177_l33

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
