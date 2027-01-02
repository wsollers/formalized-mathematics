import Kinsey.TopologyOfSurfaces.Chapter11.DiscDomains
import Kinsey.TopologyOfSurfaces.Chapter11.Smooth

/-! The winding of a field on the boundary of any disc is the sum of the
indices of its zeros. Discs may be of any shape; their boundary charts carry
orientations, and indices are read from discs of the same orientation. -/

namespace Kinsey.TopologyOfSurfaces.Chapter11
open Chapter02 Chapter07 Chapter08 Chapter10 Octahedra Counting Metric Set
open scoped Topology
noncomputable section

variable {m : ℕ} {D E : Set (Space m)}

/-- Winding of a field on the boundary of a disc in space of dimension at
least two, in the homology of the octahedral sphere. -/
def rimWinding (v : Space m → Space m) (d : Ball m ≃ₜ D) (u : Rim m ≃ₜ Rim m) : ℤ :=
  spin fun x => v (rimChart d u x).val

/-- The orientation given by a boundary chart: winding of the field pointing
away from the centre of the disc. -/
def orientation (d : Ball m ≃ₜ D) (u : Rim m ≃ₜ Rim m) : ℤ :=
  spin fun x => (rimChart d u x).val - (d (clip 0)).val

def chart (d : Ball m ≃ₜ D) (y : Ball m) : Space m := (d y).val
lemma chart_cont (d : Ball m ≃ₜ D) : Continuous (chart d) := continuous_subtype_val.comp d.continuous
lemma chart_inj (d : Ball m ≃ₜ D) : Function.Injective (chart d) :=
  Subtype.val_injective.comp d.injective
lemma chart_range (d : Ball m ≃ₜ D) : range (chart d) = D := by
  rw [show chart d = Subtype.val ∘ d from rfl,range_comp,d.surjective.range_eq,image_univ,
    Subtype.range_coe]
lemma disc_compact (d : Ball m ≃ₜ D) : IsCompact D :=
  chart_range d ▸ isCompact_range (chart_cont d)

abbrev twist (u : Rim m ≃ₜ Rim m) : ℤ :=
  complexDegree (octahedron (m+1)) (topCount m).symm u

lemma twist_sign (u : Rim m ≃ₜ Rim m) : twist u = 1 ∨ twist u = -1 := complexDegree_homeo _ _ u

lemma skin_cont : Continuous (includeSkin : Rim m → Ball m) := continuous_subtype_val.subtype_mk _

lemma orientation_eq (d : Ball m ≃ₜ D) (u : Rim m ≃ₜ Rim m) :
    orientation d u = turn (chart d) * twist u := by
  refine spin_comp (u := fun x => chart d (includeSkin x) - chart d (clip 0))
    (((chart_cont d).comp skin_cont).sub continuous_const) (fun x e => ?_) (u : C(Rim m,Rim m))
  have a := congrArg Subtype.val (chart_inj d (sub_eq_zero.mp e))
  rw [clip_small (by rw [norm_zero]; exact zero_le_one)] at a
  exact sphere_ne x a

/-- A boundary chart has one of two orientations. -/
theorem orientation_sign (d : Ball m ≃ₜ D) (u : Rim m ≃ₜ Rim m) :
    orientation d u = 1 ∨ orientation d u = -1 := by
  rw [orientation_eq]
  rcases turn_sign (chart_cont d) (chart_inj d) with a | a <;>
    rcases twist_sign u with b | b <;> rw [a,b] <;> norm_num

/-- A disc is a neighborhood of exactly those of its points which are not on
the boundary sphere. -/
theorem disc_inner (d : Ball m ≃ₜ D) (y : Ball m) : D ∈ 𝓝 (d y).val ↔ ‖y.val‖ < 1 := by
  constructor
  · intro h
    obtain ⟨r,hr,sub⟩ := nhds_basis_closedBall.mem_iff.mp h
    have inD (z : Ball m) : (d y).val + r • z.val ∈ D := sub (by
      rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hr.le]
      nlinarith [Chapter10.bound z])
    let k (z : Ball m) : Space m := (d.symm ⟨_,inD z⟩).val
    have kc : Continuous k := by
      refine continuous_subtype_val.comp (d.symm.continuous.comp ?_)
      exact (by fun_prop : Continuous fun z : Ball m => (d y).val + r • z.val).subtype_mk _
    have kinj : Function.Injective k := fun a b e => by
      have := congrArg Subtype.val (d.symm.injective (Subtype.ext e))
      exact Subtype.ext (smul_right_injective _ hr.ne' (add_left_cancel this))
    have c0 : (clip (0 : Space m)).val = 0 := clip_small (by rw [norm_zero]; exact zero_le_one)
    have near := covers_near kc kinj (z := clip 0) (by rw [c0,norm_zero]; exact one_pos)
    have centre : k (clip 0) = y.val := by
      have : (⟨_,inD (clip 0)⟩ : D) = d y := Subtype.ext (by
        change (d y).val + r • (clip (0 : Space m)).val = _
        rw [c0,smul_zero,add_zero])
      change (d.symm _).val = _
      rw [this,d.symm_apply_apply]
    rw [centre] at near
    have inside : closedBall (0 : Space m) 1 ∈ 𝓝 y.val :=
      Filter.mem_of_superset near (by rintro _ ⟨z,rfl⟩; exact (d.symm _).2)
    have := mem_interior_iff_mem_nhds.mpr inside
    rwa [interior_closedBall _ one_ne_zero,mem_ball_zero_iff] at this
  · intro h
    have := covers_near (chart_cont d) (chart_inj d) h
    rwa [chart_range] at this

/-- The sphere used as the boundary of a disc is its topological boundary. -/
theorem disc_boundary (d : Ball m ≃ₜ D) :
    frontier D = range fun x : Rim m => (d (includeSkin x)).val := by
  ext q
  rw [(disc_compact d).isClosed.frontier_eq]
  constructor
  · rintro ⟨hq,out⟩
    obtain ⟨y,hy⟩ := d.surjective ⟨q,hq⟩
    have e : (d y).val = q := congrArg Subtype.val hy
    have big : ¬‖y.val‖ < 1 := fun l => out (mem_interior_iff_mem_nhds.mpr
      (e ▸ (disc_inner d y).mpr l))
    exact ⟨⟨y.val,mem_sphere_zero_iff_norm.mpr
      ((Chapter10.bound y).antisymm (not_lt.mp big))⟩,e⟩
  · rintro ⟨x,rfl⟩
    refine ⟨(d _).2,fun h => ?_⟩
    exact ((disc_inner d _).mp (mem_interior_iff_mem_nhds.mp h)).ne (Chapter10.unit x)

lemma spreads (hD : IsClosed D) {v : Space m → Space m} (hv : ContinuousOn v D) :
    ∃ w, Continuous w ∧ EqOn w v D := by
  obtain ⟨G,hG⟩ := ContinuousMap.exists_restrict_eq hD ⟨D.restrict v,hv.restrict⟩
  exact ⟨G,G.continuous,fun y hy =>
    congrArg (fun f : C(D,Space m) => f ⟨y,hy⟩) hG⟩

lemma lonely {S : Finset (Space m)} {v w : Space m → Space m} (hE : EqOn w v D)
    (hS : ∀ y, y ∈ S ↔ y ∈ D ∧ v y = 0) {x : Space m} (hx : D ∈ 𝓝 x) :
    ∃ ρ, 0 < ρ ∧ Alone w x ρ := by
  classical
  have mem : ((S.erase x : Finset (Space m)) : Set (Space m))ᶜ ∈ 𝓝 x :=
    (S.erase x).finite_toSet.isClosed.isOpen_compl.mem_nhds (by simp)
  obtain ⟨ρ,hρ,sub⟩ := nhds_basis_closedBall.mem_iff.mp (Filter.inter_mem mem hx)
  refine ⟨ρ,hρ,fun y hy e => ?_⟩
  by_contra ne
  have yD := (sub hy).2
  exact (sub hy).1 (Finset.mem_coe.mpr (Finset.mem_erase.mpr
    ⟨ne,(hS y).mpr ⟨yD,(hE yD).symm.trans e⟩⟩))

lemma winding_sum (d : Ball m ≃ₜ D) (u : Rim m ≃ₜ Rim m) {v w : Space m → Space m}
    (hw : Continuous w) (hE : EqOn w v D) {S : Finset (Space m)}
    (hS : ∀ y, y ∈ S ↔ y ∈ D ∧ v y = 0) (near : ∀ x ∈ S, D ∈ 𝓝 x) :
    rimWinding v d u = (∑ x ∈ S, index w x) * orientation d u := by
  classical
  have hc := chart_cont d
  have inj := chart_inj d
  let V (y : Space m) := w (chart d (clip y))
  have hV : Continuous V := hw.comp (hc.comp clip_cont)
  let p (x : Space m) : Space m := if h : x ∈ D then (d.symm ⟨x,h⟩).val else 0
  have back (y : Ball m) : p (d y).val = y.val := by
    simp only [p,dif_pos (d y).2]
    exact congrArg Subtype.val (d.symm_apply_apply y)
  have small (y : Ball m) (e : v (d y).val = 0) : ‖y.val‖ < 1 :=
    (disc_inner d y).mp (near _ ((hS _).mpr ⟨(d y).2,e⟩))
  have zeros (z : Space m) : V z = 0 ↔ z ∈ S.image p := by
    rw [Finset.mem_image]
    constructor
    · intro e
      have e' : v (d (clip z)).val = 0 := (hE (d (clip z)).2).symm.trans e
      exact ⟨_,(hS _).mpr ⟨(d (clip z)).2,e'⟩,(back _).trans (clip_mid (small _ e') rfl).symm⟩
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨xD,e⟩ := (hS x).mp hx
      obtain ⟨y,hy⟩ := d.surjective ⟨x,xD⟩
      obtain rfl : (d y).val = x := congrArg Subtype.val hy
      rw [back]
      change w (d (clip y.val)).val = 0
      rw [clip_fixed,hE xD,e]
  have far : Far V 1 := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ((zeros z).mp hz)
    obtain ⟨xD,e⟩ := (hS x).mp hx
    obtain ⟨y,hy⟩ := d.surjective ⟨x,xD⟩
    obtain rfl : (d y).val = x := congrArg Subtype.val hy
    rw [back]
    exact small y e
  have count := zeros_counted _ hV (S.image p) rfl zeros zero_le_one far
  rw [Finset.sum_image (fun a ha b hb e => by
    have aD := ((hS a).mp ha).1
    have bD := ((hS b).mp hb).1
    simp only [p,dif_pos aD,dif_pos bD] at e
    exact congrArg Subtype.val (d.symm.injective (Subtype.ext e)))] at count
  have each : ∀ x ∈ S, index V (p x) = index w x * turn (chart d) := by
    intro x hx
    obtain ⟨xD,e⟩ := (hS x).mp hx
    obtain ⟨y,hy⟩ := d.surjective ⟨x,xD⟩
    obtain rfl : (d y).val = x := congrArg Subtype.val hy
    obtain ⟨ρ,hρ,al⟩ := lonely hE hS (near _ hx)
    have at' : chart d (clip y.val) = (d y).val := by rw [clip_fixed]; rfl
    have k := index_through hc inj hw (small y e) hρ (by rwa [at'])
    rw [at'] at k
    rwa [back]
  rw [Finset.sum_congr rfl each,← Finset.sum_mul,round_disc] at count
  have off (x : Rim m) : V x.val ≠ 0 := fun e => (far _ e).ne (Chapter10.unit x)
  have turned := spin_comp (u := fun x : Rim m => V x.val) (by fun_prop) off (u : C(Rim m,Rim m))
  rw [count] at turned
  rw [orientation_eq,← mul_assoc]
  refine Eq.trans ?_ turned
  refine congrArg spin (funext fun x => ?_)
  change v (d (includeSkin (u x))).val = w (d (clip (u x).val)).val
  rw [clip_rim,hE (d _).2]

/-- Two fields which agree near a zero have the same index there. -/
lemma index_near {v w w' : Space m → Space m} (hw : Continuous w) (hw' : Continuous w')
    (hE : EqOn w v D) (hE' : EqOn w' v E) {x : Space m} (xD : D ∈ 𝓝 x) (xE : E ∈ 𝓝 x)
    {ρ : ℝ} (hρ : 0 < ρ) (al : Alone w x ρ) : index w x = index w' x := by
  obtain ⟨r,hr,sub⟩ := nhds_basis_closedBall.mem_iff.mp (Filter.inter_mem xD xE)
  exact index_congr hw hw' hr (fun z hz => (hE (sub hz).1).trans (hE' (sub hz).2).symm) hρ al

/-- A disc neighborhood of `x` in which a field has no zero but `x`. -/
def IndexDisc (v : Space m → Space m) (x : Space m) (D : Set (Space m)) : Prop :=
  ContinuousOn v D ∧ D ∈ 𝓝 x ∧ ∀ y, y ∈ D → (v y = 0 ↔ y = x)

lemma IndexDisc.zeros {v : Space m → Space m} {x : Space m} (h : IndexDisc v x D) (y : Space m) :
    y ∈ ({x} : Finset (Space m)) ↔ y ∈ D ∧ v y = 0 := by
  rw [Finset.mem_singleton]
  constructor
  · rintro rfl
    have := mem_of_mem_nhds h.2.1
    exact ⟨this,(h.2.2 y this).mpr rfl⟩
  · exact fun k => (h.2.2 y k.1).mp k.2

lemma IndexDisc.winding {v w : Space m → Space m} {x : Space m} (h : IndexDisc v x D)
    (hw : Continuous w) (hE : EqOn w v D) (d : Ball m ≃ₜ D) (u : Rim m ≃ₜ Rim m) :
    rimWinding v d u = index w x * orientation d u := by
  rw [winding_sum d u hw hE h.zeros fun y hy => by rw [Finset.mem_singleton.mp hy]; exact h.2.1,
    Finset.sum_singleton]

/-- The index does not depend on the disc, only on its orientation. -/
theorem p234_l12 {v : Space m → Space m} {x : Space m} (hD : IndexDisc v x D)
    (hE : IndexDisc v x E) (d : Ball m ≃ₜ D) (u : Rim m ≃ₜ Rim m) (e : Ball m ≃ₜ E)
    (s : Rim m ≃ₜ Rim m) (same : orientation d u = orientation e s) :
    rimWinding v d u = rimWinding v e s := by
  obtain ⟨w,hw,ew⟩ := spreads (disc_compact d).isClosed hD.1
  obtain ⟨w',hw',ew'⟩ := spreads (disc_compact e).isClosed hE.1
  obtain ⟨ρ,hρ,al⟩ := lonely ew hD.zeros hD.2.1
  rw [hD.winding hw ew,hE.winding hw' ew',same,
    index_near hw hw' ew ew' hD.2.1 hE.2.1 hρ al]
abbrev IndexIsWellDefined := @p234_l12

/-- Poincare's theorem: the zeros are finite in number, and the winding on
the boundary is the sum of the indices, each read on any disc neighborhood of
its zero with the orientation of the given one. -/
theorem theorem_11_10 {v : Space m → Space m} (d : Ball m ≃ₜ D) (u : Rim m ≃ₜ Rim m)
    (hv : ContinuousOn v D) (isolated : IsolatedZeros (D.restrict v))
    (rim : ∀ y ∈ frontier D, v y ≠ 0) :
    ∃ S : Finset (Space m), (∀ x, x ∈ S ↔ x ∈ D ∧ v x = 0) ∧
      ∀ (P : Space m → Set (Space m)) (e : ∀ x, Ball m ≃ₜ P x) (s : Space m → (Rim m ≃ₜ Rim m)),
        (∀ x ∈ S, IndexDisc v x (P x) ∧ orientation (e x) (s x) = orientation d u) →
        rimWinding v d u = ∑ x ∈ S, rimWinding v (e x) (s x) := by
  classical
  haveI : CompactSpace D := isCompact_iff_compactSpace.mp (disc_compact d)
  have fin := (p237_l02 (⟨D.restrict v,hv.restrict⟩ : C(D,Space m)) isolated).image Subtype.val
  have hS (x : Space m) : x ∈ fin.toFinset ↔ x ∈ D ∧ v x = 0 := by
    rw [Finite.mem_toFinset]
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨y.2,hy⟩
    · rintro ⟨xD,e⟩
      exact ⟨⟨x,xD⟩,e,rfl⟩
  have near : ∀ x ∈ fin.toFinset, D ∈ 𝓝 x := by
    intro x hx
    obtain ⟨xD,e⟩ := (hS x).mp hx
    by_contra no
    refine rim x ?_ e
    rw [(disc_compact d).isClosed.frontier_eq]
    exact ⟨xD,fun h => no (mem_interior_iff_mem_nhds.mp h)⟩
  refine ⟨fin.toFinset,hS,fun P e s hP => ?_⟩
  obtain ⟨w,hw,ew⟩ := spreads (disc_compact d).isClosed hv
  rw [winding_sum d u hw ew hS near,Finset.sum_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  obtain ⟨hE,o⟩ := hP x hx
  obtain ⟨w',hw',ew'⟩ := spreads (disc_compact (e x)).isClosed hE.1
  obtain ⟨ρ,hρ,al⟩ := lonely ew hS (near x hx)
  rw [hE.winding hw' ew',o,index_near hw hw' ew ew' (near x hx) hE.2.1 hρ al]
abbrev PoincareIndexTheoremForTheDisc := @theorem_11_10

end
end Kinsey.TopologyOfSurfaces.Chapter11
