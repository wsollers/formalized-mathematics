import Kinsey.TopologyOfSurfaces.Chapter11.Passes

/-! Filling the lakes of an island. On each lake the field is replaced by the
cone on its values along the shore, which has one zero. -/

namespace Kinsey.TopologyOfSurfaces.Chapter11
open Chapter02 Chapter07 Chapter08 Chapter10 Octahedra Counting Metric Set
open scoped Topology Gradient
noncomputable section

/-- The cone on the values of `f` on the unit circle. -/
def coneOf (f : Space 0 → Space 0) (z : Space 0) : Space 0 := ‖z‖ • f (‖z‖⁻¹ • z)

lemma cone_cont {f : Space 0 → Space 0} (hf : Continuous f) : Continuous (coneOf f) := by
  refine continuous_iff_continuousAt.mpr fun z => ?_
  by_cases hz : z = 0
  · subst hz
    obtain ⟨C,hC⟩ := (isCompact_closedBall (0 : Space 0) 1).exists_bound_of_continuousOn
      hf.continuousOn
    have z0 : coneOf f 0 = 0 := by rw [coneOf,norm_zero,zero_smul]
    rw [ContinuousAt,z0]
    have lim : Filter.Tendsto (fun z : Space 0 => ‖z‖*C) (𝓝 0) (𝓝 0) := by
      have k : Continuous fun z : Space 0 => ‖z‖*C := by fun_prop
      have k := k.tendsto 0
      rwa [norm_zero,zero_mul] at k
    refine squeeze_zero_norm (fun z => ?_) lim
    rw [coneOf,norm_smul,norm_norm]
    refine mul_le_mul_of_nonneg_left (hC _ ?_) (norm_nonneg _)
    rw [mem_closedBall_zero_iff,norm_smul,norm_inv,norm_norm]
    exact inv_mul_le_one
  · have k : ContinuousAt (fun z : Space 0 => ‖z‖⁻¹ • z) z :=
      (continuousAt_id.norm.inv₀ (norm_ne_zero_iff.mpr hz)).smul continuousAt_id
    exact continuousAt_id.norm.smul (hf.continuousAt.comp k)

lemma cone_rim (f : Space 0 → Space 0) {z : Space 0} (hz : ‖z‖ = 1) : coneOf f z = f z := by
  rw [coneOf,hz,inv_one,one_smul,one_smul]

lemma cone_zero {f : Space 0 → Space 0} (h0 : ∀ z, ‖z‖ = 1 → f z ≠ 0) {z : Space 0} :
    coneOf f z = 0 ↔ z = 0 := by
  constructor
  · intro e
    by_contra hz
    rcases smul_eq_zero.mp e with k | k
    · exact hz (norm_eq_zero.mp k)
    · exact h0 _ (by rw [norm_smul,norm_inv,norm_norm,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]) k
  · rintro rfl
    rw [coneOf,norm_zero,zero_smul]

section Fill
variable {L : Set (Space 0)}

open Classical in
/-- The field `g` with the lake `L` filled. -/
def fillLake (e : Ball 0 ≃ₜ L) (g : Space 0 → Space 0) (y : Space 0) : Space 0 :=
  if h : y ∈ L then coneOf (fun z => g (e (clip z)).val) (e.symm ⟨y,h⟩).val else 0

lemma fill_at (e : Ball 0 ≃ₜ L) (g : Space 0 → Space 0) (z : Ball 0) :
    fillLake e g (e z).val = coneOf (fun z => g (e (clip z)).val) z.val := by
  rw [fillLake,dif_pos (e z).2]
  exact congrArg (fun z : Ball 0 => coneOf _ z.val) (e.symm_apply_apply z)

lemma fill_cont (e : Ball 0 ≃ₜ L) {g : Space 0 → Space 0} (hg : Continuous g) :
    ContinuousOn (fillLake e g) L := by
  rw [continuousOn_iff_continuous_restrict]
  have k : Continuous fun y : L => coneOf (fun z => g (e (clip z)).val) (e.symm y).val :=
    (cone_cont (hg.comp (continuous_subtype_val.comp (e.continuous.comp clip_cont)))).comp
      (continuous_subtype_val.comp e.symm.continuous)
  refine k.congr fun y => ?_
  rw [restrict_apply,fillLake,dif_pos y.2]

lemma fill_rim (e : Ball 0 ≃ₜ L) (g : Space 0 → Space 0) {y : Space 0} (hy : y ∈ L)
    (rim : y ∉ interior L) : fillLake e g y = g y := by
  obtain ⟨z,hz⟩ := e.surjective ⟨y,hy⟩
  obtain rfl : (e z).val = y := congrArg Subtype.val hz
  have one : ‖z.val‖ = 1 := (Chapter10.bound z).eq_of_not_lt fun k =>
    rim (mem_interior_iff_mem_nhds.mpr ((disc_inner e z).mpr k))
  rw [fill_at,cone_rim _ one,clip_fixed]

/-- The filled lake has one zero. -/
lemma fill_disc (e : Ball 0 ≃ₜ L) {g : Space 0 → Space 0} (hg : Continuous g)
    (h0 : ∀ y ∈ frontier L, g y ≠ 0) : IndexDisc (fillLake e g) (e (clip 0)).val L := by
  have c0 : (clip (0 : Space 0)).val = 0 := clip_small (by rw [norm_zero]; exact zero_le_one)
  refine ⟨fill_cont e hg,(disc_inner e _).mpr (by rw [c0,norm_zero]; exact one_pos),fun y hy => ?_⟩
  obtain ⟨z,hz⟩ := e.surjective ⟨y,hy⟩
  obtain rfl : (e z).val = y := congrArg Subtype.val hz
  rw [fill_at,cone_zero fun w hw => ?_]
  · constructor
    · intro k
      exact congrArg (fun z => (e z).val) (Subtype.ext (k.trans c0.symm))
    · intro k
      rw [e.injective (Subtype.ext k),c0]
  · refine h0 _ ?_
    rw [disc_boundary e]
    have wr : w ∈ sphere (0 : Space 0) 1 := mem_sphere_zero_iff_norm.mpr hw
    exact ⟨⟨w,wr⟩,congrArg (fun z => (e z).val) (clip_rim (⟨w,wr⟩ : Rim 0)).symm⟩

end Fill

variable {D : Set (Space 0)} {ι : Type} {L : ι → Set (Space 0)}

/-- What is left of an island when its lakes are removed, with the shores. -/
def land (D : Set (Space 0)) (L : ι → Set (Space 0)) : Set (Space 0) := D \ ⋃ i, interior (L i)

lemma land_inner (hL : ∀ i, IsClosed (L i)) {x : Space 0} (hD : x ∈ interior D)
    (off : ∀ i, x ∉ L i) [Finite ι] : land D L ∈ 𝓝 x := by
  have o : IsOpen (interior D ∩ ⋂ i, (L i)ᶜ) :=
    isOpen_interior.inter (isOpen_iInter_of_finite fun i => (hL i).isOpen_compl)
  refine Filter.mem_of_superset (o.mem_nhds ⟨hD,mem_iInter.mpr off⟩) ?_
  rintro y ⟨hy,k⟩
  refine ⟨interior_subset hy,fun m => ?_⟩
  obtain ⟨i,hi⟩ := mem_iUnion.mp m
  exact mem_iInter.mp k i (interior_subset hi)

/-- The indices of the gradient on the land add up to one less the number of
lakes, if the coast and every shore are regular level curves. -/
theorem land_sum [Finite ι] (d : Ball 0 ≃ₜ D) (e : ∀ i, Ball 0 ≃ₜ L i)
    (inside : ∀ i, L i ⊆ interior D) (apart : Pairwise fun i j => Disjoint (L i) (L j))
    {h : Space 0 → ℝ} (hh : ContDiff ℝ 1 h) {c : ℝ} (b : ι → ℝ)
    (coast : ∀ y ∈ frontier D, h y = c ∧ ∇ h y ≠ 0)
    (shore : ∀ i, ∀ y ∈ frontier (L i), h y = b i ∧ ∇ h y ≠ 0)
    {S : Finset (Space 0)} (hS : ∀ x, x ∈ S ↔ x ∈ land D L ∧ ∇ h x = 0) :
    (∀ x ∈ S, land D L ∈ 𝓝 x) ∧ ∑ x ∈ S, index (∇ h) x + Nat.card ι = 1 := by
  classical
  haveI := Fintype.ofFinite ι
  have hg := slope_cont hh
  have cl (i) : IsClosed (L i) := (disc_compact (e i)).isClosed
  have clD : IsClosed D := (disc_compact d).isClosed
  have clA : IsClosed (land D L) :=
    clD.sdiff (isOpen_iUnion fun i => isOpen_interior)
  have offL {x} (hx : x ∈ S) (i) : x ∉ L i := fun k => by
    obtain ⟨⟨_,n⟩,z⟩ := (hS x).mp hx
    refine (shore i x ?_).2 z
    rw [(cl i).frontier_eq]
    exact ⟨k,fun m => n (mem_iUnion.mpr ⟨i,m⟩)⟩
  have near : ∀ x ∈ S, land D L ∈ 𝓝 x := fun x hx => by
    obtain ⟨⟨xD,_⟩,z⟩ := (hS x).mp hx
    refine land_inner cl ?_ (offL hx)
    by_contra n
    exact (coast x (by rw [clD.frontier_eq]; exact ⟨xD,n⟩)).2 z
  refine ⟨near,?_⟩
  -- The filled field.
  let v (y : Space 0) : Space 0 :=
    if k : ∃ i, y ∈ L i then fillLake (e k.choose) (∇ h) y else ∇ h y
  have vL (i) : EqOn v (fillLake (e i) (∇ h)) (L i) := fun y hy => by
    have k : ∃ i, y ∈ L i := ⟨i,hy⟩
    have same : k.choose = i := by
      by_contra ne
      exact disjoint_left.mp (apart ne) k.choose_spec hy
    simp only [v,dif_pos k]
    rw [same]
  have vA : EqOn v (∇ h) (land D L) := fun y hy => by
    by_cases k : ∃ i, y ∈ L i
    · obtain ⟨i,hi⟩ := k
      rw [vL i hi]
      exact fill_rim (e i) _ hi fun m => hy.2 (mem_iUnion.mpr ⟨i,m⟩)
    · simp only [v,dif_neg k]
  have cover : D = land D L ∪ ⋃ i, L i := by
    ext y
    constructor
    · intro hy
      by_cases k : ∃ i, y ∈ L i
      · exact .inr (mem_iUnion.mpr k)
      · refine .inl ⟨hy,fun m => k ?_⟩
        obtain ⟨i,hi⟩ := mem_iUnion.mp m
        exact ⟨i,interior_subset hi⟩
    · rintro (hy | hy)
      · exact hy.1
      · obtain ⟨i,hi⟩ := mem_iUnion.mp hy
        exact interior_subset (inside i hi)
  have hv : ContinuousOn v D := by
    rw [cover]
    refine ContinuousOn.union_of_isClosed (hg.continuousOn.congr vA) ?_ clA
      (isClosed_iUnion_of_finite cl)
    exact (locallyFinite_of_finite L).continuousOn_iUnion cl fun i =>
      (fill_cont (e i) hg).congr (vL i)
  obtain ⟨w,hw,ew⟩ := spreads clD hv
  have disc (i) : IndexDisc v (e i (clip 0)).val (L i) := by
    have k := fill_disc (e i) hg fun y hy => (shore i y hy).2
    exact ⟨k.1.congr (vL i),k.2.1,fun y hy => by rw [vL i hy]; exact k.2.2 y hy⟩
  let a (i : ι) : Space 0 := (e i (clip 0)).val
  have aL (i) : a i ∈ L i := (e i (clip 0)).2
  have ainj : Function.Injective a := fun i j k => by
    by_contra ne
    exact disjoint_left.mp (apart ne) (aL i) (k ▸ aL j)
  let T := Finset.univ.image a
  have hT (x) : x ∈ S ∪ T ↔ x ∈ D ∧ v x = 0 := by
    rw [Finset.mem_union,Finset.mem_image]
    constructor
    · rintro (hx | ⟨i,_,rfl⟩)
      · obtain ⟨xA,z⟩ := (hS x).mp hx
        exact ⟨xA.1,(vA xA).trans z⟩
      · exact ⟨interior_subset (inside i (aL i)),((disc i).2.2 _ (aL i)).mpr rfl⟩
    · rintro ⟨xD,z⟩
      by_cases k : ∃ i, x ∈ L i
      · obtain ⟨i,hi⟩ := k
        exact .inr ⟨i,Finset.mem_univ _,(((disc i).2.2 x hi).mp z).symm⟩
      · have xA : x ∈ land D L := ⟨xD,fun m => k <| by
          obtain ⟨i,hi⟩ := mem_iUnion.mp m
          exact ⟨i,interior_subset hi⟩⟩
        exact .inl ((hS x).mpr ⟨xA,(vA xA).symm.trans z⟩)
  have apartST : Disjoint S T := Finset.disjoint_left.mpr fun x hx k => by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp k
    exact offL hx i (aL i)
  have nearT : ∀ x ∈ S ∪ T, D ∈ 𝓝 x := fun x hx => by
    rcases Finset.mem_union.mp hx with hx | hx
    · exact Filter.mem_of_superset (near x hx) sdiff_subset
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
      exact mem_interior_iff_mem_nhds.mp (inside i (aL i))
  have total := winding_sum d (Homeomorph.refl _) hw ew hT nearT
  have outer : rimWinding v d (Homeomorph.refl _) = orientation d (Homeomorph.refl _) := by
    rw [← wind_level d _ hh (fun y hy => (coast y hy).1) fun y hy => (coast y hy).2]
    refine congrArg spin (funext fun x => vA ?_)
    have f : (rimChart d (Homeomorph.refl _) x).val ∈ frontier D := by
      rw [disc_boundary d]; exact ⟨x,rfl⟩
    rw [clD.frontier_eq] at f
    refine ⟨f.1,fun m => ?_⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp m
    exact f.2 (inside i (interior_subset hi))
  have wet (i) : index w (a i) = 1 := by
    have k := (disc i).winding hw (ew.mono ((inside i).trans interior_subset)) (e i)
      (Homeomorph.refl _)
    have l : rimWinding v (e i) (Homeomorph.refl _) = orientation (e i) (Homeomorph.refl _) := by
      rw [← wind_level (e i) _ hh (fun y hy => (shore i y hy).1) fun y hy => (shore i y hy).2]
      refine congrArg spin (funext fun x => ?_)
      have f : (rimChart (e i) (Homeomorph.refl _) x).val ∈ frontier (L i) := by
        rw [disc_boundary (e i)]; exact ⟨x,rfl⟩
      rw [(cl i).frontier_eq] at f
      exact (vL i f.1).trans (fill_rim (e i) _ f.1 f.2)
    rw [l] at k
    rcases orientation_sign (e i) (Homeomorph.refl _) with o | o <;> rw [o] at k <;> linarith
  have dry : ∀ x ∈ S, index w x = index (∇ h) x := fun x hx => by
    obtain ⟨ρ,hρ,al⟩ := lonely ew hT (nearT x (Finset.mem_union_left _ hx))
    exact index_near hw hg ((ew.mono sdiff_subset).trans vA) (fun _ _ => rfl) (near x hx)
      (near x hx) hρ al
  rw [outer,Finset.sum_union apartST,Finset.sum_congr rfl dry,
    Finset.sum_image fun i _ j _ k => ainj k,Finset.sum_congr rfl fun i _ => wet i,
    Finset.sum_const,Finset.card_univ,nsmul_one,← Nat.card_eq_fintype_card] at total
  rcases orientation_sign d (Homeomorph.refl _) with o | o <;> rw [o] at total <;> linarith

end
end Kinsey.TopologyOfSurfaces.Chapter11
