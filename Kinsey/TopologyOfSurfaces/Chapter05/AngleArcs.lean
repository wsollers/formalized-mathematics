import Kinsey.TopologyOfSurfaces.Chapter04.Cells
import Mathlib.Topology.Order.ExtendFrom
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Separation.Hausdorff

/-! An open arc whose boundary is finite has a limit at each end. -/

namespace Kinsey.TopologyOfSurfaces.Chapter05.Angles
open Set Topology Filter Chapter04
noncomputable section

variable {X : Type*} [TopologicalSpace X]

/-- A parametrization of `A` by the open unit interval whose inverse is continuous, the latter
in the form needed for limits. -/
structure Line (A : Set X) (c : ℝ → X) : Prop where
  cont : ContinuousOn c (Ioo 0 1)
  image : c '' Ioo 0 1 = A
  inj : InjOn c (Ioo 0 1)
  away : ∀ t ∈ Ioo (0 : ℝ) 1, ∃ U, IsOpen U ∧ c t ∈ U ∧
    ∀ s ∈ Ioo (0 : ℝ) 1, c s ∈ U → t/2 < s ∧ s < (1+t)/2

lemma flip_mem {t : ℝ} (h : t ∈ Ioo (0 : ℝ) 1) : 1-t ∈ Ioo (0 : ℝ) 1 :=
  ⟨by linarith [h.2],by linarith [h.1]⟩

lemma Line.flip {A : Set X} {c : ℝ → X} (h : Line A c) : Line A fun t => c (1-t) where
  cont := h.cont.comp (by fun_prop) fun _ => flip_mem
  image := by
    rw [← h.image]
    ext x; constructor
    · rintro ⟨t,ht,rfl⟩; exact ⟨1-t,flip_mem ht,rfl⟩
    · rintro ⟨t,ht,rfl⟩; exact ⟨1-t,flip_mem ht,by simp⟩
  inj s hs t ht e := by linarith [h.inj (flip_mem hs) (flip_mem ht) e]
  away t ht := by
    obtain ⟨U,oU,m,a⟩ := h.away (1-t) (flip_mem ht)
    refine ⟨U,oU,m,fun s hs k => ?_⟩
    have := a (1-s) (flip_mem hs) k
    constructor <;> linarith [this.1,this.2]

lemma Line.cluster {A : Set X} {c : ℝ → X} (h : Line A c) {x : X}
    (hx : MapClusterPt x (𝓝[>] (0 : ℝ)) c) : x ∈ closure A \ A := by
  have f := mapClusterPt_iff_frequently.mp hx
  constructor
  · refine mem_closure_iff_nhds.mpr fun U hU => ?_
    obtain ⟨t,m,ht⟩ := ((f U hU).and_eventually (Ioo_mem_nhdsGT zero_lt_one)).exists
    exact ⟨c t,m,h.image ▸ mem_image_of_mem c ht⟩
  · rw [← h.image]
    rintro ⟨t,ht,rfl⟩
    obtain ⟨U,oU,m,a⟩ := h.away t ht
    obtain ⟨s,k,hs,small⟩ := ((f U (oU.mem_nhds m)).and_eventually
      (inter_mem (Ioo_mem_nhdsGT zero_lt_one) (Ioo_mem_nhdsGT (half_pos ht.1)))).exists
    exact (a s hs k).1.not_gt small.2

/-- The start of the arc. -/
theorem Line.left [CompactSpace X] [T2Space X] {A : Set X} {c : ℝ → X} (h : Line A c)
    (fin : (closure A \ A).Finite) : ∃ v ∈ closure A \ A, Tendsto c (𝓝[>] 0) (𝓝 v) := by
  obtain ⟨v,hv⟩ := exists_clusterPt_of_compactSpace (map c (𝓝[>] (0 : ℝ)))
  have mv := h.cluster hv
  have often := mapClusterPt_iff_frequently.mp hv
  let W := (closure A \ A) \ {v}
  obtain ⟨U,V,oU,oV,vU,WV,d⟩ := SeparatedNhds.of_isCompact_isCompact (isCompact_singleton (x := v))
    (fin.sdiff (t := {v})).isCompact disjoint_sdiff_right
  have vU : v ∈ U := vU rfl
  have soon : ∀ᶠ t in 𝓝[>] (0 : ℝ), c t ∈ U ∪ V := by
    by_contra hn
    obtain ⟨x,hx,cx⟩ := (oU.union oV).isClosed_compl.isCompact.exists_mapClusterPt_of_frequently
      (f := c) (not_eventually.mp hn)
    refine hx ?_
    by_cases e : x = v
    · exact .inl (e ▸ vU)
    · exact .inr (WV ⟨h.cluster cx,e⟩)
  obtain ⟨b,hb,sub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' zero_lt_one).mp
    (inter_mem soon (Ioo_mem_nhdsGT zero_lt_one))
  have hb : (0 : ℝ) < b := hb
  have inU : c '' Ioo 0 b ⊆ U := by
    rcases IsPreconnected.subset_or_subset oU oV d (image_subset_iff.mpr fun t ht => (sub ht).1)
      (isPreconnected_Ioo.image c (h.cont.mono fun t ht => (sub ht).2)) with k | k
    · exact k
    · obtain ⟨t,m,ht⟩ := ((often U (oU.mem_nhds vU)).and_eventually (Ioo_mem_nhdsGT hb)).exists
      exact (disjoint_left.mp d m (k (mem_image_of_mem c ht))).elim
  refine ⟨v,mv,tendsto_nhds_of_unique_mapClusterPt fun x hx => ?_⟩
  by_contra e
  obtain ⟨t,m,ht⟩ := ((mapClusterPt_iff_frequently.mp hx V
    (oV.mem_nhds (WV ⟨h.cluster hx,e⟩))).and_eventually (Ioo_mem_nhdsGT hb)).exists
  exact disjoint_left.mp d (inU (mem_image_of_mem c ht)) m

/-- The closed arc. -/
theorem Line.close [CompactSpace X] [T2Space X] {A : Set X} {c : ℝ → X} (h : Line A c)
    (fin : (closure A \ A).Finite) : ∃ a : ℝ → X, ContinuousOn a (Icc 0 1) ∧
      a 0 ∈ closure A \ A ∧ a 1 ∈ closure A \ A ∧ InjOn a (Ioo 0 1) ∧ a '' Ioo 0 1 = A := by
  obtain ⟨v,mv,hv⟩ := h.left fin
  obtain ⟨w,mw,hw⟩ := h.flip.left fin
  have hw : Tendsto c (𝓝[<] 1) (𝓝 w) := by
    have t : Tendsto (fun t : ℝ => 1-t) (𝓝[<] 1) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
      · have : Tendsto (fun t : ℝ => 1-t) (𝓝 1) (𝓝 (1-1)) := (by fun_prop : Continuous fun t : ℝ => 1-t).tendsto 1
        rw [sub_self] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact sub_pos.mpr (mem_Iio.mp ht)
    refine (hw.comp t).congr fun t => ?_
    simp
  have e : EqOn (extendFrom (Ioo 0 1) c) c (Ioo 0 1) := fun t ht =>
    extendFrom_eq (subset_closure ht) (h.cont t ht)
  refine ⟨extendFrom (Ioo 0 1) c,continuousOn_Icc_extendFrom_Ioo h.cont hv hw,?_,?_,
    h.inj.congr e.symm,(image_congr e).trans h.image⟩
  · rw [eq_lim_at_left_extendFrom_Ioo zero_lt_one hv]; exact mv
  · rw [eq_lim_at_right_extendFrom_Ioo zero_lt_one hw]; exact mw

/-- The open unit interval is the open one-cell. -/
def interval_disc : ↥(Ioo (0 : ℝ) 1) ≃ₜ Disc 1 where
  toFun t := ⟨WithLp.toLp 2 fun _ => 2*t.val-1,by
    rw [mem_ball_zero_iff,EuclideanSpace.norm_eq,Fin.sum_univ_one,Real.sqrt_sq_eq_abs,abs_norm,
      Real.norm_eq_abs,abs_lt]
    constructor <;> linarith [t.2.1,t.2.2]⟩
  invFun x := ⟨(x.val 0+1)/2,by
    have h := mem_ball_zero_iff.mp x.2
    rw [EuclideanSpace.norm_eq,Fin.sum_univ_one,Real.sqrt_sq_eq_abs,abs_norm,
      Real.norm_eq_abs,abs_lt] at h
    constructor <;> linarith [h.1,h.2]⟩
  left_inv t := Subtype.ext (by change (2*t.val-1+1)/2 = t.val; ring)
  right_inv x := Subtype.ext (by
    ext i
    rw [Subsingleton.elim i 0]
    change 2*((x.val 0+1)/2)-1 = x.val 0
    ring)
  continuous_toFun := by
    refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp ?_) _
    fun_prop
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    fun_prop

lemma line_of {A : Set X} (q : ↥(Ioo (0 : ℝ) 1) ≃ₜ A) : ∃ c, Line A c := by
  classical
  let c (t : ℝ) : X := q (if h : t ∈ Ioo (0 : ℝ) 1 then ⟨t,h⟩ else ⟨1/2,by norm_num,by norm_num⟩)
  have hc (t : ↥(Ioo (0 : ℝ) 1)) : c t = q t :=
    congrArg (fun s => (q s : X)) (dif_pos t.2)
  refine ⟨c,?_,?_,?_,?_⟩
  · rw [continuousOn_iff_continuous_restrict]
    exact (continuous_subtype_val.comp q.continuous).congr fun t => (hc t).symm
  · ext x; constructor
    · rintro ⟨t,-,rfl⟩; exact Subtype.property _
    · intro hx
      refine ⟨q.symm ⟨x,hx⟩,Subtype.property _,?_⟩
      rw [hc,q.apply_symm_apply]
  · intro s hs t ht e
    have := (hc ⟨s,hs⟩).symm.trans (e.trans (hc ⟨t,ht⟩))
    exact congrArg Subtype.val (q.injective (Subtype.ext this))
  · intro t ht
    let S : Set ↥(Ioo (0 : ℝ) 1) := {s | t/2 < s.val ∧ s.val < (1+t)/2}
    have oS : IsOpen S := (isOpen_Ioo (a := t/2) (b := (1+t)/2)).preimage continuous_subtype_val
    obtain ⟨U,oU,e⟩ := isOpen_induced_iff.mp (q.isOpenMap S oS)
    have key (s : ↥(Ioo (0 : ℝ) 1)) : c s ∈ U ↔ s ∈ S := by
      rw [hc]
      change q s ∈ Subtype.val ⁻¹' U ↔ _
      rw [e]
      exact q.injective.mem_set_image
    refine ⟨U,oU,(key ⟨t,ht⟩).mpr ⟨?_,?_⟩,fun s hs m => (key ⟨s,hs⟩).mp m⟩
    · change t/2 < t; linarith [ht.1]
    · change t < (1+t)/2; linarith [ht.2]

end
end Kinsey.TopologyOfSurfaces.Chapter05.Angles
