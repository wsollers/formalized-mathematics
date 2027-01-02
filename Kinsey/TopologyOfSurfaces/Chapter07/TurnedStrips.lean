import Kinsey.TopologyOfSurfaces.Chapter07.OrientationBundle

/-! A map into the space of local orientations cannot repeat itself after a reflection. Hence that
space contains no Möbius band. -/

namespace Kinsey.TopologyOfSurfaces.Chapter07.Signs
open Chapter02 Chapter10 Chapter11 Chapter11.Counting Metric Set Function Filter
open scoped Topology
noncomputable section

variable {m : ℕ} {X : Type} [TopologicalSpace X] [T2Space X] {fine : Fine m X}

/-- Inner points of an embedded ball are inner points of its range. -/
lemma chart_open (fine : Fine m X) (c : Chart m X) {z : Ball m} (hz : ‖z.val‖ < 1) :
    c.carrier ∈ 𝓝 (c.map z) := by
  obtain ⟨d,hd,-⟩ := fine (c.map z) univ univ_mem
  have near : (fun y => c.map (clip y)) ⁻¹' d.carrier ∈ 𝓝 z.val :=
    (c.cont.comp clip_cont).continuousAt.preimage_mem_nhds (by
      change _ ∈ 𝓝 (c.map (clip z.val)); rwa [clip_fixed])
  obtain ⟨r,r0,hr⟩ := Metric.mem_nhds_iff.mp
    (inter_mem near (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hz)))
  let s := r/2
  have s0 : 0 < s := half_pos r0
  have inr (y : Ball m) : z.val + s • y.val ∈ ball z.val r := by
    rw [mem_ball_iff_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg s0.le]
    have := mem_closedBall_zero_iff.mp y.2
    have : s * ‖y.val‖ ≤ s := mul_le_of_le_one_right s0.le this
    exact this.trans_lt (half_lt_self r0)
  have inb (y : Ball m) : z.val + s • y.val ∈ closedBall 0 1 := ball_subset_closedBall (hr (inr y)).2
  let j (y : Ball m) : Ball m := ⟨z.val + s • y.val,inb y⟩
  have cj : Continuous j := Continuous.subtype_mk (by fun_prop) _
  have ij : Injective j := fun a b e => Subtype.ext
    (smul_right_injective _ s0.ne' (add_left_cancel (congrArg Subtype.val e)))
  have sub : range (c.map ∘ j) ⊆ d.carrier := by
    rintro _ ⟨y,rfl⟩
    have h : z.val + s • y.val ∈ (fun y => c.map (clip y)) ⁻¹' d.carrier := (hr (inr y)).1
    change c.map (clip (j y).val) ∈ d.carrier at h
    rwa [clip_fixed] at h
  obtain ⟨f,cf,jf,ef⟩ := factor d.cont d.inj (c.cont.comp cj) (c.inj.comp ij) sub
  let o : Ball m := clip 0
  have jo : j o = z := Subtype.ext (by
    change z.val + s • (clip (0 : Space m)).val = z.val
    rw [centre,smul_zero,add_zero])
  have big := covers_near (continuous_subtype_val.comp cf) (Subtype.val_injective.comp jf)
    (z := o) (by rw [centre,norm_zero]; exact one_pos)
  have small : range f ∈ 𝓝 (f o) := by
    refine mem_of_superset (continuous_subtype_val.continuousAt.preimage_mem_nhds big) ?_
    rintro y ⟨w,hw⟩
    exact ⟨w,Subtype.ext hw⟩
  rw [(d.cont.isClosedEmbedding d.inj).isInducing.nhds_eq_comap] at small
  obtain ⟨O,hO,sO⟩ := small
  rw [← ef o,comp_apply,jo] at hO
  filter_upwards [hO,hd] with x xO ⟨y,hy⟩
  obtain ⟨w,hw⟩ := sO (show d.map y ∈ O from hy ▸ xO)
  exact ⟨j w,(ef w).trans ((congrArg d.map hw).trans hy)⟩

variable {g : Space m → Oriented fine}

/-- The chart `c` is the disc of radius `δ` around `w`, moved by `g`. -/
def Reads (g : Space m → Oriented fine) (w : Space m) (δ : ℝ) (c : Chart m X) : Prop :=
  0 < δ ∧ ∀ z : Ball m, c.map z = below (g (w + δ • z.val))

lemma reads_exist (cg : Continuous g) (ig : ∀ w, ∃ U ∈ 𝓝 w, InjOn g U) (w : Space m) :
    ∃ δ c, Reads g w δ c := by
  obtain ⟨U,hU,iU⟩ := ig w
  obtain ⟨V,oV,hV,iV⟩ := (cover fine).isLocalHomeomorph.isLocallyInjective (g w)
  obtain ⟨r,r0,hr⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem hU (cg.continuousAt.preimage_mem_nhds (oV.mem_nhds hV)))
  have inr (y : Ball m) : w + r • y.val ∈ closedBall w r := by
    rw [mem_closedBall_iff_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg r0.le]
    exact mul_le_of_le_one_right r0.le (mem_closedBall_zero_iff.mp y.2)
  refine ⟨r,⟨fun z => below (g (w + r • z.val)),(cover fine).continuous.comp (cg.comp (by fun_prop)),
    fun a b e => Subtype.ext (smul_right_injective _ r0.ne' (add_left_cancel (a := w) ?_))⟩,r0,
    fun _ => rfl⟩
  exact iU (hr (inr a)).1 (hr (inr b)).1 (iV (hr (inr a)).2 (hr (inr b)).2 e)

/-- The disc of radius `ε` around `v` inside the disc of radius `δ` around `w`. -/
def sink {w v : Space m} {δ ε : ℝ} (d : 0 < δ) (e : 0 < ε) (h : ‖v-w‖ + ε ≤ δ) (z : Ball m) : Ball m :=
  ⟨δ⁻¹ • (v-w) + (ε/δ) • z.val,by
    have := mem_closedBall_zero_iff.mp z.2
    refine mem_closedBall_zero_iff.mpr ((norm_add_le _ _).trans ?_)
    rw [norm_smul,norm_smul,Real.norm_of_nonneg (inv_pos.mpr d).le,Real.norm_of_nonneg (by positivity)]
    calc δ⁻¹ * ‖v-w‖ + ε/δ * ‖z.val‖ ≤ δ⁻¹ * ‖v-w‖ + ε/δ * 1 := by gcongr
      _ = (‖v-w‖ + ε)/δ := by field_simp
      _ ≤ 1 := (div_le_one d).mpr h⟩

lemma sink_cont {w v : Space m} {δ ε : ℝ} (d : 0 < δ) (e : 0 < ε) (h : ‖v-w‖ + ε ≤ δ) :
    Continuous (sink d e h) := Continuous.subtype_mk (by fun_prop) _

lemma sink_inj {w v : Space m} {δ ε : ℝ} (d : 0 < δ) (e : 0 < ε) (h : ‖v-w‖ + ε ≤ δ) :
    Injective (sink d e h) := fun _ _ k => Subtype.ext
  (smul_right_injective _ (div_pos e d).ne' (add_left_cancel (congrArg Subtype.val k)))

lemma sink_place {w v : Space m} {δ ε : ℝ} (d : 0 < δ) (e : 0 < ε) (h : ‖v-w‖ + ε ≤ δ) (z : Ball m) :
    w + δ • (sink d e h z).val = v + ε • z.val := by
  change w + δ • (δ⁻¹ • (v-w) + (ε/δ) • z.val) = _
  rw [smul_add,smul_smul,smul_smul,mul_inv_cancel₀ d.ne',mul_div_cancel₀ _ d.ne',one_smul]
  abel

lemma reads_shrink {w v : Space m} {δ ε : ℝ} {c : Chart m X} (h : Reads g w δ c) (e : 0 < ε)
    (k : ‖v-w‖ + ε ≤ δ) : ∃ d, Reads g v ε d := by
  refine ⟨⟨c.map ∘ sink h.1 e k,c.cont.comp (sink_cont ..),c.inj.comp (sink_inj ..)⟩,e,fun z => ?_⟩
  change c.map (sink h.1 e k z) = _
  rw [h.2,sink_place]

lemma reads_near {w v : Space m} {δ : ℝ} {c : Chart m X} (h : Reads g w δ c) (k : ‖v-w‖ < δ) :
    c.carrier ∈ 𝓝 (below (g v)) := by
  have small : ‖δ⁻¹ • (v-w)‖ < 1 := by
    rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr h.1).le,inv_mul_lt_one₀ h.1]; exact k
  have := chart_open fine c (z := ⟨δ⁻¹ • (v-w),mem_closedBall_zero_iff.mpr small.le⟩) small
  rwa [h.2,smul_smul,mul_inv_cancel₀ h.1.ne',one_smul,add_sub_cancel] at this

lemma reads_sign {w v : Space m} {δ ε : ℝ} {c d : Chart m X} (h : Reads g w δ c)
    (k : Reads g v ε d) (le : ‖v-w‖ + ε ≤ δ) : sign (g v) d = sign (g v) c := by
  have e (z) : d.map z = c.map (sink h.1 k.1 le z) := by rw [h.2,sink_place,k.2]
  have sub : d.carrier ⊆ c.carrier := by rintro _ ⟨z,rfl⟩; exact ⟨_,(e z).symm⟩
  have nd := reads_near k (v := v) (by rw [sub_self,norm_zero]; exact k.1)
  rw [sign_shift _ (mem_of_superset nd sub) nd,shift_sub fine nd sub]
  have : side c.map d.map = 1 := by
    apply Units.ext
    rw [side_eq c.inj (sink_cont ..) (sink_inj ..) e]
    exact turn_shift _ (div_pos k.1 h.1)
  rw [this,one_mul]

lemma reads_same {w : Space m} {δ ε : ℝ} {c d : Chart m X} (h : Reads g w δ c)
    (k : Reads g w ε d) : sign (g w) d = sign (g w) c := by
  rcases le_total ε δ with le | le
  · exact reads_sign h k (by rwa [sub_self,norm_zero,zero_add])
  · exact (reads_sign k h (by rwa [sub_self,norm_zero,zero_add])).symm

/-- No locally injective map of space to the local orientations is invariant under a motion which
reverses orientation. -/
theorem no_mirror (cg : Continuous g) (ig : ∀ w, ∃ U ∈ 𝓝 w, InjOn g U) {T : Space m → Space m}
    (hT : ∀ w (δ : ℝ) (z : Ball m), T (w + δ • z.val) = T w + δ • (flip z).val)
    (sym : ∀ w, g (T w) = g w) : False := by
  choose δ c h using reads_exist cg ig
  let σ (w : Space m) := sign (g w) (c w)
  have cσ : Continuous σ := by
    refine continuous_iff_continuousAt.mpr fun w => ?_
    refine (continuousAt_const (y := σ w)).congr ?_
    have half := half_pos (h w).1
    have near : ∀ᶠ v in 𝓝 w, ‖v-w‖ < δ w/2 := by
      filter_upwards [ball_mem_nhds w half] with v hv
      rwa [← mem_ball_iff_norm]
    filter_upwards [near,cg.continuousAt.eventually (sign_near (g w)
      (reads_near (h w) (v := w) (by rw [sub_self,norm_zero]; exact (h w).1)))] with v hv sv
    obtain ⟨d,hd⟩ := reads_shrink (v := v) (h w) half (by linarith)
    exact (reads_same hd (h v) |>.trans (reads_sign (h w) hd (by linarith)) |>.trans sv).symm
  have const : σ (T 0) = σ 0 := PreconnectedSpace.constant inferInstance cσ
  have r := h 0
  let d : Chart m X := ⟨(c 0).map ∘ flip,(c 0).cont.comp flip_cont,(c 0).inj.comp flip_inj⟩
  have rd : Reads g (T 0) (δ 0) d := ⟨r.1,fun z => by
    change (c 0).map (flip z) = _
    rw [r.2,← sym,hT,flip_flip]⟩
  have sub : d.carrier ⊆ (c 0).carrier := by
    rintro _ ⟨z,rfl⟩; exact ⟨flip z,rfl⟩
  have nd := reads_near rd (v := T 0) (by rw [sub_self,norm_zero]; exact rd.1)
  rw [sym] at nd
  have one : side (c 0).map d.map = -1 := by
    apply Units.ext
    exact (side_eq (h := d.map) (c 0).inj flip_cont flip_inj fun _ => rfl).trans turn_flip
  have two : sign (g 0) d = -sign (g 0) (c 0) := by
    rw [sign_shift _ (mem_of_superset nd sub) nd,shift_sub fine nd sub,one,neg_one_mul]
  have three : σ (T 0) = sign (g 0) d := by
    have := reads_same rd (h (T 0))
    rw [sym] at this
    change sign (g (T 0)) _ = _
    rw [sym]; exact this
  have units (v : ℤˣ) : -v ≠ v := by revert v; decide
  exact units _ ((three.trans two).symm.trans const)

end
end Kinsey.TopologyOfSurfaces.Chapter07.Signs
