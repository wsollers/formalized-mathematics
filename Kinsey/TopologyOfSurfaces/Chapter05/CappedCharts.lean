import Kinsey.TopologyOfSurfaces.Chapter04.ArbitrarySums
import Kinsey.TopologyOfSurfaces.Chapter05.Genus
import Kinsey.TopologyOfSurfaces.Chapter10.HalfBall

/-!
Half-disc neighbourhoods at the boundary circles of a surface, and the proof that
filling the circles with discs leaves a surface without boundary.
-/

namespace Kinsey.TopologyOfSurfaces.Chapter05
open Set Function Topology Metric
open Chapter04
noncomputable section

/-- An injective continuous function on an open interval is an open map there. -/
lemma line_open {ρ : ℝ → ℝ} {J : Set ℝ} (cont : ContinuousOn ρ J) (inj : InjOn ρ J)
    {V : Set ℝ} (oV : IsOpen V) (sub : V ⊆ J) : IsOpen (ρ '' V) := by
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨d,d0,hd⟩ := Metric.isOpen_iff.mp oV x hx
  have s : Icc (x-d/2) (x+d/2) ⊆ V := fun y hy => hd (by
    rw [mem_ball,Real.dist_eq,abs_lt]; constructor <;> linarith [hy.1,hy.2])
  have le : x-d/2 ≤ x+d/2 := by linarith
  have c := cont.mono (s.trans sub)
  have l : x-d/2 ∈ Icc (x-d/2) (x+d/2) := left_mem_Icc.mpr le
  have r : x+d/2 ∈ Icc (x-d/2) (x+d/2) := right_mem_Icc.mpr le
  have m : x ∈ Icc (x-d/2) (x+d/2) := ⟨by linarith,by linarith⟩
  rcases c.strictMonoOn_of_injOn_Icc' le (inj.mono (s.trans sub)) with h | h
  · exact Filter.mem_of_superset (Icc_mem_nhds (h l m (by linarith)) (h m r (by linarith)))
      ((intermediate_value_Icc le c).trans (image_mono s))
  · exact Filter.mem_of_superset (Icc_mem_nhds (h m r (by linarith)) (h l m (by linarith)))
      ((intermediate_value_Icc' le c).trans (image_mono s))

/-- The open half-disc of radius `r` with its straight side. -/
abbrev Upper (r : ℝ) := ↥{z : ℂ | ‖z‖ < r ∧ 0 ≤ z.im}

def upperHalf (r : ℝ) : Upper r ≃ₜ half 1 r :=
  let Φ := Complex.orthonormalBasisOneI.repr
  have p1 (w : ℂ) : (Φ w) (Fin.last 1) = w.im := by
    change (Φ w) 1 = _
    simp [Φ,Complex.orthonormalBasisOneI_repr_apply]
  have inv (p : Chapter02.Point 2) : (Φ.symm p).im = p (Fin.last 1) := by
    rw [← p1,Φ.apply_symm_apply]
  { toFun := fun w => ⟨Φ w.val,by rw [Φ.norm_map]; exact w.property.1,by
      rw [p1]; exact w.property.2⟩
    invFun := fun p => ⟨Φ.symm p.val,by rw [Φ.symm.norm_map]; exact p.property.1,by
      rw [inv]; exact p.property.2⟩
    left_inv := fun w => Subtype.ext (Φ.symm_apply_apply _)
    right_inv := fun p => Subtype.ext (Φ.apply_symm_apply _)
    continuous_toFun := (Φ.continuous.comp continuous_subtype_val).subtype_mk _
    continuous_invFun := (Φ.symm.continuous.comp continuous_subtype_val).subtype_mk _ }

section Charts
variable {X : Type} [TopologicalSpace X]

lemma boundary_chart {x : X} (h : BoundaryPoint 1 x) :
    ∃ r > 0, ∃ G : Upper r → X, IsOpenEmbedding G ∧ ∃ z, z.val = 0 ∧ G z = x := by
  obtain ⟨r,r0,U,oU,hx,e,he⟩ := h
  refine ⟨r,r0,Subtype.val ∘ e.symm ∘ upperHalf r,oU.isOpenEmbedding_subtypeVal.comp
    (e.symm.isOpenEmbedding.comp (upperHalf r).isOpenEmbedding),(upperHalf r).symm (e ⟨x,hx⟩),?_,?_⟩
  · change Complex.orthonormalBasisOneI.repr.symm (e ⟨x,hx⟩).val = 0
    rw [he,map_zero]
  · simp

lemma upper_round {r : ℝ} {G : Upper r → X} (hG : IsOpenEmbedding G) (z : Upper r)
    (h : 0 < z.val.im) : RoundAt 2 (G z) := by
  have hO : IsOpen {w : ℂ | ‖w‖ < r ∧ 0 < w.im} := (isOpen_lt continuous_norm continuous_const).inter
    (isOpen_lt continuous_const Complex.continuous_im)
  refine round_push hG (round_pull (T := {w : ℂ | ‖w‖ < r ∧ 0 ≤ w.im}) hO (fun w hw => ⟨hw.1,hw.2.le⟩) z
    ⟨z.property.1,h⟩ ?_)
  exact round_push (f := Subtype.val) isOpen_univ.isOpenEmbedding_subtypeVal
    (round_plane isOpen_univ (⟨z.val,trivial⟩ : (univ : Set ℂ)))

/-- A point with a half-disc neighbourhood is an interior point or sits on the straight side of one. -/
lemma round_or_boundary (h : definition_4_6 1 X) (x : X) : RoundAt 2 x ∨ BoundaryPoint 1 x := by
  rcases h x with h | ⟨r,r0,U,oU,hx,⟨e⟩⟩
  · exact .inl h
  let G : Upper r → X := Subtype.val ∘ e.symm ∘ upperHalf r
  have hG : IsOpenEmbedding G := oU.isOpenEmbedding_subtypeVal.comp
    (e.symm.isOpenEmbedding.comp (upperHalf r).isOpenEmbedding)
  let q : Upper r := (upperHalf r).symm (e ⟨x,hx⟩)
  have hq : G q = x := by simp [G,q]
  rcases q.property.2.eq_or_lt with k | k
  swap
  · exact .inl (hq ▸ upper_round hG q k)
  let s := r-‖q.val‖
  have s0 : 0 < s := sub_pos.mpr q.property.1
  have inn {p : ℂ} (hp : ‖p‖ < s) : ‖q.val+p‖ < r :=
    (norm_add_le _ _).trans_lt (by simp only [s] at hp; linarith)
  let W : Set (Upper r) := {w | ‖w.val-q.val‖ < s}
  have oW : IsOpen W := isOpen_lt (by fun_prop) continuous_const
  let f : W ≃ₜ Upper s := {
    toFun := fun w => ⟨w.val.val-q.val,w.property,by
      rw [Complex.sub_im,← k,sub_zero]; exact w.val.property.2⟩
    invFun := fun p => ⟨⟨q.val+p.val,inn p.property.1,by
      rw [Complex.add_im,← k,zero_add]; exact p.property.2⟩,by
      change ‖q.val+p.val-q.val‖ < s
      rw [add_sub_cancel_left]; exact p.property.1⟩
    left_inv := fun w => Subtype.ext (Subtype.ext (add_sub_cancel _ _))
    right_inv := fun p => Subtype.ext (add_sub_cancel_left _ _)
    continuous_toFun := ((continuous_subtype_val.comp continuous_subtype_val).sub
      continuous_const).subtype_mk _
    continuous_invFun := by
      refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
      exact continuous_const.add continuous_subtype_val }
  have qW : q ∈ W := by
    change ‖q.val-q.val‖ < s
    rw [sub_self,norm_zero]; exact s0
  let j := hG.isEmbedding.homeomorphImage W
  refine .inr ⟨s,s0,G '' W,hG.isOpenMap W oW,⟨q,qW,hq⟩,(j.symm.trans f).trans (upperHalf s),?_⟩
  have : j.symm ⟨x,⟨q,qW,hq⟩⟩ = ⟨q,qW⟩ := by
    rw [Homeomorph.symm_apply_eq]; exact Subtype.ext hq.symm
  change Complex.orthonormalBasisOneI.repr (f (j.symm _)).val = 0
  rw [this]
  change Complex.orthonormalBasisOneI.repr (q.val-q.val) = 0
  rw [sub_self,map_zero]

/-- An arc in the boundary has a half-disc neighbourhood whose straight side is the arc. -/
lemma boundary_hem {c : ℝ → X} (cc : Continuous c) {ε : ℝ} (e0 : 0 < ε)
    (ci : InjOn c (Ioo (-ε) ε)) (bd : ∀ t, BoundaryPoint 1 (c t)) :
    ∃ δ > 0, ∃ α, Hem c {x | BoundaryPoint 1 x} δ α := by
  classical
  obtain ⟨r,r0,G,hG,z,z0,hz⟩ := boundary_chart (bd 0)
  obtain ⟨η,h0,hη⟩ := Metric.isOpen_iff.mp (hG.isOpen_range.preimage cc) 0 ⟨z,hz⟩
  let k : ℝ → Upper r := fun t => if m : c t ∈ range G then m.choose else z
  have Gk {t : ℝ} (ht : |t| < η) : G (k t) = c t := by
    have m : c t ∈ range G := hη (by rwa [mem_ball,Real.dist_eq,sub_zero])
    simp only [k,dif_pos m]; exact m.choose_spec
  have im (w : Upper r) (h : BoundaryPoint 1 (G w)) : w.val.im = 0 :=
    (w.property.2.eq_or_lt.resolve_right fun l =>
      Chapter10.boundary_not_round h (upper_round hG w l)).symm
  have ik {t : ℝ} (ht : |t| < η) : (k t).val.im = 0 := im _ (by rw [Gk ht]; exact bd t)
  let ρ : ℝ → ℝ := fun t => (k t).val.re
  have vk {t : ℝ} (ht : |t| < η) : (k t).val = ρ t := Complex.ext rfl (ik ht)
  have cρ : ContinuousOn ρ {t | |t| < η} := by
    have : ContinuousOn k {t | |t| < η} := hG.isInducing.continuousOn_iff.mpr
      (cc.continuousOn.congr fun t ht => Gk ht)
    exact (Complex.continuous_re.comp continuous_subtype_val).comp_continuousOn this
  have oη : IsOpen {t : ℝ | |t| < η} := isOpen_lt continuous_abs continuous_const
  have ρ0 : ρ 0 = 0 := by
    have : k 0 = z := hG.injective ((Gk (by simpa using h0)).trans hz.symm)
    simp only [ρ,this,z0]; rfl
  obtain ⟨θ,t0,hθ⟩ := Metric.continuousAt_iff.mp
    (cρ.continuousAt (oη.mem_nhds (show |(0:ℝ)| < η by simpa using h0))) (r/2) (half_pos r0)
  let δ := min (min ε η) (min θ (r/2))
  have d0 : 0 < δ := lt_min (lt_min e0 h0) (lt_min t0 (half_pos r0))
  have dε {t : ℝ} (h : |t| < δ) : t ∈ Ioo (-ε) ε :=
    abs_lt.mp (h.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
  have dη {t : ℝ} (h : |t| < δ) : |t| < η :=
    h.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have dr {t : ℝ} (h : |t| < δ) : |t| < r/2 :=
    h.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have small {t : ℝ} (h : |t| < δ) : |ρ t| < r/2 := by
    have := hθ (x := t) (by
      rw [Real.dist_eq,sub_zero]
      exact h.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
    rwa [ρ0,Real.dist_eq,sub_zero] at this
  have iρ : InjOn ρ {t | |t| < δ} := fun t ht s hs e => ci (dε ht) (dε hs) (by
    rw [← Gk (dη ht),← Gk (dη hs)]
    exact congrArg G (Subtype.ext (by rw [vk (dη ht),vk (dη hs),e])))
  have cρ : ContinuousOn ρ {t | |t| < δ} := cρ.mono fun t ht => dη ht
  let E : ℂ → ℂ := fun w => ⟨ρ w.re,w.im⟩
  have En {w : ℂ} (hw : w ∈ box δ) : ‖E w‖ < r :=
    (Complex.norm_le_abs_re_add_abs_im _).trans_lt (by linarith [small hw.1,dr hw.2])
  have opens : ∀ V : Set ℂ, IsOpen V → V ⊆ box δ → IsOpen (E '' V) := by
    intro V oV sV
    refine isOpen_iff_mem_nhds.mpr ?_
    rintro _ ⟨w,hw,rfl⟩
    obtain ⟨d,d1,hd⟩ := Metric.isOpen_iff.mp oV w hw
    have near {x y : ℝ} (hx : |x-w.re| < d/2) (hy : |y-w.im| < d/2) : (⟨x,y⟩ : ℂ) ∈ V := hd (by
      rw [mem_ball,Complex.dist_eq]
      exact (Complex.norm_le_abs_re_add_abs_im _).trans_lt (by
        change |x-w.re|+|y-w.im| < d; linarith))
    let J : Set ℝ := {x | |x-w.re| < d/2}
    have oJ : IsOpen J := isOpen_lt (by fun_prop) continuous_const
    have h0 : |w.im-w.im| < d/2 := by rw [sub_self,abs_zero]; exact half_pos d1
    have h1 : |w.re-w.re| < d/2 := by rw [sub_self,abs_zero]; exact half_pos d1
    have oρ := line_open cρ iρ oJ fun x hx => (sV (near hx h0)).1
    have oK : IsOpen {y : ℝ | |y-w.im| < d/2} := isOpen_lt (by fun_prop) continuous_const
    refine Filter.mem_of_superset (((oρ.preimage Complex.continuous_re).inter
      (oK.preimage Complex.continuous_im)).mem_nhds ⟨⟨w.re,h1,rfl⟩,h0⟩) ?_
    rintro v ⟨⟨x,hx,ex⟩,hy⟩
    exact ⟨⟨x,v.im⟩,near hx hy,Complex.ext ex rfl⟩
  obtain ⟨α,hα⟩ := hem_of_box (S := {z : ℂ | ‖z‖ < r ∧ 0 ≤ z.im}) (c := k)
    (rims := {w | w.val.im = 0}) (δ := δ) (E := E) (by
      have e : E = fun w => ((ρ w.re : ℝ) : ℂ)+((w.im : ℝ) : ℂ)*Complex.I :=
        funext fun w => (Complex.re_add_im (E w)).symm
      rw [e]
      exact (Complex.continuous_ofReal.comp_continuousOn
        (cρ.comp Complex.continuous_re.continuousOn fun w hw => hw.1)).add
          (by fun_prop)) (fun v hv w hw e => Complex.ext (iρ hv.1 hw.1
        (show (E v).re = (E w).re from congrArg Complex.re e))
        (show (E v).im = (E w).im from congrArg Complex.im e)) opens
      (fun w hw => ⟨fun h => h.2,fun h => ⟨En hw,h⟩⟩)
      (fun w hw h => (show E w = ((ρ w.re : ℝ) : ℂ) from Complex.ext rfl h).trans (vk (dη hw.1)).symm)
      (fun w hw h y hy e => h.ne' ((show (E w).im = y.val.im from congrArg Complex.im e).trans hy))
  refine ⟨δ,d0,G ∘ α,?_⟩
  have := hα.push hG (more := {x | BoundaryPoint 1 x}) fun y hy => im y hy
  exact { this with flat := fun w hw h => (this.flat w hw h).trans (Gk (dη hw.1)) }

lemma exp_near (u : Circle) : InjOn (fun t : ℝ => u*Circle.exp t) (Ioo (-1) 1) := by
  intro s hs t ht e
  have b {t : ℝ} (ht : t ∈ Ioo (-1:ℝ) 1) : (t : ℂ) ∈ box 1 :=
    ⟨by rw [Complex.ofReal_re]; exact abs_lt.mpr ht,by simp⟩
  have := around_inj u le_rfl (b hs) (b ht) (by
    rw [around_flat u (Complex.ofReal_im s),around_flat u (Complex.ofReal_im t)]
    exact congrArg (fun z : Circle => (z : ℂ)) e)
  exact Complex.ofReal_injective this

/-- Filling every boundary circle with a disc gives a surface without boundary
(p. 108, PDF 114). -/
theorem capped_surface [T2Space X] (h : definition_4_6 1 X) {k : ℕ} (b : BoundaryParam X k) :
    Surface (definition_5_16 b) := by
  let D := Chapter01.Disc
  let a : Fin k × Circle → X ⊕ (Fin k × D) := fun z => .inl (b.rim z)
  let d : Fin k × Circle → X ⊕ (Fin k × D) := fun z => .inr (z.1,Chapter01.rim z.2)
  have ca : Continuous a := continuous_inl.comp b.embedding.continuous
  have cd : Continuous d := continuous_inr.comp
    (continuous_fst.prodMk (Chapter01.rim_continuous.comp continuous_snd))
  have s : Sewn a d (fun y => (Quotient.mk _ y : Sew a d)) :=
    sewn ca cd (fun x y e => b.embedding.injective (Sum.inl_injective e))
      (fun x y e => by
        have := Sum.inr_injective e
        exact Prod.ext (Prod.mk.inj this).1 (rim_inj' (Prod.mk.inj this).2))
      (fun _ _ e => Sum.inl_ne_inr e)
  have bd (z) : BoundaryPoint 1 (b.rim z) := b.cover.le ⟨z,rfl⟩
  refine s.surface (fun z t => (z.1,z.2*Circle.exp t)) (fun z => by simp) ?_ ?_ ?_
  · rintro ⟨i,u⟩
    obtain ⟨δ,d0,α,hα⟩ := boundary_hem (c := fun t => b.rim (i,u*Circle.exp t))
      (b.embedding.continuous.comp (continuous_const.prodMk
        (continuous_const.mul Circle.exp.continuous))) one_pos
      (fun s hs t ht e => exp_near u hs ht (congrArg Prod.snd (b.embedding.injective e)))
      fun t => bd _
    refine ⟨δ,d0,_,hα.push IsOpenEmbedding.inl fun y hy => ?_⟩
    rcases hy with ⟨z,hz⟩ | ⟨z,hz⟩
    · obtain rfl := Sum.inl_injective hz
      exact bd z
    · exact absurd hz.symm Sum.inl_ne_inr
  · rintro ⟨i,u⟩
    obtain ⟨δ,d0,α,hα⟩ := hem_inside u
    have hj : IsOpenEmbedding fun z : D => (i,z) :=
      ⟨(isEmbedding_prodMkRight i),by
        have : range (fun z : D => (i,z)) = Prod.fst ⁻¹' {i} := by
          ext ⟨j,z⟩
          exact ⟨fun ⟨w,e⟩ => (congrArg Prod.fst e).symm,fun e => ⟨z,Prod.ext (Eq.symm e) rfl⟩⟩
        rw [this]
        exact (isOpen_discrete _).preimage continuous_fst⟩
    refine ⟨δ,d0,_,hα.push (IsOpenEmbedding.inr.comp hj) fun y hy => ?_⟩
    rcases hy with ⟨z,hz⟩ | ⟨z,hz⟩
    · exact absurd hz Sum.inl_ne_inr
    · exact ⟨z.2,congrArg Prod.snd (Sum.inr_injective hz)⟩
  · rintro (x | ⟨i,z⟩) hy
    · refine round_push IsOpenEmbedding.inl ((round_or_boundary h x).resolve_right fun k => ?_)
      obtain ⟨z,rfl⟩ := b.cover.ge k
      exact hy (.inl ⟨z,rfl⟩)
    · have lt : ‖z.val‖ < 1 := (mem_closedBall_zero_iff.mp z.property).lt_of_ne fun e => by
        obtain ⟨u,rfl⟩ := rim_of e
        exact hy (.inr ⟨(i,u),rfl⟩)
      have hj : IsOpenEmbedding fun z : D => (i,z) :=
        ⟨(isEmbedding_prodMkRight i),by
          have : range (fun z : D => (i,z)) = Prod.fst ⁻¹' {i} := by
            ext ⟨j,z⟩
            exact ⟨fun ⟨w,e⟩ => (congrArg Prod.fst e).symm,fun e => ⟨z,Prod.ext (Eq.symm e) rfl⟩⟩
          rw [this]
          exact (isOpen_discrete _).preimage continuous_fst⟩
      refine round_push (IsOpenEmbedding.inr.comp hj) (round_pull isOpen_ball ball_subset_closedBall z
        (mem_ball_zero_iff.mpr lt) ?_)
      exact round_push (f := Subtype.val) isOpen_univ.isOpenEmbedding_subtypeVal
        (round_plane isOpen_univ (⟨z.val,trivial⟩ : (univ : Set ℂ)))

end Charts
end
end Kinsey.TopologyOfSurfaces.Chapter05
