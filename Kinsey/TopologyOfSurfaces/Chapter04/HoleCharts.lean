import Kinsey.TopologyOfSurfaces.Chapter04.Homogeneous
import Kinsey.TopologyOfSurfaces.Chapter10.Schoenflies
import Mathlib.Analysis.Convex.GaugeRescale

/-!
Every closed disc in a surface lies in an open plane, where it is the round disc.
Near each point of the rim a small piece of the disc can be straightened in a
chart, so the rim can be pushed inwards there. Finitely many pushes carry the
closed disc into its own interior, which is a plane.
-/

namespace Kinsey.TopologyOfSurfaces.Chapter04
open Set Topology Function Metric Bornology
open Chapter10.Tiling (inside inside_unique loop_of_map schoenflies)
noncomputable section

private abbrev D := Chapter01.Disc

/-- A disc drawn in the plane is the image of the round disc under a homeomorphism of the plane
which agrees with it on the rim. -/
lemma plane_fill {q : D → ℂ} (hq : Continuous q) (hi : Injective q)
    (ho : IsOpen (q '' {z | ‖z.val‖ < 1})) :
    ∃ G : ℂ ≃ₜ ℂ, (∀ z : Circle, G z = q (Chapter01.rim z)) ∧
      G '' ball 0 1 = q '' {z | ‖z.val‖ < 1} := by
  let h : Circle → ℂ := fun z => q (Chapter01.rim z)
  have rc : Continuous Chapter01.rim := by unfold Chapter01.rim; fun_prop
  have ch : Continuous h := hq.comp rc
  have ih : Injective h := fun x y e => Circle.ext (congrArg (fun u : D => u.val) (hi e))
  obtain ⟨G,g,e⟩ := schoenflies ch ih
  refine ⟨G,g,e.trans ?_⟩
  have inner : IsConnected {z : D | ‖z.val‖ < 1} := by
    have c : IsConnected (ball (0:ℂ) 1) := ⟨⟨0,by simp⟩,(convex_ball 0 1).isPreconnected⟩
    have : IsInducing (Subtype.val : D → ℂ) := .subtypeVal
    have k : (Subtype.val : D → ℂ) '' {z | ‖z.val‖ < 1} = ball 0 1 := by
      ext z
      rw [mem_ball_zero_iff]
      exact ⟨fun ⟨w,hw,e⟩ => e ▸ hw,fun hz => ⟨⟨z,mem_closedBall_zero_iff.mpr hz.le⟩,hz,rfl⟩⟩
    refine ⟨⟨⟨0,by simp⟩,by simp⟩,?_⟩
    rw [← this.isPreconnected_image,k]
    exact c.isPreconnected
  have whole : IsCompact (range q) := isCompact_range hq
  have sub : q '' {z | ‖z.val‖ < 1} ⊆ range q := image_subset_range _ _
  refine inside_unique (loop_of_map ch ih) ho (inner.image q hq.continuousOn)
    (whole.isBounded.subset sub) ?_ ?_
  · rintro _ ⟨z,hz,rfl⟩ ⟨u,hu⟩
    have := hi hu
    subst this
    change ‖(u:ℂ)‖ < 1 at hz
    simp at hz
  · rintro y ⟨cy,ny⟩
    rw [ho.interior_eq] at ny
    obtain ⟨z,rfl⟩ := whole.isClosed.closure_subset_iff.mpr sub cy
    have n1 : ‖z.val‖ ≤ 1 := mem_closedBall_zero_iff.mp z.property
    have n2 : ‖z.val‖ = 1 := le_antisymm n1 (not_lt.mp fun k => ny ⟨z,k,rfl⟩)
    exact ⟨⟨z.val,mem_sphere_zero_iff_norm.mpr n2⟩,rfl⟩

variable {X : Type*} [TopologicalSpace X]

lemma Patch.open_core (p : Patch X) {V : Set D} (hV : IsOpen V) (sub : V ⊆ {z | ‖z.val‖ < 1}) :
    IsOpen (p.map '' V) := by
  obtain ⟨O,hO,rfl⟩ := p.embedding.isInducing.isOpen_iff.mp hV
  have : p.map '' (p.map ⁻¹' O) = O ∩ p.core := by
    ext y
    constructor
    · rintro ⟨z,hz,rfl⟩; exact ⟨hz,z,sub hz,rfl⟩
    · rintro ⟨hy,z,-,rfl⟩; exact ⟨z,hy,rfl⟩
  rw [this]
  exact hO.inter p.openCore

lemma Patch.core_sub (p : Patch X) : p.core ⊆ range p.map := image_subset_range _ _

/-- Near a rim point the disc is a round disc in some chart. -/
lemma bite [T2Space X] (p : Patch X) (u : Circle) (r : RoundAt 2 (p.map (Chapter01.rim u))) :
    ∃ F : ℂ → X, IsOpenEmbedding F ∧ ∃ a : ℂ, ‖a‖ = 1 ∧ F a = p.map (Chapter01.rim u) ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ z, ‖z-a‖ < ε →
        (F z ∈ range p.map → ‖z‖ ≤ 1) ∧ (‖z‖ < 1 → F z ∈ p.core) := by
  obtain ⟨c₀,hc₀,y₀,ey⟩ := round_iff.mp r
  let L : ℂ ≃L[ℝ] Chapter02.Point 2 := ContinuousLinearEquiv.ofFinrankEq (by
    simp [Chapter02.Point,Chapter02.p013_l25])
  let c : ℂ → X := c₀ ∘ L
  have hc : IsOpenEmbedding c := hc₀.comp L.toHomeomorph.isOpenEmbedding
  let y := L.symm y₀
  have cy : c y = p.map (Chapter01.rim u) := (congrArg c₀ (L.apply_symm_apply y₀)).trans ey
  have nb : p.map ⁻¹' range c ∈ 𝓝 (Chapter01.rim u) :=
    (hc.isOpen_range.preimage p.embedding.continuous).mem_nhds ⟨y,cy⟩
  obtain ⟨δ,δ0,hδ⟩ := Metric.mem_nhds_iff.mp nb
  let K : Set ℂ := closedBall 0 1 ∩ closedBall (u:ℂ) (δ/2)
  have conv : Convex ℝ K := (convex_closedBall _ _).inter (convex_closedBall _ _)
  have cK : IsClosed K := isClosed_closedBall.inter isClosed_closedBall
  have iK : interior K = ball 0 1 ∩ ball (u:ℂ) (δ/2) := by
    rw [interior_inter,interior_closedBall _ one_ne_zero,interior_closedBall _ (by positivity)]
  have un : ‖(u:ℂ)‖ = 1 := Circle.norm_coe u
  have ne : (interior K).Nonempty := by
    rw [iK]
    have cl : (u:ℂ) ∈ closure (ball (0:ℂ) 1) := by
      rw [closure_ball _ one_ne_zero,mem_closedBall_zero_iff]; exact un.le
    obtain ⟨w,hw,d⟩ := Metric.mem_closure_iff.mp cl (δ/2) (by positivity)
    exact ⟨w,hw,by rwa [mem_ball,dist_comm]⟩
  obtain ⟨k,k1,k2,k3⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall conv ne
    (isBounded_closedBall.subset inter_subset_left)
  rw [cK.closure_eq] at k2
  have back (z : D) : k.symm z.val ∈ K := by
    obtain ⟨w,hw,e⟩ := k2.ge z.property
    rw [← e,k.symm_apply_apply]; exact hw
  let j : D → D := fun z => ⟨k.symm z.val,(back z).1⟩
  have jc : Continuous j := (k.symm.continuous.comp continuous_subtype_val).subtype_mk _
  have ji : Injective j := fun x y e => Subtype.ext (k.symm.injective (congrArg Subtype.val e))
  have inc (z : D) : p.map (j z) ∈ range c := by
    refine hδ ?_
    rw [mem_ball,Subtype.dist_eq]
    have := (back z).2
    rw [mem_closedBall] at this
    exact this.trans_lt (by linarith)
  let ci := hc.toIsEmbedding.toHomeomorph
  let q : D → ℂ := fun z => ci.symm ⟨p.map (j z),inc z⟩
  have cq (z : D) : c (q z) = p.map (j z) := congrArg Subtype.val (ci.apply_symm_apply ⟨_,inc z⟩)
  have qc : Continuous q := ci.symm.continuous.comp ((p.embedding.continuous.comp jc).subtype_mk _)
  have qi : Injective q := fun x y e => ji (p.embedding.injective (by rw [← cq,← cq,e]))
  have jball : j '' {z | ‖z.val‖ < 1} = {z | z.val ∈ interior K} := by
    ext z
    constructor
    · rintro ⟨w,hw,rfl⟩
      obtain ⟨v,hv,e⟩ := k1.ge (mem_ball_zero_iff.mpr hw)
      change k.symm w.val ∈ interior K
      rw [← e,k.symm_apply_apply]; exact hv
    · intro hz
      have b := k1.le (mem_image_of_mem k hz)
      exact ⟨⟨k z.val,ball_subset_closedBall b⟩,mem_ball_zero_iff.mp b,
        Subtype.ext (k.symm_apply_apply _)⟩
  have cimg : c '' (q '' {z | ‖z.val‖ < 1}) = p.map '' {z | z.val ∈ interior K} := by
    rw [← jball,← image_comp,← image_comp]
    exact image_congr fun z _ => cq z
  have inK : {z : D | z.val ∈ interior K} ⊆ {z | ‖z.val‖ < 1} := fun z hz => by
    have h2 : z.val ∈ interior K := hz
    rw [iK] at h2
    exact mem_ball_zero_iff.mp h2.1
  have qo : IsOpen (q '' {z | ‖z.val‖ < 1}) := by
    rw [hc.isOpen_iff_image_isOpen,cimg]
    exact p.open_core (isOpen_interior.preimage continuous_subtype_val) inK
  obtain ⟨G,g1,g2⟩ := plane_fill qc qi qo
  have fr : (u:ℂ) ∈ frontier K := by
    refine ⟨subset_closure ⟨mem_closedBall_zero_iff.mpr un.le,mem_closedBall_self (by positivity)⟩,?_⟩
    rw [iK]
    exact fun h => absurd (mem_ball_zero_iff.mp h.1) (by rw [un]; exact lt_irrefl _)
  have a1 : ‖k u‖ = 1 := mem_sphere_zero_iff_norm.mp (k3.le (mem_image_of_mem k fr))
  let a : Circle := ⟨k u,mem_sphere_zero_iff_norm.mpr a1⟩
  have Fa : c (G (k u)) = p.map (Chapter01.rim u) := by
    have := g1 a
    change G (k u) = _ at this
    rw [this,cq]
    exact congrArg p.map (Subtype.ext (k.symm_apply_apply _))
  have hF : IsOpenEmbedding (c ∘ G) := hc.comp G.isOpenEmbedding
  let R : Set D := {z | δ/2 ≤ dist z.val (u:ℂ)}
  have cR : IsCompact (p.map '' R) := (isClosed_le continuous_const
    (continuous_subtype_val.dist continuous_const)).isCompact.image p.embedding.continuous
  have far : k u ∈ (c ∘ G) ⁻¹' (p.map '' R)ᶜ := by
    rintro ⟨z,hz,e⟩
    have := p.embedding.injective (e.trans Fa)
    subst this
    change δ/2 ≤ dist (u:ℂ) u at hz
    rw [dist_self] at hz
    linarith
  obtain ⟨ε,ε0,hε⟩ := Metric.isOpen_iff.mp (cR.isClosed.isOpen_compl.preimage hF.continuous) _ far
  have ins {z : ℂ} (hz : ‖z‖ < 1) : ∃ w : D, w.val ∈ interior K ∧ p.map w = c (G z) := by
    have : c (G z) ∈ c '' (q '' {z | ‖z.val‖ < 1}) :=
      mem_image_of_mem c (g2.le (mem_image_of_mem G (mem_ball_zero_iff.mpr hz)))
    rw [cimg] at this
    exact this
  refine ⟨c ∘ G,hF,k u,a1,Fa,ε,ε0,fun z hz => ⟨?_,fun h => ?_⟩⟩
  · rintro ⟨w,hw⟩
    have near : w ∉ R := fun hR => hε (mem_ball_iff_norm.mpr hz) ⟨w,hR,hw⟩
    have wK : w.val ∈ K := ⟨w.property,mem_closedBall.mpr (not_le.mp near).le⟩
    have b := k2.le (mem_image_of_mem k wK)
    let v : D := ⟨k w.val,b⟩
    have qv : q v = G z := hc.injective (by
      rw [cq]
      exact (congrArg p.map (Subtype.ext (k.symm_apply_apply _))).trans hw)
    rcases (mem_closedBall_zero_iff.mp b).lt_or_eq with l | e
    · obtain ⟨z',hz',e⟩ := g2.ge (mem_image_of_mem q (show v ∈ {z : D | ‖z.val‖ < 1} from l))
      have := G.injective (e.trans qv)
      subst this
      exact (mem_ball_zero_iff.mp hz').le
    · have := g1 ⟨k w.val,mem_sphere_zero_iff_norm.mpr e⟩
      have := G.injective (this.trans qv)
      rw [← this]
      exact e.le
  · obtain ⟨w,hw,e⟩ := ins h
    exact ⟨w,inK hw,e⟩

/-- Push the points near `a` in the direction of `v`. -/
lemma shove {v : ℂ} (hv : ‖v‖ < 1) (a : ℂ) (r : ℝ) :
    ∃ h : ℂ ≃ₜ ℂ, ∀ z, h z = z+max 0 (r-‖z-a‖) • v := by
  have approx : ApproximatesLinearOn (fun z => z+max 0 (r-‖z-a‖) • v)
      ((ContinuousLinearEquiv.refl ℝ ℂ : ℂ ≃L[ℝ] ℂ) : ℂ →L[ℝ] ℂ) univ ‖v‖₊ := by
    intro x _ y _
    change ‖(x+max 0 (r-‖x-a‖) • v)-(y+max 0 (r-‖y-a‖) • v)-(x-y)‖ ≤ _
    rw [show (x+max 0 (r-‖x-a‖) • v)-(y+max 0 (r-‖y-a‖) • v)-(x-y) =
      (max 0 (r-‖x-a‖)-max 0 (r-‖y-a‖)) • v by rw [sub_smul]; abel,norm_smul,mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have := abs_max_sub_max_le_abs (r-‖x-a‖) (r-‖y-a‖) 0
    rw [max_comm 0,max_comm 0,Real.norm_eq_abs]
    refine this.trans ?_
    rw [show r-‖x-a‖-(r-‖y-a‖) = ‖y-a‖-‖x-a‖ by ring,abs_sub_comm]
    refine (abs_norm_sub_norm_le _ _).trans ?_
    rw [sub_sub_sub_cancel_right]
  have small : Subsingleton ℂ ∨
      ‖v‖₊ < ‖((ContinuousLinearEquiv.refl ℝ ℂ).symm : ℂ →L[ℝ] ℂ)‖₊⁻¹ := by
    right
    have : ‖((ContinuousLinearEquiv.refl ℝ ℂ).symm : ℂ →L[ℝ] ℂ)‖₊ = 1 :=
      NNReal.eq (ContinuousLinearMap.norm_id (𝕜 := ℝ) (E := ℂ))
    rw [this,inv_one]
    exact_mod_cast hv
  exact ⟨approx.toHomeomorph _ small,fun z => rfl⟩

/-- The extension of a homeomorphism of a chart moves only points of the chart. -/
lemma spread_fixing [T2Space X] {f : ℂ → X} (hf : IsOpenEmbedding f) (g : ℂ ≃ₜ ℂ) {K : Set ℂ}
    (cK : IsCompact K) (fix : ∀ z ∉ K, g z = z) :
    ∃ h : X ≃ₜ X, (∀ z, h (f z) = f (g z)) ∧ ∀ y, (¬ ∃ z, f z = y) → h y = y := by
  have back : ∀ z ∉ K, g.symm z = z := fun z hz => by rw [g.symm_apply_eq,fix z hz]
  have inv {a b : ℂ → ℂ} (ab : ∀ z, b (a z) = z) (x : X) : spread f b (spread f a x) = x := by
    by_cases h : ∃ z, f z = x
    · obtain ⟨z,rfl⟩ := h
      rw [spread_at hf.injective,spread_at hf.injective,ab]
    · rw [spread_off a h,spread_off b h]
  exact ⟨{
    toFun := spread f g
    invFun := spread f g.symm
    left_inv := inv g.symm_apply_apply
    right_inv := inv g.apply_symm_apply
    continuous_toFun := spread_continuous hf g.continuous cK fix
    continuous_invFun := spread_continuous hf g.symm.continuous cK back },
    spread_at hf.injective g,fun y h => spread_off g h⟩

/-- A homeomorphism of the space which moves points of the disc only into its interior. -/
def Inward (p : Patch X) (g : X ≃ₜ X) : Prop :=
  (∀ y ∈ range p.map, g y = y ∨ g y ∈ p.core) ∧ ∀ y ∈ p.core, g y ∈ p.core

lemma push_in [T2Space X] (p : Patch X) (u : Circle) (r : RoundAt 2 (p.map (Chapter01.rim u))) :
    ∃ g : X ≃ₜ X, Inward p g ∧ g (p.map (Chapter01.rim u)) ∈ p.core := by
  obtain ⟨F,hF,a,a1,Fa,ε,ε0,near⟩ := bite p u r
  let η := min ε (1/2)
  have η0 : 0 < η := lt_min ε0 one_half_pos
  obtain ⟨g₀,g1⟩ := shove (v := -(a/2)) (by rw [norm_neg,norm_div,a1]; norm_num) a η
  have g0 (z : ℂ) (h : η ≤ ‖z-a‖) : g₀ z = z := by
    rw [g1,max_eq_left (by linarith),zero_smul,add_zero]
  have gs {z : ℂ} (h : ‖z-a‖ < η) : g₀ z = z-((η-‖z-a‖)/2 : ℝ)*a := by
    rw [g1,max_eq_right (by linarith),Complex.real_smul]
    push_cast; ring
  have gf (z : ℂ) (h : ‖z-a‖ < η) : ‖g₀ z-a‖ < η := by
    rw [gs h,show z-((η-‖z-a‖)/2 : ℝ)*a-a = (z-a)-((η-‖z-a‖)/2 : ℝ)*a by ring]
    refine (norm_sub_le _ _).trans_lt ?_
    rw [norm_mul,a1,Complex.norm_real,Real.norm_of_nonneg (by linarith)]
    linarith
  have small {z : ℂ} (h : ‖z-a‖ < η) (hz : ‖z‖ ≤ 1) : ‖g₀ z‖ < 1 := by
    have e2 : η ≤ 1/2 := min_le_right _ _
    have n0 := norm_nonneg (z-a)
    set t := (η-‖z-a‖)/2 with ht
    rw [gs h,show z-(t:ℂ)*a = ((1-t : ℝ):ℂ)*z+(t:ℂ)*(z-a) by push_cast; ring]
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg (by linarith),
      Real.norm_of_nonneg (by linarith)]
    have t0 : 0 < t := by linarith
    have t1 : 0 < 1-t := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hz t1.le,mul_lt_mul_of_pos_left (h.trans_le e2) t0]
  obtain ⟨g,hg,fix⟩ := spread_fixing hF g₀ (isCompact_closedBall a η) fun z hz => g0 z
    (not_le.mp fun k => hz (mem_closedBall_iff_norm.mpr k)).le
  have off {y : X} (h : ¬ ∃ z, ‖z-a‖ < η ∧ F z = y) : g y = y := by
    by_cases k : ∃ z, F z = y
    · obtain ⟨z,rfl⟩ := k
      rw [hg,g0 z (not_lt.mp fun l => h ⟨z,l,rfl⟩)]
    · exact fix y k
  have move {z : ℂ} (h : ‖z-a‖ < η) (hz : F z ∈ range p.map) : g (F z) ∈ p.core := by
    rw [hg]
    exact (near _ ((gf z h).trans_le (min_le_left _ _))).2
      (small h ((near z (h.trans_le (min_le_left _ _))).1 hz))
  refine ⟨g,⟨fun y hy => ?_,fun y hy => ?_⟩,?_⟩
  · by_cases h : ∃ z, ‖z-a‖ < η ∧ F z = y
    · obtain ⟨z,hz,rfl⟩ := h
      exact .inr (move hz hy)
    · exact .inl (off h)
  · by_cases h : ∃ z, ‖z-a‖ < η ∧ F z = y
    · obtain ⟨z,hz,rfl⟩ := h
      exact move hz (p.core_sub hy)
    · rwa [off h]
  · rw [← Fa]
    exact move (by simpa using η0) (by rw [Fa]; exact mem_range_self _)

lemma pull_in [T2Space X] (p : Patch X) (r : ∀ x ∈ range p.map, RoundAt 2 x) :
    ∃ g : X ≃ₜ X, g '' range p.map ⊆ p.core := by
  choose g hg h using fun u => push_in p u (r _ (mem_range_self (Chapter01.rim u)))
  have rc : Continuous Chapter01.rim := by unfold Chapter01.rim; fun_prop
  obtain ⟨t,ht⟩ := isCompact_univ.elim_finite_subcover
    (fun u => (fun v => p.map (Chapter01.rim v)) ⁻¹' (g u ⁻¹' p.core))
    (fun u => (p.openCore.preimage (g u).continuous).preimage (p.embedding.continuous.comp rc))
    fun u _ => mem_iUnion.mpr ⟨u,h u⟩
  have step (l : List Circle) : ∃ H : X ≃ₜ X, Inward p H ∧
      ∀ u ∈ l, ∀ y ∈ range p.map, g u y ∈ p.core → H y ∈ p.core := by
    induction l with
    | nil => exact ⟨Homeomorph.refl X,⟨fun y _ => .inl rfl,fun y h => h⟩,by simp⟩
    | cons v l ih =>
      obtain ⟨H,hH,k⟩ := ih
      refine ⟨H.trans (g v),⟨fun y hy => ?_,fun y hy => (hg v).2 _ (hH.2 y hy)⟩,fun u hu y hy hc => ?_⟩
      · change g v (H y) = y ∨ g v (H y) ∈ _
        rcases hH.1 y hy with e | e
        · rw [e]; exact (hg v).1 y hy
        · exact .inr ((hg v).2 _ e)
      · change g v (H y) ∈ _
        rcases List.mem_cons.mp hu with rfl | m
        · rcases hH.1 y hy with e | e
          · rw [e]; exact hc
          · exact (hg u).2 _ e
        · exact (hg v).2 _ (k u m y hy hc)
  obtain ⟨H,hH,k⟩ := step t.toList
  refine ⟨H,?_⟩
  rintro _ ⟨_,⟨z,rfl⟩,rfl⟩
  rcases (mem_closedBall_zero_iff.mp z.property).lt_or_eq with l | e
  · exact hH.2 _ ⟨z,l,rfl⟩
  · let u : Circle := ⟨z.val,mem_sphere_zero_iff_norm.mpr e⟩
    obtain ⟨v,hv,m⟩ := mem_iUnion₂.mp (ht (mem_univ u))
    exact k v (Finset.mem_toList.mpr hv) _ (mem_range_self z) m

/-- Every closed disc in a surface is the round disc of an open plane. -/
theorem plane_patch [T2Space X] (p : Patch X) (r : ∀ x ∈ range p.map, RoundAt 2 x) :
    ∃ F : ℂ → X, IsOpenEmbedding F ∧ (∀ z : Circle, F z = p.map (Chapter01.rim z)) ∧
      F '' ball 0 1 = p.core := by
  obtain ⟨g,hg⟩ := pull_in p r
  let L : ℂ ≃L[ℝ] Chapter02.Point 2 := ContinuousLinearEquiv.ofFinrankEq (by
    simp [Chapter02.Point,Chapter02.p013_l25])
  let i : ball (0:ℂ) 1 → X := fun z => p.map ⟨z.val,ball_subset_closedBall z.property⟩
  have ri : range i = p.core := by
    ext y
    constructor
    · rintro ⟨z,e⟩; exact ⟨⟨z.val,ball_subset_closedBall z.property⟩,mem_ball_zero_iff.mp z.property,e⟩
    · rintro ⟨z,hz,e⟩; exact ⟨⟨z.val,mem_ball_zero_iff.mpr hz⟩,e⟩
  have hi : IsOpenEmbedding i := by
    refine ⟨p.embedding.comp (IsEmbedding.subtypeVal.codRestrict (closedBall (0:ℂ) 1)
      fun w => ball_subset_closedBall w.property),?_⟩
    convert p.openCore using 1
    exact ri
  let b : ℂ ≃ₜ ball (0:ℂ) 1 := Homeomorph.unitBall
  have rb : range (i ∘ b) = p.core := by
    rw [b.surjective.range_comp,ri]
  let E : ℂ → X := g.symm ∘ i ∘ b
  have hE : IsOpenEmbedding E := g.symm.isOpenEmbedding.comp (hi.comp b.isOpenEmbedding)
  have inc (z : D) : p.map z ∈ range E := by
    obtain ⟨w,hw⟩ := rb.ge (hg ⟨_,mem_range_self z,rfl⟩)
    exact ⟨w,(congrArg g.symm hw).trans (g.symm_apply_apply _)⟩
  let e := hE.toIsEmbedding.toHomeomorph
  let q : D → ℂ := fun z => e.symm ⟨p.map z,inc z⟩
  have eq (z : D) : E (q z) = p.map z := congrArg Subtype.val (e.apply_symm_apply ⟨_,inc z⟩)
  have qc : Continuous q := e.symm.continuous.comp (p.embedding.continuous.subtype_mk _)
  have qi : Injective q := fun x y h => p.embedding.injective (by rw [← eq,← eq,h])
  have img : E '' (q '' {z | ‖z.val‖ < 1}) = p.core := by
    rw [← image_comp]; exact image_congr fun z _ => eq z
  obtain ⟨G,g1,g2⟩ := plane_fill qc qi (by
    rw [hE.isOpen_iff_image_isOpen,img]; exact p.openCore)
  refine ⟨E ∘ G,hE.comp G.isOpenEmbedding,fun z => ?_,?_⟩
  · change E (G z) = _
    rw [g1,eq]
  · rw [image_comp,g2,img]

end
end Kinsey.TopologyOfSurfaces.Chapter04
