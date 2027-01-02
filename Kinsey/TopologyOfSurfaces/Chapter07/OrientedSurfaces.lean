import Kinsey.TopologyOfSurfaces.Chapter07.TurnedStrips
import Kinsey.TopologyOfSurfaces.Chapter07.SphereCovers
import Kinsey.TopologyOfSurfaces.Chapter05.CappedCharts
import Mathlib.Analysis.Convex.GaugeRescale

/-! The orientable two-fold cover of an arbitrary surface, compact or not, with boundary or without. -/

namespace Kinsey.TopologyOfSurfaces.Chapter07.Signs
open Chapter02 Chapter03 Chapter04 Chapter10 Chapter11.Counting Metric Set Function Filter
open Topology
noncomputable section

section Models
variable {m : ℕ} {X : Type} [TopologicalSpace X]

/-- A piece of a convex set is a neighbourhood with arbitrarily small embedded balls. -/
lemma fine_of {O D : Set (Space m)} (oO : IsOpen O) (vO : Convex ℝ O) (cD : IsClosed D)
    (vD : Convex ℝ D) (ne : (interior (O ∩ D)).Nonempty) {U : Set X} (oU : IsOpen U)
    (e : U ≃ₜ ↥(O ∩ D)) {x : X} (hx : x ∈ U) {N : Set X} (hN : N ∈ 𝓝 x) :
    ∃ c : Chart m X, c.carrier ∈ 𝓝 x ∧ c.carrier ⊆ N := by
  let G : ↥(O ∩ D) → X := Subtype.val ∘ e.symm
  have hG : IsOpenEmbedding G := oU.isOpenEmbedding_subtypeVal.comp e.symm.isOpenEmbedding
  let z := e ⟨x,hx⟩
  have hz : G z = x := congrArg Subtype.val (e.symm_apply_apply _)
  have near : G ⁻¹' N ∈ 𝓝 z := hG.continuous.continuousAt.preimage_mem_nhds (by rwa [hz])
  obtain ⟨r,r0,hr⟩ := Metric.mem_nhds_iff.mp near
  obtain ⟨t,t0,ht⟩ := Metric.mem_nhds_iff.mp (oO.mem_nhds z.2.1)
  let s := min r t/2
  have mn : 0 < min r t := lt_min r0 t0
  have s0 : 0 < s := half_pos mn
  have sr : s < r := (half_lt_self mn).trans_le (min_le_left _ _)
  have st : s < t := (half_lt_self mn).trans_le (min_le_right _ _)
  let K := closedBall z.val s ∩ D
  have KC : K ⊆ O ∩ D := fun w hw => ⟨ht (closedBall_subset_ball st hw.1),hw.2⟩
  have vK : Convex ℝ K := (convex_closedBall _ _).inter vD
  have cK : IsClosed K := isClosed_closedBall.inter cD
  have bK : Bornology.IsBounded K := isBounded_closedBall.subset inter_subset_left
  have nK : (interior K).Nonempty := by
    have a : z.val ∈ closure (interior (O ∩ D)) := by
      rw [(vO.inter vD).closure_interior_eq_closure_of_nonempty_interior ne]
      exact subset_closure z.2
    obtain ⟨y,y1,y2⟩ := mem_closure_iff.mp a _ isOpen_ball (mem_ball_self s0)
    exact ⟨y,mem_interior.mpr ⟨ball z.val s ∩ interior (O ∩ D),
      fun w hw => ⟨ball_subset_closedBall hw.1,(interior_subset hw.2).2⟩,
      isOpen_ball.inter isOpen_interior,y1,y2⟩⟩
  obtain ⟨h,-,hK,-⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall vK nK bK
  rw [cK.closure_eq] at hK
  have back (y : Ball m) : h.symm y.val ∈ K := by
    obtain ⟨w,hw,q⟩ := hK.ge y.2
    rw [← q,h.symm_apply_apply]; exact hw
  have into (w) (hw : w ∈ K) : h w ∈ closedBall (0 : Space m) 1 := hK.le (mem_image_of_mem h hw)
  refine ⟨⟨fun y => G ⟨h.symm y.val,KC (back y)⟩,hG.continuous.comp
    (Continuous.subtype_mk (h.symm.continuous.comp continuous_subtype_val) _),fun a b q =>
      Subtype.ext (h.symm.injective (congrArg Subtype.val (hG.injective q)))⟩,?_,?_⟩
  · have small : ball z s ∈ 𝓝 z := ball_mem_nhds z s0
    have := hG.isOpenMap.image_mem_nhds small
    rw [hz] at this
    refine mem_of_superset this ?_
    rintro _ ⟨w,hw,rfl⟩
    have wK : w.val ∈ K := ⟨ball_subset_closedBall hw,w.2.2⟩
    exact ⟨⟨h w.val,into _ wK⟩,congrArg G (Subtype.ext (h.symm_apply_apply _))⟩
  · rintro _ ⟨y,rfl⟩
    exact hr (mem_ball.mpr ((mem_closedBall.mp (back y).1).trans_lt sr))

end Models

variable {X : Type} [TopologicalSpace X]

lemma upper_closed : IsClosed {p : Point 2 | 0 ≤ p (Fin.last 1)} :=
  isClosed_le continuous_const (by fun_prop)

lemma upper_convex : Convex ℝ {p : Point 2 | 0 ≤ p (Fin.last 1)} := by
  intro a ha b hb s t hs ht _
  exact add_nonneg (mul_nonneg hs ha) (mul_nonneg ht hb)

/-- A surface with boundary has arbitrarily small disc neighbourhoods everywhere. -/
theorem surface_fine (h : definition_4_6 1 X) : Fine 0 X := by
  intro x N hN
  rcases h x with ⟨U,oU,hx,⟨e⟩⟩ | ⟨r,r0,U,oU,hx,⟨e⟩⟩
  · refine fine_of (m := 0) (O := ball 0 1) (D := univ) isOpen_ball (convex_ball _ _) isClosed_univ
      convex_univ ?_ oU (e.trans (Homeomorph.setCongr (inter_univ _).symm)) hx hN
    rw [inter_univ,isOpen_ball.interior_eq]
    exact ⟨0,mem_ball_self one_pos⟩
  · have eq : half 1 r = ball (0 : Point 2) r ∩ {p | 0 ≤ p (Fin.last 1)} := by
      ext p; exact and_congr_left' mem_ball_zero_iff.symm
    refine fine_of (m := 0) (O := ball 0 r) (D := {p | 0 ≤ p (Fin.last 1)}) isOpen_ball
      (convex_ball _ _) upper_closed upper_convex ?_ oU (e.trans (Homeomorph.setCongr eq)) hx hN
    refine ⟨EuclideanSpace.single (Fin.last 1) (r/2),mem_interior.mpr
      ⟨ball 0 r ∩ {p | 0 < p (Fin.last 1)},inter_subset_inter_right _ fun p (hp : 0 < p (Fin.last 1)) => hp.le,
      isOpen_ball.inter (isOpen_lt continuous_const (by fun_prop)),?_,?_⟩⟩
    · rw [mem_ball_zero_iff,PiLp.norm_single,Real.norm_of_nonneg (half_pos r0).le]
      exact half_lt_self r0
    · simpa using half_pos r0

section Pull
variable {E : Type} [TopologicalSpace E] {p : E → X}

lemma pull_chart (f : OpenPartialHomeomorph E X) {T : Type*} [TopologicalSpace T] {G : T → X}
    (hG : IsOpenEmbedding G) (sub : ∀ t, G t ∈ f.target) : IsOpenEmbedding (f.symm ∘ G) := by
  refine .of_continuous_injective_isOpenMap
    (f.continuousOn_symm.comp_continuous hG.continuous sub)
    (fun a b e => hG.injective (f.symm.injOn (sub a) (sub b) e)) fun U oU => ?_
  rw [image_comp]
  exact f.symm.isOpen_image_of_subset_source (hG.isOpenMap U oU) (by rintro _ ⟨t,-,rfl⟩; exact sub t)

lemma pull_round (hp : IsLocalHomeomorph p) {e : E} (h : RoundAt 2 (p e)) : RoundAt 2 e := by
  obtain ⟨f,he,rfl⟩ := hp e
  obtain ⟨g,hg,z,hz⟩ := round_iff.mp h
  have oO : IsOpen (g ⁻¹' f.target) := f.open_target.preimage hg.continuous
  have zO : z ∈ g ⁻¹' f.target := by change g z ∈ f.target; rw [hz]; exact f.map_source he
  have a := round_push (pull_chart f (hg.comp oO.isOpenEmbedding_subtypeVal) fun t => t.2)
    (round_pull oO subset_rfl ⟨z,zO⟩ zO (round_iff.mpr ⟨id,IsOpenEmbedding.id,z,rfl⟩))
  have q : (f.symm ∘ g ∘ Subtype.val) (⟨z,zO⟩ : ↥(g ⁻¹' f.target)) = e := by
    change f.symm (g z) = e
    rw [hz,f.left_inv he]
  rwa [q] at a

/-- A space over a surface, locally homeomorphic to it, is a surface. -/
theorem pull_surface (hp : IsLocalHomeomorph p) (h : definition_4_6 1 X) : definition_4_6 1 E := by
  intro e
  rcases Chapter05.round_or_boundary h (p e) with k | k
  · exact .inl (pull_round hp k)
  obtain ⟨f,he,rfl⟩ := hp e
  obtain ⟨r,r0,G,hG,z,z0,hz⟩ := Chapter05.boundary_chart k
  have near : G ⁻¹' f.target ∈ 𝓝 z := hG.continuous.continuousAt.preimage_mem_nhds (by
    rw [hz]; exact f.open_target.mem_nhds (f.map_source he))
  obtain ⟨t,t0,ht⟩ := Metric.mem_nhds_iff.mp near
  let s := min r t
  have s0 : 0 < s := lt_min r0 t0
  let j (w : Chapter05.Upper s) : Chapter05.Upper r := ⟨w.val,w.2.1.trans_le (min_le_left _ _),w.2.2⟩
  have hj : IsOpenEmbedding j := by
    refine ⟨⟨?_,fun a b q =>
      Subtype.ext (congrArg (fun w : Chapter05.Upper r => w.val) q)⟩,?_⟩
    · refine IsInducing.of_comp (g := Subtype.val) (Continuous.subtype_mk continuous_subtype_val _)
        continuous_subtype_val ?_
      exact IsInducing.subtypeVal
    · have : range j = {w | ‖w.val‖ < s} := by
        ext w; constructor
        · rintro ⟨v,rfl⟩; exact v.2.1
        · exact fun hw => ⟨⟨w.val,hw,w.2.2⟩,rfl⟩
      rw [this]
      exact isOpen_lt (by fun_prop) continuous_const
  have emb := pull_chart f (hG.comp hj) fun w => ht (by
    rw [mem_ball,Subtype.dist_eq,z0,dist_zero_right]
    exact w.2.1.trans_le (min_le_right _ _))
  refine .inr ⟨s,s0,_,emb.isOpen_range,⟨⟨0,by rw [norm_zero]; exact s0,le_rfl⟩,?_⟩,
    ⟨emb.isEmbedding.toHomeomorph.symm.trans (Chapter05.upperHalf s)⟩⟩
  change f.symm (G _) = e
  rw [show (j _) = z from Subtype.ext z0.symm,hz,f.left_inv he]

end Pull

section Band

/-- The line across the band at height `a` after `t` turns. -/
def wave (z : Space 0) : Circle × ℂ :=
  (Wrap (z 1),((Real.arctan (z 0) : ℝ) : ℂ) * (Circle.exp (Real.pi * z 1) : ℂ))

lemma wave_cont : Continuous wave := by
  refine Continuous.prodMk (figure_3_7.2.continuous.comp (by fun_prop)) ?_
  have : Continuous fun z : Space 0 => Real.arctan (z 0) := Real.continuous_arctan.comp (by fun_prop)
  fun_prop

lemma small_arctan (x : ℝ) : |Real.arctan x|/2 < 1 := by
  have := abs_lt.mpr ⟨Real.neg_pi_div_two_lt_arctan x,Real.arctan_lt_pi_div_two x⟩
  linarith [Real.pi_lt_four]

/-- The band is swept by the strip, reduced to half its width. -/
def strip (z : Space 0) : Circle × ℂ := ((wave z).1,(1/2 : ℂ) * (wave z).2)

lemma turns_sign (n : ℤ) : ((Circle.exp (Real.pi * n) : Circle) : ℂ) = 1 ∨
    ((Circle.exp (Real.pi * n) : Circle) : ℂ) = -1 := by
  refine sq_eq_one_iff.mp (by
    rw [← Circle.coe_pow,← Circle.exp_nsmul]
    have := p057_l18.2.2.2.2 n
    unfold Wrap p057_l14 at this
    rw [← Circle.coe_one,← this]
    congr 2
    simp; ring)

lemma strip_band (z : Space 0) : strip z ∈ range sweep := by
  let n := ⌊z 1⌋
  let t : unitInterval := ⟨Int.fract (z 1),Int.fract_nonneg _,(Int.fract_lt_one _).le⟩
  have hz : z 1 = t.val + n := (Int.fract_add_floor _).symm
  have first : loopMap t = Wrap (z 1) := (p059_l08 _ _).mpr ⟨n,hz⟩
  have second : ((Circle.exp (Real.pi * z 1) : Circle) : ℂ) =
      (Circle.exp (Real.pi * t.val) : ℂ) * (Circle.exp (Real.pi * n) : ℂ) := by
    rw [hz,mul_add,Circle.exp_add,Circle.coe_mul]
  have bd := abs_lt.mp (show |Real.arctan (z 0)/2| < 1 by
    rw [abs_div,abs_two]; exact small_arctan _)
  rcases turns_sign n with k | k
  · refine ⟨(t,⟨(1+Real.arctan (z 0)/2)/2,by linarith,by linarith⟩),Prod.ext first ?_⟩
    change height _ * _ = (1/2 : ℂ) * (_ * _)
    rw [second,k,height]; push_cast; ring
  · refine ⟨(t,⟨(1-Real.arctan (z 0)/2)/2,by linarith,by linarith⟩),Prod.ext first ?_⟩
    change height _ * _ = (1/2 : ℂ) * (_ * _)
    rw [second,k,height]; push_cast; ring

def stripMap (z : Space 0) : MobiusBand := ⟨strip z,strip_band z⟩

lemma strip_cont : Continuous stripMap := Continuous.subtype_mk
  (wave_cont.fst.prodMk (continuous_const.mul wave_cont.snd)) _

lemma strip_near {a b : Space 0} (h : stripMap a = stripMap b) (d : |a 1 - b 1| < 1) : a = b := by
  have h := congrArg Subtype.val h
  obtain ⟨n,hn⟩ := (p059_l08 _ _).mp (congrArg Prod.fst h)
  have n0 : n = 0 := by
    rw [hn] at d
    have : |(n : ℝ)| < 1 := by rwa [abs_sub_comm,add_sub_cancel_left] at d
    exact Int.abs_lt_one_iff.mp (by exact_mod_cast this)
  rw [n0,Int.cast_zero,add_zero] at hn
  have k : (1/2 : ℂ) * (((Real.arctan (a 0) : ℝ) : ℂ) * (Circle.exp (Real.pi * a 1) : ℂ)) =
    (1/2 : ℂ) * (((Real.arctan (b 0) : ℝ) : ℂ) * (Circle.exp (Real.pi * b 1) : ℂ)) := congrArg Prod.snd h
  rw [hn] at k
  have k := Real.arctan_injective (Complex.ofReal_injective
    (mul_right_cancel₀ (Circle.coe_ne_zero _) (mul_left_cancel₀ (by norm_num) k)))
  ext i
  fin_cases i
  · exact k
  · exact hn.symm

def advance (z : Space 0) : Space 0 := WithLp.toLp 2 ![-z 0,z 1+1]

lemma strip_advance (z : Space 0) : stripMap (advance z) = stripMap z := by
  refine Subtype.ext (Prod.ext ?_ ?_)
  · exact ((p059_l08 (z 1) (z 1+1)).mpr ⟨1,by push_cast; rfl⟩).symm
  · change (1/2 : ℂ) * (((Real.arctan (-z 0) : ℝ) : ℂ) * (Circle.exp (Real.pi * (z 1+1)) : ℂ)) =
      (1/2 : ℂ) * (((Real.arctan (z 0) : ℝ) : ℂ) * (Circle.exp (Real.pi * z 1) : ℂ))
    rw [Real.arctan_neg,mul_add,mul_one,Circle.exp_add,Circle.coe_mul,Circle.coe_exp Real.pi,
      Complex.exp_pi_mul_I]
    push_cast; ring

variable [T2Space X] {fine : Fine 0 X}

/-- The space of local orientations contains no Möbius band. -/
theorem no_band : ¬ ContainsMobiusBand (Oriented fine) := by
  rintro ⟨f,hf⟩
  refine no_mirror (g := f ∘ stripMap) (hf.continuous.comp strip_cont) (fun w =>
    ⟨ball w (1/2),ball_mem_nhds _ (by norm_num),fun a ha b hb q => strip_near (hf.injective q) ?_⟩)
    (T := advance) (fun w δ z => ?_) fun w => congrArg f (strip_advance w)
  · have d : dist a b < 1 := (dist_triangle_right a b w).trans_lt (by
      linarith [mem_ball.mp ha,mem_ball.mp hb])
    rw [dist_eq_norm] at d
    exact (PiLp.norm_apply_le (a-b) 1).trans_lt d
  · ext i
    fin_cases i
    · change -(w 0 + δ * z.val 0) = -w 0 + δ * (-z.val 0); ring
    · change w 1 + δ * z.val 1 + 1 = w 1 + 1 + δ * z.val 1; ring

/-- Over a connected surface with a Möbius band the local orientations form a connected space. -/
theorem oriented_connected [ConnectedSpace X] (band : ContainsMobiusBand X) :
    ConnectedSpace (Oriented fine) := by
  have pc := (cover fine).continuous
  have po := (cover fine).isLocalHomeomorph.isOpenMap
  have all (A : Set (Oriented fine)) (oA : IsOpen A) (oB : IsOpen Aᶜ) (nA : A.Nonempty)
      (sym : ∀ e, e ∈ A → turnOver e ∈ A) : A = univ := by
    have un : below '' A ∪ below '' Aᶜ = univ := by
      rw [← image_union,union_compl_self,image_univ]
      exact (cover_double fine).2.1.range_eq
    have dis : ¬ (below '' A ∩ below '' Aᶜ).Nonempty := by
      rintro ⟨_,⟨a,ha,rfl⟩,b,hb,q⟩
      rcases two_over q.symm with rfl | rfl
      · exact hb ha
      · exact hb (sym a ha)
    by_contra n
    have nB : Aᶜ.Nonempty := nonempty_compl.mpr n
    have := isPreconnected_univ (α := X) _ _ (po _ oA) (po _ oB) un.ge
      (by rw [univ_inter]; exact nA.image _) (by rw [univ_inter]; exact nB.image _)
    exact dis (by rwa [univ_inter] at this)
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  haveI : Nonempty (Oriented fine) := ⟨point x 1⟩
  refine { toPreconnectedSpace := preconnectedSpace_of_forall_constant fun f hf => ?_, toNonempty := inferInstance }
  have clop (S : Set (Bool × Bool)) : IsOpen {e | (f e,f (turnOver e)) ∈ S} :=
    (isOpen_discrete S).preimage (hf.prodMk (hf.comp over_cont))
  by_cases same : ∃ e, f (turnOver e) = f e
  · have D := all {e | f (turnOver e) = f e} (clop {q | q.2 = q.1}) (clop {q | q.2 = q.1}ᶜ) same
      fun e he => by change f (turnOver (turnOver e)) = _; rw [over_over]; exact he.symm
    intro a b
    have B := all {e | f e = f b} (clop {q | q.1 = f b}) (clop {q | q.1 = f b}ᶜ) ⟨b,rfl⟩
      fun e he => (D.ge (mem_univ e)).trans he
    exact B.ge (mem_univ a)
  · push Not at same
    exfalso
    let U := {e : Oriented fine | f e = true}
    have oU : IsOpen U := clop {q | q.1 = true}
    have surj (x : X) : ∃ e ∈ U, below e = x := by
      by_cases h : f (point x 1) = true
      · exact ⟨_,h,rfl⟩
      · refine ⟨turnOver (point x 1),?_,rfl⟩
        have := same (point x 1)
        change f _ = true
        revert this h; cases f (point x 1) <;> cases f (turnOver (point x 1)) <;> simp
    have inj (a) (ha : a ∈ U) (b) (hb : b ∈ U) (q : below a = below b) : a = b := by
      rcases two_over q with h | h
      · exact h.symm
      · exact (same a (by rw [← h]; exact Eq.trans hb (Eq.symm ha))).elim
    choose s sU hs using surj
    have cs : Continuous s := by
      refine continuous_def.mpr fun O oO => ?_
      have : s ⁻¹' O = below '' (O ∩ U) := by
        ext x; constructor
        · exact fun hx => ⟨s x,⟨hx,sU x⟩,hs x⟩
        · rintro ⟨e,⟨eO,eU⟩,rfl⟩
          change s (below e) ∈ O
          rwa [inj _ (sU _) _ eU (hs _)]
      rw [this]; exact po _ (oO.inter oU)
    obtain ⟨b,hb⟩ := band
    have es : IsEmbedding s := LeftInverse.isEmbedding hs pc cs
    exact no_band ⟨s ∘ b,es.comp hb⟩

end Band
end
end Kinsey.TopologyOfSurfaces.Chapter07.Signs

namespace Kinsey.TopologyOfSurfaces.Chapter07
open Chapter04

/-- Every surface, compact or not, with boundary or without, has a two-fold cover which is a surface
containing no Möbius band. Over a connected nonorientable surface the cover is connected. Over a
connected surface without boundary it is a covering space in the sense of Definition 7.15. -/
theorem p173_l09 {X : Type} [TopologicalSpace X] [T2Space X] (h : definition_4_6 1 X) :
    ∃ (E : Type) (_ : TopologicalSpace E) (p : E → X), T2Space E ∧ definition_4_6 1 E ∧
      Double p ∧ ¬ ContainsMobiusBand E ∧
      (ConnectedSpace X → ContainsMobiusBand X → ConnectedSpace E) ∧
      (ConnectedSpace X → Surface X → definition_7_15 2 p) := by
  let fine := Signs.surface_fine h
  have c := Signs.cover fine
  refine ⟨Signs.Oriented fine,inferInstance,Signs.below,inferInstance,
    Signs.pull_surface c.isLocalHomeomorph h,Signs.cover_double fine,Signs.no_band,
    fun _ b => Signs.oriented_connected b,fun _ s => ?_⟩
  exact covering_manifold ⟨inferInstance,fun e => Signs.pull_round c.isLocalHomeomorph (s.2 _)⟩ s c
abbrev OrientableTwofoldCover := @p173_l09

end Kinsey.TopologyOfSurfaces.Chapter07
