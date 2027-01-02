import Kinsey.TopologyOfSurfaces.Chapter05.CappedCharts
import Kinsey.TopologyOfSurfaces.Chapter05.AngleTotals
import Kinsey.TopologyOfSurfaces.Chapter10.ArcJoins

/-!
Compact spaces that look like a line near every point are finite unions of circles. The boundary of a
compact surface is such a space, whether or not the surface has been triangulated.
-/

namespace Kinsey.TopologyOfSurfaces.Chapter05
open Set Function Topology Metric
open Chapter04
open Chapter10.Tiling (Arc Loop loop_of_arcs)
open Angles (part part_eq part_connected)
noncomputable section

section Lines
variable {C : Type} [TopologicalSpace C]

/-- Every point has an open neighbourhood homeomorphic to the line. -/
def Lined (C : Type) [TopologicalSpace C] : Prop :=
  ∀ x : C, ∃ ψ : ℝ → C, IsOpenEmbedding ψ ∧ ψ 0 = x

/-- Invariance of domain in dimension one. -/
lemma line_domain (h : Lined C) {U : Set ℝ} (oU : IsOpen U) {E : ℝ → C} (hc : ContinuousOn E U)
    (hi : InjOn E U) : IsOpen (E '' U) := by
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro _ ⟨a,ha,rfl⟩
  obtain ⟨ψ,hψ,ψ0⟩ := h (E a)
  have n : E ⁻¹' range ψ ∈ 𝓝 a := (hc.continuousAt (oU.mem_nhds ha))
    (hψ.isOpen_range.mem_nhds ⟨0,ψ0⟩)
  obtain ⟨d,d0,hd⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem n (oU.mem_nhds ha))
  let ρ : ℝ → ℝ := fun t => invFun ψ (E t)
  have hρ {t : ℝ} (ht : t ∈ ball a d) : ψ (ρ t) = E t := invFun_eq (hd ht).1
  have cρ : ContinuousOn ρ (ball a d) := by
    rw [hψ.isInducing.continuousOn_iff]
    exact (hc.mono fun t ht => (hd ht).2).congr fun t ht => hρ ht
  have iρ : InjOn ρ (ball a d) := fun s hs t ht e =>
    hi (hd hs).2 (hd ht).2 (by rw [← hρ hs,← hρ ht,e])
  have o := hψ.isOpenMap _ (line_open cρ iρ isOpen_ball subset_rfl)
  refine Filter.mem_of_superset (o.mem_nhds ⟨ρ a,⟨a,mem_ball_self d0,rfl⟩,hρ (mem_ball_self d0)⟩) ?_
  rintro _ ⟨_,⟨t,ht,rfl⟩,rfl⟩
  exact ⟨t,(hd ht).2,(hρ ht).symm⟩

/-- An arc without its ends is open. -/
lemma arc_open (h : Lined C) {A : Set C} {a b : C} (arc : Arc A a b) : IsOpen (A \ {a,b}) := by
  obtain ⟨γ,i,rfl,rfl,rfl⟩ := arc
  have e : range γ \ {γ 0,γ 1} = (IccExtend zero_le_one γ) '' Ioo 0 1 := by
    ext y
    constructor
    · rintro ⟨⟨t,rfl⟩,n⟩
      have n0 : t ≠ 0 := fun k => n (.inl (congrArg γ k))
      have n1 : t ≠ 1 := fun k => n (.inr (congrArg γ k))
      exact ⟨t,⟨lt_of_le_of_ne t.2.1 fun k => n0 (Subtype.ext k.symm),
        lt_of_le_of_ne t.2.2 fun k => n1 (Subtype.ext k)⟩,IccExtend_val _ _ _⟩
    · rintro ⟨t,ht,rfl⟩
      rw [IccExtend_of_mem _ _ ⟨ht.1.le,ht.2.le⟩]
      refine ⟨mem_range_self _,?_⟩
      rintro (k | k)
      · exact ht.1.ne' (congrArg Subtype.val (i k))
      · exact ht.2.ne (congrArg Subtype.val (i k))
  rw [e]
  refine line_domain h isOpen_Ioo (γ.continuous.Icc_extend').continuousOn fun s hs t ht k => ?_
  rw [IccExtend_of_mem _ _ ⟨hs.1.le,hs.2.le⟩,IccExtend_of_mem _ _ ⟨ht.1.le,ht.2.le⟩] at k
  exact congrArg Subtype.val (i k)

/-- An arc does not contain a neighbourhood of its end. -/
lemma arc_end [T2Space C] {A : Set C} {a b : C} (arc : Arc A a b) {ψ : ℝ → C} (hψ : IsOpenEmbedding ψ)
    {l u v : ℝ} (lu : l < u) (uv : u < v) (at_end : ψ u = b) : ¬ ψ '' Ioo l v ⊆ A := by
  intro sub
  obtain ⟨γ,i,rfl,rfl,rfl⟩ := arc
  let ρ : ℝ → ℝ := fun t => (invFun γ (ψ t) : unitInterval)
  have hρ {t : ℝ} (ht : t ∈ Ioo l v) : γ (invFun γ (ψ t)) = ψ t := invFun_eq (sub ⟨t,ht,rfl⟩)
  have cρ : ContinuousOn ρ (Ioo l v) := by
    refine continuous_subtype_val.comp_continuousOn (g := Subtype.val) ?_
    rw [(γ.continuous.isClosedEmbedding i).isInducing.continuousOn_iff]
    exact hψ.continuous.continuousOn.congr fun t ht => hρ ht
  have iρ : InjOn ρ (Ioo l v) := fun s hs t ht e =>
    hψ.injective (by rw [← hρ hs,← hρ ht,Subtype.ext e])
  have o := line_open cρ iρ isOpen_Ioo subset_rfl
  have one : ρ u = 1 := by
    have := hρ ⟨lu,uv⟩
    rw [at_end] at this
    change ((invFun γ (ψ u) : unitInterval) : ℝ) = 1
    rw [at_end,i this]; rfl
  obtain ⟨d,d0,hd⟩ := Metric.isOpen_iff.mp o 1 ⟨u,⟨lu,uv⟩,one⟩
  obtain ⟨t,-,ht⟩ := hd (show 1+d/2 ∈ ball (1:ℝ) d by
    rw [mem_ball,Real.dist_eq,add_sub_cancel_left,abs_of_pos (by linarith)]; linarith)
  have : ρ t ≤ 1 := (invFun γ (ψ t)).2.2
  linarith

lemma loop_open (h : Lined C) {L : Set C} (loop : Loop L) : IsOpen L := by
  obtain ⟨f,hf,i,rfl⟩ := loop.map
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro _ ⟨u,rfl⟩
  have o := line_domain h (isOpen_Ioo (a := (-1:ℝ)) (b := 1)) (E := fun t => f (u*Circle.exp t))
    (by fun_prop) fun s hs t ht e => by
      obtain ⟨m,hm⟩ := Circle.exp_eq_exp.mp (mul_left_cancel (i e))
      have pi := Real.pi_gt_three
      have m0 : m = 0 := by
        have a : (m:ℝ) < 1 := by nlinarith [hs.1,hs.2,ht.1,ht.2]
        have b : (-1:ℝ) < m := by nlinarith [hs.1,hs.2,ht.1,ht.2]
        have a' : m < 1 := by exact_mod_cast a
        have b' : -1 < m := by exact_mod_cast b
        omega
      simpa [m0] using hm
  refine Filter.mem_of_superset (o.mem_nhds ⟨0,by norm_num,by simp⟩) ?_
  rintro _ ⟨t,-,rfl⟩
  exact mem_range_self _

/-- Both sides of a point of a finite set `S`, up to the next points of `S` along a chart. -/
lemma next_points {S : Set C} (fin : S.Finite) {ψ : ℝ → C} (hψ : IsOpenEmbedding ψ) {u : ℝ}
    (hu : u ∈ Ioo (-1:ℝ) 1) (lo : ψ (-1) ∈ S) (hi : ψ 1 ∈ S) :
    ∃ l v, l < u ∧ u < v ∧ ψ l ∈ S ∧ ψ v ∈ S ∧ ∀ w ∈ Ioo l v, ψ w ∈ S → w = u := by
  have F : (ψ ⁻¹' S).Finite := fin.preimage hψ.injective.injOn
  obtain ⟨v,⟨vS,uv⟩,least⟩ := Set.exists_min_image (ψ ⁻¹' S ∩ Ioi u) id (F.inter_of_left _) ⟨1,hi,hu.2⟩
  obtain ⟨l,⟨lS,lu⟩,most⟩ := Set.exists_max_image (ψ ⁻¹' S ∩ Iio u) id (F.inter_of_left _) ⟨-1,lo,hu.1⟩
  refine ⟨l,v,lu,uv,lS,vS,fun w hw wS => ?_⟩
  rcases lt_trichotomy w u with k | k | k
  · exact absurd (most w ⟨wS,k⟩) (not_le.mpr hw.1)
  · exact k
  · exact absurd (least w ⟨wS,k⟩) (not_le.mpr hw.2)

/-- The piece of a chart between two parameters. -/
lemma chart_arc {ψ : ℝ → C} (hψ : IsOpenEmbedding ψ) {s t : ℝ} (lt : s < t) :
    Arc (ψ '' Icc s t) (ψ s) (ψ t) := by
  have base : Arc (Icc s t) s t := by
    refine ⟨⟨fun r => s+r*(t-s),by fun_prop⟩,fun p q e => ?_,by simp,by simp,?_⟩
    · have := mul_right_cancel₀ (sub_ne_zero.mpr lt.ne') (add_left_cancel (show s+(p:ℝ)*(t-s) = s+q*(t-s) from e))
      exact Subtype.ext this
    · ext r
      have d := sub_pos.mpr lt
      constructor
      · rintro ⟨p,rfl⟩
        change s ≤ s+p*(t-s) ∧ s+p*(t-s) ≤ t
        constructor <;> nlinarith [p.2.1,p.2.2]
      · intro hr
        refine ⟨⟨(r-s)/(t-s),div_nonneg (by linarith [hr.1]) d.le,(div_le_one d).mpr (by linarith [hr.2])⟩,?_⟩
        change s+(r-s)/(t-s)*(t-s) = r
        rw [div_mul_cancel₀ _ d.ne']; ring
  exact base.image hψ.continuous hψ.injective.injOn

theorem loop_exists [T2Space C] [CompactSpace C] [Nonempty C] (h : Lined C) : ∃ L : Set C, Loop L := by
  choose ψ hψ ψ0 using h
  have h : Lined C := fun x => ⟨ψ x,hψ x,ψ0 x⟩
  obtain ⟨t,-,ht⟩ := isCompact_univ.elim_nhds_subcover (fun x => ψ x '' Ioo (-1) 1) fun x _ =>
    ((hψ x).isOpenMap _ isOpen_Ioo).mem_nhds ⟨0,by norm_num,ψ0 x⟩
  let S : Set C := ⋃ x ∈ t, {ψ x (-1),ψ x 1}
  have fin : S.Finite := t.finite_toSet.biUnion fun x _ => toFinite _
  have mem {x : C} (hx : x ∈ t) : ψ x (-1) ∈ S ∧ ψ x 1 ∈ S :=
    ⟨mem_biUnion hx (.inl rfl),mem_biUnion hx (.inr rfl)⟩
  have sides (s : C) : ∃ j, ∃ l u v, l < u ∧ u < v ∧ ψ j u = s ∧ ψ j l ∈ S ∧ ψ j v ∈ S ∧
      ∀ w ∈ Ioo l v, ψ j w ∈ S → w = u := by
    obtain ⟨j,hj,u,hu,e⟩ := mem_iUnion₂.mp (ht (mem_univ s))
    obtain ⟨l,v,lu,uv,lS,vS,no⟩ := next_points fin (hψ j) hu (mem hj).1 (mem hj).2
    exact ⟨j,l,u,v,lu,uv,e,lS,vS,no⟩
  have some_arc : {A : Set C | ∃ a ∈ S, ∃ b ∈ S, Arc A a b}.Nonempty := by
    obtain ⟨x⟩ := ‹Nonempty C›
    obtain ⟨j,hj,-⟩ := mem_iUnion₂.mp (ht (mem_univ x))
    exact ⟨_,_,(mem hj).1,_,(mem hj).2,chart_arc (hψ j) (by norm_num)⟩
  obtain ⟨A,⟨a,aS,b,bS,arc⟩,most⟩ := (measure fun A : Set C => S.ncard-(A ∩ S).ncard).wf.has_min _ some_arc
  by_contra no
  -- an arc leaving the end of `A` into fresh ground closes a loop or makes `A` longer
  have stuck {B : Set C} {c : C} (hB : Arc B b c) (cS : c ∈ S) (fresh : ∀ x ∈ B, x ∈ A → x = b ∨ x = c) :
      False := by
    by_cases cA : c ∈ A
    · obtain ⟨D,DA,hD⟩ := arc.between arc.right cA hB.ne
      exact no ⟨_,loop_of_arcs hD hB fun x hx => fresh x hx.2 (DA hx.1)⟩
    · have long := arc.append hB fun x hx => (fresh x hx.2 hx.1).resolve_right fun e => cA (e ▸ hx.1)
      refine most _ ⟨a,aS,c,cS,long⟩ ?_
      have up : (A ∩ S).ncard < ((A ∪ B) ∩ S).ncard := ncard_lt_ncard
        ⟨inter_subset_inter_left _ subset_union_left,fun k => cA (k ⟨.inr hB.right,cS⟩).1⟩
        (fin.inter_of_right _)
      have cap : ((A ∪ B) ∩ S).ncard ≤ S.ncard := ncard_le_ncard inter_subset_right fin
      change S.ncard-((A ∪ B) ∩ S).ncard < S.ncard-(A ∩ S).ncard
      omega
  obtain ⟨j,l,u,v,lu,uv,e,lS,vS,clean⟩ := sides b
  have oA := arc_open h arc
  have cA : IsOpen Aᶜ := arc.compact.isClosed.isOpen_compl
  have fill {I : Set ℝ} (co : IsPreconnected I) (sub : I ⊆ Ioo l v) (un : u ∉ I)
      (meet : ∃ w ∈ I, ψ j w ∈ A) : ψ j '' I ⊆ A := by
    have off {w : ℝ} (hw : w ∈ I) : ψ j w ∉ S := fun k => un (clean w (sub hw) k ▸ hw)
    have out {w : ℝ} (hw : w ∈ I) (k : ψ j w ∈ A) : ψ j w ∈ A \ {a,b} := by
      refine ⟨k,?_⟩
      rintro (q | q)
      · exact off hw (q ▸ aS)
      · exact off hw (q ▸ bS)
    have pre := co.image (ψ j) (hψ j).continuous.continuousOn
    obtain ⟨w,hw,k⟩ := meet
    have some_in : (ψ j '' I ∩ (A \ {a,b})).Nonempty := ⟨_,⟨w,hw,rfl⟩,out hw k⟩
    refine (pre.subset_left_of_subset_union oA cA ?_ ?_ some_in).trans sdiff_subset
    · exact disjoint_left.mpr fun x hx => not_not.mpr hx.1
    · rintro _ ⟨w,hw,rfl⟩
      by_cases k : ψ j w ∈ A
      · exact .inl (out hw k)
      · exact .inr k
  have right : ψ j '' Ioo u v ⊆ A := by
    refine fill isPreconnected_Ioo (Ioo_subset_Ioo_left lu.le) (fun k => lt_irrefl _ k.1) ?_
    by_contra q
    push Not at q
    refine stuck (e ▸ chart_arc (hψ j) uv) vS ?_
    rintro _ ⟨w,hw,rfl⟩ k
    rcases hw.1.eq_or_lt with m | m
    · exact .inl (m ▸ e)
    rcases hw.2.eq_or_lt with m' | m'
    · exact .inr (by rw [m'])
    exact absurd k (q w ⟨m,m'⟩)
  have left : ψ j '' Ioo l u ⊆ A := by
    refine fill isPreconnected_Ioo (Ioo_subset_Ioo_right uv.le) (fun k => lt_irrefl _ k.2) ?_
    by_contra q
    push Not at q
    refine stuck (e ▸ (chart_arc (hψ j) lu).symm) lS ?_
    rintro _ ⟨w,hw,rfl⟩ k
    rcases hw.2.eq_or_lt with m | m
    · exact .inl (by rw [m,e])
    rcases hw.1.eq_or_lt with m' | m'
    · exact .inr (by rw [m'])
    exact absurd k (q w ⟨m',m⟩)
  refine arc_end arc (hψ j) lu uv e ?_
  rintro _ ⟨w,hw,rfl⟩
  rcases lt_trichotomy w u with k | k | k
  · exact left ⟨w,⟨hw.1,k⟩,rfl⟩
  · rw [k,e]; exact arc.right
  · exact right ⟨w,⟨k,hw.2⟩,rfl⟩

/-- A compact connected space that looks like a line everywhere is a circle. -/
theorem circle_of_lined [T2Space C] [CompactSpace C] [ConnectedSpace C] (h : Lined C) :
    Nonempty (Circle ≃ₜ C) := by
  obtain ⟨L,hL⟩ := loop_exists h
  have full : L = univ := IsClopen.eq_univ ⟨hL.compact.isClosed,loop_open h hL⟩ (by
    obtain ⟨f⟩ := hL
    exact ⟨_,(f 1).2⟩)
  obtain ⟨f⟩ := hL
  exact ⟨(f.trans (Homeomorph.setCongr full)).trans (Homeomorph.Set.univ C)⟩

lemma lined_part (h : Lined C) {Z : Set C} (oZ : IsOpen Z) : Lined Z := by
  intro x
  obtain ⟨ψ,hψ,ψ0⟩ := h x.val
  have n : ψ ⁻¹' Z ∈ 𝓝 (0:ℝ) := hψ.continuous.continuousAt (by rw [ψ0]; exact oZ.mem_nhds x.2)
  obtain ⟨d,d0,hd⟩ := Metric.mem_nhds_iff.mp n
  let β := OpenPartialHomeomorph.univBall (0:ℝ) d
  have hβ : IsOpenEmbedding β := β.to_isOpenEmbedding (OpenPartialHomeomorph.univBall_source _ _)
  have mβ (t : ℝ) : β t ∈ ball (0:ℝ) d := by
    have := β.map_source (x := t) (by rw [OpenPartialHomeomorph.univBall_source]; trivial)
    rwa [OpenPartialHomeomorph.univBall_target _ d0] at this
  refine ⟨fun t => ⟨ψ (β t),hd (mβ t)⟩,?_,Subtype.ext ?_⟩
  · exact oZ.isOpenEmbedding_subtypeVal.of_comp (f := fun t => (⟨ψ (β t),hd (mβ t)⟩ : Z)) (hψ.comp hβ)
  · change ψ (β 0) = x.val
    rw [OpenPartialHomeomorph.univBall_apply_zero,ψ0]

/-- A compact space that looks like a line everywhere consists of finitely many circles. -/
theorem finitely_many_circles [T2Space C] [CompactSpace C] (h : Lined C) :
    ∃ k, Nonempty (Fin k × Circle ≃ₜ C) := by
  have op (x : C) : IsOpen (connectedComponent x) := by
    refine isOpen_iff_mem_nhds.mpr fun y hy => ?_
    obtain ⟨ψ,hψ,ψ0⟩ := h y
    rw [connectedComponent_eq hy]
    exact Filter.mem_of_superset (hψ.isOpen_range.mem_nhds ⟨0,ψ0⟩)
      ((isPreconnected_range hψ.continuous).subset_connectedComponent ⟨0,ψ0⟩)
  have cl (K : ConnectedComponents C) : IsClopen (part K) := by
    obtain ⟨x,rfl⟩ := ConnectedComponents.surjective_coe K
    rw [part_eq]
    exact ⟨isClosed_connectedComponent,op x⟩
  haveI : DiscreteTopology (ConnectedComponents C) := discreteTopology_iff_isOpen_singleton.mpr
    fun K => ConnectedComponents.isQuotientMap_coe.isOpen_preimage.mp (cl K).2
  haveI : Finite (ConnectedComponents C) := finite_of_compact_of_discrete
  have each (K : ConnectedComponents C) : Nonempty (Circle ≃ₜ part K) := by
    haveI : CompactSpace (part K) := isCompact_iff_compactSpace.mp (cl K).1.isCompact
    obtain ⟨x,hx⟩ := ConnectedComponents.surjective_coe K
    haveI : ConnectedSpace (part K) := @ConnectedSpace.mk _ _ (part_connected K) ⟨⟨x,hx⟩⟩
    exact circle_of_lined (lined_part h (cl K).2)
  let e (K : ConnectedComponents C) : Circle ≃ₜ part K := (each K).some
  obtain ⟨k,⟨i⟩⟩ := Finite.exists_equiv_fin (ConnectedComponents C)
  let f : Fin k × Circle → C := fun p => (e (i.symm p.1) p.2).val
  have cf : Continuous f := continuous_prod_of_discrete_left.mpr fun a =>
    continuous_subtype_val.comp (e (i.symm a)).continuous
  have bij : Bijective f := by
    constructor
    · rintro ⟨a,y⟩ ⟨b,z⟩ q
      have k1 : ConnectedComponents.mk (f (a,y)) = i.symm a := (e (i.symm a) y).2
      have k2 : ConnectedComponents.mk (f (b,z)) = i.symm b := (e (i.symm b) z).2
      obtain rfl : a = b := i.symm.injective (k1.symm.trans ((congrArg _ q).trans k2))
      exact congrArg (Prod.mk a) ((e (i.symm a)).injective (Subtype.ext q))
    · intro x
      refine ⟨(i (ConnectedComponents.mk x),(e (i.symm (i (ConnectedComponents.mk x)))).symm ⟨x,?_⟩),?_⟩
      · change ConnectedComponents.mk x = _
        rw [i.symm_apply_apply]
      · change ((e _) ((e _).symm _)).val = x
        rw [Homeomorph.apply_symm_apply]
  exact ⟨k,⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f bij) cf⟩⟩

end Lines

section Rims
variable {X : Type} [TopologicalSpace X]

/-- Points on the straight side of a half-disc chart are boundary points. -/
lemma side_boundary {r : ℝ} {G : Upper r → X} (hG : IsOpenEmbedding G) (q : Upper r)
    (k : q.val.im = 0) : BoundaryPoint 1 (G q) := by
  let s := r-‖q.val‖
  have s0 : 0 < s := sub_pos.mpr q.property.1
  have inn {p : ℂ} (hp : ‖p‖ < s) : ‖q.val+p‖ < r :=
    (norm_add_le _ _).trans_lt (by simp only [s] at hp; linarith)
  let W : Set (Upper r) := {w | ‖w.val-q.val‖ < s}
  have oW : IsOpen W := isOpen_lt (by fun_prop) continuous_const
  let f : W ≃ₜ Upper s := {
    toFun := fun w => ⟨w.val.val-q.val,w.property,by
      rw [Complex.sub_im,k,sub_zero]; exact w.val.property.2⟩
    invFun := fun p => ⟨⟨q.val+p.val,inn p.property.1,by
      rw [Complex.add_im,k,zero_add]; exact p.property.2⟩,by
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
  refine ⟨s,s0,G '' W,hG.isOpenMap W oW,⟨q,qW,rfl⟩,(j.symm.trans f).trans (upperHalf s),?_⟩
  have : j.symm ⟨G q,⟨q,qW,rfl⟩⟩ = ⟨q,qW⟩ := by
    rw [Homeomorph.symm_apply_eq]; exact Subtype.ext rfl
  change Complex.orthonormalBasisOneI.repr (f (j.symm _)).val = 0
  rw [this]
  change Complex.orthonormalBasisOneI.repr (q.val-q.val) = 0
  rw [sub_self,map_zero]

/-- The boundary of a surface looks like a line near each of its points. -/
theorem rim_lined : Lined {x : X // BoundaryPoint 1 x} := by
  intro x
  obtain ⟨r,r0,G,hG,z,z0,hz⟩ := boundary_chart x.2
  let β := OpenPartialHomeomorph.univBall (0:ℝ) r
  have hβ : IsOpenEmbedding β := β.to_isOpenEmbedding (OpenPartialHomeomorph.univBall_source _ _)
  have mβ (t : ℝ) : β t ∈ ball (0:ℝ) r := by
    have := β.map_source (x := t) (by rw [OpenPartialHomeomorph.univBall_source]; trivial)
    rwa [OpenPartialHomeomorph.univBall_target _ r0] at this
  let ι : ℝ → Upper r := fun t => ⟨(β t : ℂ),by
    rw [Complex.norm_real]; exact mem_ball_zero_iff.mp (mβ t),by rw [Complex.ofReal_im]⟩
  have hι : IsEmbedding ι := by
    refine IsEmbedding.of_comp (f := ι) (g := fun w : Upper r => w.val.re) ?_
      (Complex.continuous_re.comp continuous_subtype_val) ?_
    · exact ((Complex.continuous_ofReal.comp hβ.continuous)).subtype_mk _
    · exact hβ.isEmbedding
  let ψ : ℝ → {x : X // BoundaryPoint 1 x} := fun t => ⟨G (ι t),side_boundary hG _ (Complex.ofReal_im _)⟩
  have eψ : IsEmbedding ψ := by
    refine IsEmbedding.of_comp (f := ψ) (g := Subtype.val) ?_ continuous_subtype_val ?_
    · exact (hG.continuous.comp hι.continuous).subtype_mk _
    · exact hG.isEmbedding.comp hι
  refine ⟨ψ,⟨eψ,?_⟩,Subtype.ext ?_⟩
  · have : range ψ = Subtype.val ⁻¹' range G := by
      ext y
      constructor
      · rintro ⟨t,rfl⟩; exact ⟨ι t,rfl⟩
      · rintro ⟨w,hw⟩
        have im0 : w.val.im = 0 := by
          by_contra n
          exact Chapter10.boundary_not_round y.2 (hw ▸ upper_round hG w
            (lt_of_le_of_ne w.2.2 (Ne.symm n)))
        have m : w.val.re ∈ β.target := by
          rw [OpenPartialHomeomorph.univBall_target _ r0,mem_ball_zero_iff,Real.norm_eq_abs]
          exact (Complex.abs_re_le_norm _).trans_lt w.2.1
        refine ⟨β.symm w.val.re,Subtype.ext ?_⟩
        rw [← hw]
        refine congrArg G (Subtype.ext ?_)
        change ((β (β.symm w.val.re) : ℝ) : ℂ) = w.val
        rw [β.right_inv m]
        exact Complex.ext (by simp) (by simp [im0])
    rw [this]
    exact hG.isOpen_range.preimage continuous_subtype_val
  · change G (ι 0) = x.val
    rw [← hz]
    refine congrArg G (Subtype.ext ?_)
    change ((β 0 : ℝ) : ℂ) = z.val
    rw [OpenPartialHomeomorph.univBall_apply_zero,z0,Complex.ofReal_zero]

lemma boundary_closed (h : definition_4_6 1 X) : IsClosed {x : X | BoundaryPoint 1 x} := by
  have : {x : X | BoundaryPoint 1 x} = {x | RoundAt 2 x}ᶜ := by
    ext x
    exact ⟨fun b r => Chapter10.boundary_not_round b r,fun n => (round_or_boundary h x).resolve_left n⟩
  rw [this]
  refine (isOpen_iff_mem_nhds.mpr fun x hx => ?_).isClosed_compl
  obtain ⟨U,oU,xU,e⟩ := id hx
  exact Filter.mem_of_superset (oU.mem_nhds xU) fun y hy => ⟨U,oU,hy,e⟩

/-- The boundary of a compact surface is a finite number of separate circles. -/
theorem rims_exist [T2Space X] [CompactSpace X] (h : definition_4_6 1 X) :
    ∃ k, Nonempty (BoundaryParam X k) := by
  haveI : CompactSpace {x : X // BoundaryPoint 1 x} :=
    isCompact_iff_compactSpace.mp (boundary_closed h).isCompact
  obtain ⟨k,⟨e⟩⟩ := finitely_many_circles (rim_lined (X := X))
  refine ⟨k,⟨⟨fun p => (e p).val,IsEmbedding.subtypeVal.comp e.isEmbedding,?_⟩⟩⟩
  rw [show (fun p => (e p).val) = Subtype.val ∘ e from rfl,range_comp,e.surjective.range_eq,image_univ]
  exact Subtype.range_coe

end Rims

end
end Kinsey.TopologyOfSurfaces.Chapter05
