import Kinsey.TopologyOfSurfaces.Chapter04.DiscMoves
import Kinsey.TopologyOfSurfaces.Chapter05.RimCircles
import Kinsey.TopologyOfSurfaces.Chapter05.AngleTotals

/-!
Any two families of `k` separate closed discs in a connected surface correspond under a
homeomorphism of the surface, so a surface with `k` discs removed does not depend on the discs.
-/
namespace Kinsey.TopologyOfSurfaces.Chapter05
open Chapter03 Chapter04 Set Topology Function Metric
open Angles (flat_iff)
noncomputable section

variable {X : Type} [TopologicalSpace X]

/-- A plane around a given point inside a given open set. -/
lemma chart_in (hX : Surface X) {W : Set X} (oW : IsOpen W) {y : X} (hy : y ∈ W) :
    ∃ f : ℂ → X, IsOpenEmbedding f ∧ f 0 = y ∧ range f ⊆ W := by
  obtain ⟨g,hg,g0⟩ := flat_iff.mpr (hX.2 y)
  obtain ⟨r,r0,hr⟩ := Metric.isOpen_iff.mp (oW.preimage hg.continuous) 0 (by
    change g 0 ∈ W; rw [g0]; exact hy)
  let u := OpenPartialHomeomorph.univBall (0:ℂ) r
  have us : u.source = univ := OpenPartialHomeomorph.univBall_source _ _
  refine ⟨g ∘ u,hg.comp (u.to_isOpenEmbedding us),?_,?_⟩
  · change g (u 0) = y
    rw [OpenPartialHomeomorph.univBall_apply_zero,g0]
  · rintro _ ⟨z,rfl⟩
    exact hr (OpenPartialHomeomorph.univBall_target (0:ℂ) r0 ▸ u.map_source (us ▸ mem_univ z))

/-- Removing a point does not disconnect an open part of a surface. -/
lemma puncture (hX : Surface X) {W : Set X} (oW : IsOpen W) (cW : IsPreconnected W) {y : X}
    (hy : y ∈ W) : IsPreconnected (W \ {y}) := by
  letI : T2Space X := hX.1
  obtain ⟨f,hf,f0,fW⟩ := chart_in hX oW hy
  have cT : IsPreconnected (f '' {0}ᶜ) :=
    (isConnected_compl_singleton_of_one_lt_rank (by simp) (0:ℂ)).isPreconnected.image f
      hf.continuous.continuousOn
  have TW : f '' {0}ᶜ ⊆ W \ {y} := by
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨fW ⟨z,rfl⟩,fun e => hz (hf.injective ((show f z = y from e).trans f0.symm))⟩
  have key {U V : Set X} (oU : IsOpen U) (oV : IsOpen V) (sub : W \ {y} ⊆ U ∪ V)
      (no : W \ {y} ∩ (U ∩ V) = ∅) (h : f '' {0}ᶜ ⊆ U) : W \ {y} ⊆ U := by
    have := (isPreconnected_iff_subset_of_disjoint.mp cW) (U ∪ range f) (V \ {y})
      (oU.union hf.isOpen_range) (oV.sdiff isClosed_singleton) ?_ ?_
    · rcases this with h' | h'
      · rintro x ⟨xW,xy⟩
        rcases h' xW with k | ⟨z,rfl⟩
        · exact k
        · exact h ⟨z,fun z0 => xy (by rw [show z = 0 from z0]; exact f0),rfl⟩
      · exact absurd rfl (h' hy).2
    · intro x xW
      by_cases e : x = y
      · exact .inl (.inr ⟨0,f0.trans e.symm⟩)
      · rcases sub ⟨xW,e⟩ with k | k
        · exact .inl (.inl k)
        · exact .inr ⟨k,e⟩
    · refine eq_empty_of_forall_notMem ?_
      rintro x ⟨xW,k,xV,xy⟩
      have xU : x ∈ U := by
        rcases k with k | ⟨z,rfl⟩
        · exact k
        · exact h ⟨z,fun z0 => xy (by rw [show z = 0 from z0]; exact f0),rfl⟩
      exact no.le ⟨⟨xW,xy⟩,xU,xV⟩
  refine isPreconnected_iff_subset_of_disjoint.mpr fun U V oU oV sub no => ?_
  rcases isPreconnected_iff_subset_of_disjoint.mp cT U V oU oV (TW.trans sub)
    (subset_empty_iff.mp ((inter_subset_inter_left _ TW).trans no.le)) with h | h
  · exact .inl (key oU oV sub no h)
  · exact .inr (key oV oU (union_comm U V ▸ sub) (inter_comm U V ▸ no) h)

lemma finite_puncture (hX : Surface X) [ConnectedSpace X] {S : Set X} (fS : S.Finite) :
    IsPreconnected Sᶜ := by
  letI : T2Space X := hX.1
  induction S, fS using Set.Finite.induction_on with
  | empty => rw [compl_empty]; exact isPreconnected_univ
  | @insert y S n fS ih =>
    have : (insert y S)ᶜ = Sᶜ \ {y} := by
      ext x; simp only [mem_compl_iff,mem_insert_iff,mem_sdiff,mem_singleton_iff]; tauto
    rw [this]
    exact puncture hX fS.isClosed.isOpen_compl ih n

/-- A point can be carried to any other while finitely many further points stay in place. -/
lemma carry_point (hX : Surface X) [ConnectedSpace X] {S : Set X} (fS : S.Finite) {x y : X}
    (hx : x ∉ S) (hy : y ∉ S) : ∃ e : X ≃ₜ X, e x = y ∧ ∀ s ∈ S, e s = s := by
  letI : T2Space X := hX.1
  have near {p : X} (hp : p ∉ S) : ∃ U ∈ 𝓝 p, ∀ q ∈ U, ∃ e : X ≃ₜ X, e p = q ∧ ∀ s ∈ S, e s = s := by
    obtain ⟨f,hf,rfl,fS'⟩ := chart_in hX fS.isClosed.isOpen_compl hp
    refine ⟨f '' ball 0 1,(hf.isOpenMap _ isOpen_ball).mem_nhds ⟨0,mem_ball_self one_pos,rfl⟩,?_⟩
    rintro _ ⟨b,hb,rfl⟩
    obtain ⟨g,g0,gf⟩ := slide_exists (v := b) (mem_ball_zero_iff.mp hb)
    obtain ⟨e,he,off⟩ := spread_fixing hf g (isCompact_closedBall 0 1) fun z hz =>
      gf z (not_le.mp fun k => hz (mem_closedBall_zero_iff.mpr k)).le
    exact ⟨e,(he 0).trans (congrArg f g0),fun s hs => off s fun k => fS' k hs⟩
  let O : Set X := {y | ∃ e : X ≃ₜ X, e x = y ∧ ∀ s ∈ S, e s = s}
  have out {p : X} (h : p ∈ O) : p ∉ S := by
    obtain ⟨e,he,fe⟩ := h
    intro k
    exact hx (e.injective (he.trans (fe p k).symm) ▸ k)
  have oO : IsOpen O := isOpen_iff_mem_nhds.mpr fun p hp => by
    obtain ⟨U,hU,k⟩ := near (out hp)
    obtain ⟨e,he,fe⟩ := hp
    refine Filter.mem_of_superset hU fun q hq => ?_
    obtain ⟨g,hg,fg⟩ := k q hq
    exact ⟨e.trans g,(congrArg g he).trans hg,fun s hs => (congrArg g (fe s hs)).trans (fg s hs)⟩
  have oN : IsOpen (Sᶜ \ O) := isOpen_iff_mem_nhds.mpr fun p hp => by
    obtain ⟨U,hU,k⟩ := near hp.1
    refine Filter.mem_of_superset (Filter.inter_mem hU (fS.isClosed.isOpen_compl.mem_nhds hp.1)) ?_
    rintro q ⟨hq,nq⟩
    refine ⟨nq,fun ⟨e,he,fe⟩ => hp.2 ?_⟩
    obtain ⟨g,hg,fg⟩ := k q hq
    exact ⟨e.trans g.symm,(congrArg g.symm he).trans (g.symm_apply_eq.mpr hg.symm),fun s hs =>
      (congrArg g.symm (fe s hs)).trans (g.symm_apply_eq.mpr (fg s hs).symm)⟩
  exact (finite_puncture hX fS).subset_left_of_subset_union oO oN (disjoint_left.mpr fun _ a b => b.2 a)
    (fun p hp => or_iff_not_imp_left.mpr fun n => ⟨hp,n⟩) ⟨x,hx,Homeomorph.refl X,rfl,fun _ _ => rfl⟩ hy

/-- A list of different points can be carried to any other list of different points. -/
lemma carry_points (hX : Surface X) [ConnectedSpace X] : ∀ {k : ℕ} {x y : Fin k → X},
    Injective x → Injective y → ∃ e : X ≃ₜ X, ∀ i, e (x i) = y i
  | 0,_,_,_,_ => ⟨Homeomorph.refl X,fun i => i.elim0⟩
  | k+1,x,y,hx,hy => by
    obtain ⟨e,he⟩ := carry_points hX (x := x ∘ Fin.castSucc) (y := y ∘ Fin.castSucc)
      (hx.comp (Fin.castSucc_injective k)) (hy.comp (Fin.castSucc_injective k))
    obtain ⟨g,hg,fg⟩ := carry_point hX (finite_range (y ∘ Fin.castSucc)) (x := e (x (Fin.last k)))
      (y := y (Fin.last k)) (by
        rintro ⟨i,hi⟩
        exact (Fin.castSucc_lt_last i).ne (hx (e.injective ((he i).trans hi)))) (by
        rintro ⟨i,hi⟩
        exact (Fin.castSucc_lt_last i).ne (hy hi))
    refine ⟨e.trans g,fun i => ?_⟩
    induction i using Fin.lastCases with
    | last => exact hg
    | cast i => exact (congrArg g (he i)).trans (fg _ ⟨i,rfl⟩)

/-- Act on each of several planes separately. -/
lemma slabs {k : ℕ} (E : Fin k → ℂ ≃ₜ ℂ) :
    ∃ H : Fin k × ℂ ≃ₜ Fin k × ℂ, ∀ i z, H (i,z) = (i,E i z) := by
  have c (E : Fin k → ℂ ≃ₜ ℂ) : Continuous fun p : Fin k × ℂ => (p.1,E p.1 p.2) :=
    continuous_fst.prodMk (continuous_prod_of_discrete_left.mpr fun i => (E i).continuous)
  exact ⟨{
    toFun := fun p => (p.1,E p.1 p.2)
    invFun := fun p => (p.1,(E p.1).symm p.2)
    left_inv := fun p => Prod.ext rfl ((E p.1).symm_apply_apply _)
    right_inv := fun p => Prod.ext rfl ((E p.1).apply_symm_apply _)
    continuous_toFun := c E
    continuous_invFun := c fun i => (E i).symm },fun _ _ => rfl⟩

/-- Round discs of two families of separate open planes correspond. -/
theorem planes_move (hX : Surface X) [ConnectedSpace X] {k : ℕ} {F G : Fin k × ℂ → X}
    (hF : IsOpenEmbedding F) (hG : IsOpenEmbedding G) : ∃ e : X ≃ₜ X, ∀ i,
      e '' ((fun z => F (i,z)) '' ball 0 1) = (fun z => G (i,z)) '' ball 0 1 := by
  letI : T2Space X := hX.1
  have centre {H : Fin k × ℂ → X} (h : IsOpenEmbedding H) : Injective fun i => H (i,0) :=
    fun i j e => congrArg Prod.fst (h.injective e)
  obtain ⟨a,ha⟩ := carry_points hX (centre hF) (centre hG)
  have hP : IsOpenEmbedding (a ∘ F) := a.isOpenEmbedding.comp hF
  have level (i : Fin k) : IsOpenEmbedding fun z : ℂ => (i,z) := by
    refine .of_continuous_injective_isOpenMap (by fun_prop) (fun _ _ e => congrArg Prod.snd e) ?_
    intro U oU
    have : (fun z : ℂ => (i,z)) '' U = {i} ×ˢ U := by
      ext ⟨j,z⟩; simp [eq_comm,and_comm]
    rw [this]
    exact (isOpen_discrete _).prod oU
  choose r E D T fE fD iE eT iD using fun i =>
    round_pair (hP.comp (level i)) (hG.comp (level i)) (ha i)
  obtain ⟨E',hE⟩ := slabs E
  obtain ⟨D',hD⟩ := slabs D
  have cK : IsCompact ((univ : Set (Fin k)) ×ˢ closedBall (0:ℂ) 2) :=
    isCompact_univ.prod (isCompact_closedBall 0 2)
  obtain ⟨b,hb⟩ := spread_homeomorph hP E' cK fun ⟨i,z⟩ hz => by
    rw [hE,fE i z fun h => hz ⟨mem_univ _,h⟩]
  obtain ⟨c,hc⟩ := spread_homeomorph hG D' cK fun ⟨i,z⟩ hz => by
    rw [hD,fD i z fun h => hz ⟨mem_univ _,h⟩]
  refine ⟨a.trans (b.symm.trans c),fun i => ?_⟩
  have e1 : b '' ((fun z => a (F (i,z))) '' ball 0 (r i)) = (fun z => a (F (i,z))) '' ball 0 1 := by
    rw [← iE i,image_image,image_image]
    exact image_congr fun z _ => (hb (i,z)).trans (congrArg (a ∘ F) (hE i z))
  have e2 : c '' ((fun z => a (F (i,z))) '' ball 0 (r i)) = (fun z => G (i,z)) '' ball 0 1 := by
    have t : (fun z => G (i,z)) '' T i = (fun z => a (F (i,z))) '' ball 0 (r i) := eT i
    rw [← t,← iD i,image_image,image_image]
    exact image_congr fun z _ => (hc (i,z)).trans (congrArg G (hD i z))
  rw [← e2]
  have e3 : b.symm '' ((fun z => a (F (i,z))) '' ball 0 1) = (fun z => a (F (i,z))) '' ball 0 (r i) := by
    rw [← e1,image_image]
    simp only [b.symm_apply_apply,image_id']
  rw [← e3,image_image,image_image,image_image]
  rfl

/-- Finitely many separate compact sets have separate open neighbourhoods. -/
lemma part_sets [T2Space X] {k : ℕ} {A : Fin k → Set X} (cA : ∀ i, IsCompact (A i))
    (dis : Pairwise fun i j => Disjoint (A i) (A j)) : ∃ U : Fin k → Set X,
      (∀ i, IsOpen (U i) ∧ A i ⊆ U i) ∧ Pairwise fun i j => Disjoint (U i) (U j) := by
  have sep (i j : Fin k) : ∃ L R : Set X, IsOpen L ∧ IsOpen R ∧ A i ⊆ L ∧ (i ≠ j → A j ⊆ R ∧ Disjoint L R) := by
    by_cases e : i = j
    · exact ⟨univ,univ,isOpen_univ,isOpen_univ,subset_univ _,fun n => absurd e n⟩
    · obtain ⟨L,R,a,b,c,d,e⟩ := SeparatedNhds.of_isCompact_isCompact (cA i) (cA j) (dis e)
      exact ⟨L,R,a,b,c,fun _ => ⟨d,e⟩⟩
  choose L R oL oR aL h using sep
  refine ⟨fun i => (⋂ j, L i j) ∩ ⋂ j, {x | j ≠ i → x ∈ R j i},fun i => ⟨?_,?_⟩,fun i j ij => ?_⟩
  · refine (isOpen_iInter_of_finite fun j => oL i j).inter (isOpen_iInter_of_finite fun j => ?_)
    by_cases e : j = i
    · simp [e]
    · simpa [e] using oR j i
  · exact fun x hx => ⟨mem_iInter.mpr fun j => aL i j hx,mem_iInter.mpr fun j n => (h j i n).1 hx⟩
  · exact disjoint_left.mpr fun x a b =>
      disjoint_left.mp (h i j ij).2 (mem_iInter.mp a.1 j) (mem_iInter.mp b.2 i ij)

/-- Separate discs lie in separate open planes as their unit discs. -/
lemma planes_exist (hX : Surface X) {k : ℕ} (p : Fin k → Patch X)
    (dis : Pairwise fun i j => Disjoint (range (p i).map) (range (p j).map)) :
    ∃ F : Fin k × ℂ → X, IsOpenEmbedding F ∧ ∀ i, (fun z => F (i,z)) '' ball 0 1 = (p i).core := by
  letI : T2Space X := hX.1
  obtain ⟨U,hU,dU⟩ := part_sets (fun i => isCompact_range (p i).embedding.continuous) dis
  have one (i : Fin k) : ∃ f : ℂ → X, IsOpenEmbedding f ∧ f '' ball 0 1 = (p i).core ∧ range f ⊆ U i := by
    have inU (z) : (p i).map z ∈ U i := (hU i).2 ⟨z,rfl⟩
    let q : Patch (U i) := {
      map := fun z => ⟨(p i).map z,inU z⟩
      embedding := (p i).embedding.codRestrict _ inU
      openCore := by
        have : (fun z => (⟨(p i).map z,inU z⟩ : U i)) '' {z | ‖z.val‖ < 1} = Subtype.val ⁻¹' (p i).core := by
          ext y
          constructor
          · rintro ⟨z,hz,rfl⟩; exact ⟨z,hz,rfl⟩
          · rintro ⟨z,hz,e⟩; exact ⟨z,hz,Subtype.ext e⟩
        rw [this]
        exact (p i).openCore.preimage continuous_subtype_val }
    obtain ⟨f,hf,-,cf⟩ := plane_patch q fun x _ =>
      round_pull (hU i).1 subset_rfl x x.property (hX.2 x.val)
    refine ⟨Subtype.val ∘ f,(hU i).1.isOpenEmbedding_subtypeVal.comp hf,?_,?_⟩
    · rw [image_comp,cf]
      ext y
      constructor
      · rintro ⟨_,⟨z,hz,rfl⟩,rfl⟩; exact ⟨z,hz,rfl⟩
      · rintro ⟨z,hz,rfl⟩; exact ⟨_,⟨z,hz,rfl⟩,rfl⟩
    · rintro _ ⟨z,rfl⟩; exact (f z).property
  choose f hf cf rf using one
  refine ⟨fun p => f p.1 p.2,.of_continuous_injective_isOpenMap
    (continuous_prod_of_discrete_left.mpr fun i => (hf i).continuous) ?_ ?_,cf⟩
  · rintro ⟨i,z⟩ ⟨j,w⟩ e
    obtain rfl : i = j := by
      by_contra n
      exact disjoint_left.mp (dU n) (rf i ⟨z,rfl⟩) (by
        rw [show f i z = f j w from e]; exact rf j ⟨w,rfl⟩)
    exact Prod.ext rfl ((hf i).injective e)
  · intro W oW
    have : (fun p : Fin k × ℂ => f p.1 p.2) '' W = ⋃ i, f i '' {z | (i,z) ∈ W} := by
      ext y
      rw [mem_iUnion]
      constructor
      · rintro ⟨⟨i,z⟩,h,rfl⟩; exact ⟨i,z,h,rfl⟩
      · rintro ⟨i,z,h,rfl⟩; exact ⟨(i,z),h,rfl⟩
    rw [this]
    exact isOpen_iUnion fun i => (hf i).isOpenMap _
      (oW.preimage (continuous_const.prodMk continuous_id))

/-- Families of separate closed discs in a connected surface correspond. -/
theorem discs_move (hX : Surface X) [ConnectedSpace X] {k : ℕ} (p q : Fin k → Patch X)
    (dp : Pairwise fun i j => Disjoint (range (p i).map) (range (p j).map))
    (dq : Pairwise fun i j => Disjoint (range (q i).map) (range (q j).map)) :
    ∃ e : X ≃ₜ X, ∀ i, e '' (p i).core = (q i).core := by
  obtain ⟨F,hF,cF⟩ := planes_exist hX p dp
  obtain ⟨G,hG,cG⟩ := planes_exist hX q dq
  obtain ⟨e,he⟩ := planes_move hX hF hG
  exact ⟨e,fun i => by rw [← cF,← cG,he]⟩

/-- A connected surface with `k` open discs removed is the same for every choice of discs. -/
theorem holed_unique {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z] (hX : Surface X)
    [ConnectedSpace X] {k : ℕ} (h : Holed Y X k) (h' : Holed Z X k) : Nonempty (Y ≃ₜ Z) := by
  obtain ⟨p,dp,⟨f⟩⟩ := h
  obtain ⟨q,dq,⟨g⟩⟩ := h'
  obtain ⟨e,he⟩ := discs_move hX p q dp dq
  refine ⟨f.trans (((e.image _).trans (Homeomorph.setCongr ?_)).trans g.symm)⟩
  rw [image_compl_eq e.bijective,image_iUnion]
  simp only [he]

/-- Every nonempty open part of a surface has room for `k` separate discs. -/
lemma discs_in (hX : Surface X) {W : Set X} (oW : IsOpen W) (nW : W.Nonempty) (k : ℕ) :
    ∃ p : Fin k → Patch X, (Pairwise fun i j => Disjoint (range (p i).map) (range (p j).map)) ∧
      ∀ i, range (p i).map ⊆ W := by
  obtain ⟨y,hy⟩ := nW
  obtain ⟨f,hf,-,fW⟩ := chart_in hX oW hy
  let c (i : Fin k) : ℂ := ((3*(i.val:ℝ) : ℝ) : ℂ)
  have shift (i : Fin k) : IsOpenEmbedding fun z => f (c i+z) :=
    hf.comp (Homeomorph.addLeft (c i)).isOpenEmbedding
  refine ⟨fun i => ⟨fun z => f (c i+z.val),(shift i).isEmbedding.comp .subtypeVal,?_⟩,?_,?_⟩
  · have : (fun z : Chapter01.Disc => f (c i+z.val)) '' {z | ‖z.val‖ < 1} =
        (fun z => f (c i+z)) '' ball 0 1 := by
      ext y
      constructor
      · rintro ⟨z,hz,rfl⟩; exact ⟨z.val,mem_ball_zero_iff.mpr hz,rfl⟩
      · rintro ⟨z,hz,rfl⟩; exact ⟨⟨z,ball_subset_closedBall hz⟩,mem_ball_zero_iff.mp hz,rfl⟩
    rw [this]
    exact (shift i).isOpenMap _ isOpen_ball
  · intro i j ij
    refine disjoint_left.mpr ?_
    rintro _ ⟨z,rfl⟩ ⟨w,e⟩
    have e : c j+w.val = c i+z.val := hf.injective e
    have d : c i-c j = w.val-z.val := by linear_combination -e
    have le : ‖c i-c j‖ ≤ 2 := by
      rw [d]
      exact (norm_sub_le _ _).trans (by
        linarith [mem_closedBall_zero_iff.mp z.2,mem_closedBall_zero_iff.mp w.2])
    have ge : (3:ℝ) ≤ ‖c i-c j‖ := by
      rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,← mul_sub,abs_mul]
      have : (1:ℝ) ≤ |(i.val:ℝ)-j.val| := by
        have : (i.val:ℤ)-j.val ≠ 0 := by
          have := Fin.val_injective.ne ij
          omega
        exact_mod_cast Int.one_le_abs this
      rw [abs_of_pos (by norm_num : (0:ℝ) < 3)]
      linarith
    linarith
  · rintro i _ ⟨z,rfl⟩; exact fW ⟨_,rfl⟩

end
end Kinsey.TopologyOfSurfaces.Chapter05
