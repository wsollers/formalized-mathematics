import Kinsey.TopologyOfSurfaces.Chapter04.SumUnique
import Kinsey.TopologyOfSurfaces.Chapter04.SphereSeam

/-!
Surfaces with a homeomorphism which turns a disc over. The sphere, the torus and the
projective plane have one, and a connected sum of two such surfaces has one again. For
these surfaces the connected sum depends on neither the discs nor the gluing.
-/
namespace Kinsey.TopologyOfSurfaces.Chapter04
open Chapter03 Set Topology Function Metric
open scoped ComplexConjugate
noncomputable section

/-- Quotients of homeomorphic spaces with matching fibres, with the map named. -/
lemma quot_lift {X Y G H : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace G]
    [TopologicalSpace H] {π : X → G} {ρ : Y → H} (hp : IsQuotientMap π) (hr : IsQuotientMap ρ)
    (e : X ≃ₜ Y) (h : ∀ x y, π x = π y ↔ ρ (e x) = ρ (e y)) :
    ∃ f : G ≃ₜ H, ∀ x, f (π x) = ρ (e x) := by
  let s := surjInv hp.surjective
  let t := surjInv hr.surjective
  have hs (g) : π (s g) = g := surjInv_eq hp.surjective g
  have ht (g) : ρ (t g) = g := surjInv_eq hr.surjective g
  have a (x) : ρ (e (s (π x))) = ρ (e x) := (h _ _).mp (hs _)
  have b (y) : π (e.symm (t (ρ y))) = π (e.symm y) := (h _ _).mpr (by
    rw [e.apply_symm_apply,e.apply_symm_apply,ht])
  refine ⟨{
    toFun := fun g => ρ (e (s g))
    invFun := fun g => π (e.symm (t g))
    left_inv := fun g => by
      change π (e.symm (t (ρ (e (s g))))) = g
      rw [b,e.symm_apply_apply,hs]
    right_inv := fun g => by
      change ρ (e (s (π (e.symm (t g))))) = g
      rw [a,e.apply_symm_apply,ht]
    continuous_toFun := hp.continuous_iff.mpr
      ((hr.continuous.comp e.continuous).congr fun x => (a x).symm)
    continuous_invFun := hr.continuous_iff.mpr
      ((hp.continuous.comp e.symm.continuous).congr fun x => (b x).symm) },a⟩

/-- Gluings with matching seams are homeomorphic, with the map named. -/
lemma Sewn.same_on {S S' Y Y' G G' : Type*} [TopologicalSpace S] [TopologicalSpace S']
    [TopologicalSpace Y] [TopologicalSpace Y'] [TopologicalSpace G] [TopologicalSpace G']
    {a b : S → Y} {π : Y → G} {a' b' : S' → Y'} {π' : Y' → G'} (s : Sewn a b π)
    (t : Sewn a' b' π') (e : Y ≃ₜ Y') (σ : S ≃ S') (ha : ∀ z, e (a z) = a' (σ z))
    (hb : ∀ z, e (b z) = b' (σ z)) : ∃ f : G ≃ₜ G', ∀ y, f (π y) = π' (e y) :=
  quot_lift s.quot t.quot e fun x y => by
    rw [s.fib,t.fib,e.injective.eq_iff]
    refine or_congr .rfl (or_congr ⟨?_,?_⟩ ⟨?_,?_⟩)
    · rintro ⟨z,rfl,rfl⟩; exact ⟨σ z,ha z,hb z⟩
    · rintro ⟨z,h,k⟩
      refine ⟨σ.symm z,e.injective ?_,e.injective ?_⟩
      · rw [ha,σ.apply_symm_apply,h]
      · rw [hb,σ.apply_symm_apply,k]
    · rintro ⟨z,rfl,rfl⟩; exact ⟨σ z,hb z,ha z⟩
    · rintro ⟨z,h,k⟩
      refine ⟨σ.symm z,e.injective ?_,e.injective ?_⟩
      · rw [hb,σ.apply_symm_apply,h]
      · rw [ha,σ.apply_symm_apply,k]

/-- The point of the disc opposite in the real axis. -/
def over (z : Chapter01.Disc) : Chapter01.Disc := ⟨conj z.val,by
  rw [mem_closedBall_zero_iff,Complex.norm_conj]; exact mem_closedBall_zero_iff.mp z.2⟩

lemma over_over (z) : over (over z) = z := Subtype.ext (Complex.conj_conj _)
lemma over_norm (z) : ‖(over z).val‖ = ‖z.val‖ := Complex.norm_conj _
lemma over_rim (z : Circle) : over (Chapter01.rim z) = Chapter01.rim z⁻¹ :=
  Subtype.ext (Circle.coe_inv_eq_conj z).symm

/-- Some disc is turned over by a homeomorphism of the whole space. -/
def Reversible (X : Type) [TopologicalSpace X] : Prop :=
  ∃ (p : Patch X) (c : X ≃ₜ X), ∀ z, c (p.map z) = p.map (over z)

lemma turned_core {X : Type} [TopologicalSpace X] {p : Patch X} {c : X ≃ₜ X}
    (h : ∀ z, c (p.map z) = p.map (over z)) : c '' p.core = p.core := by
  ext x
  constructor
  · rintro ⟨_,⟨z,hz,rfl⟩,rfl⟩
    exact ⟨over z,(over_norm z).trans_lt hz,(h z).symm⟩
  · rintro ⟨z,hz,rfl⟩
    exact ⟨_,⟨over z,(over_norm z).trans_lt hz,rfl⟩,by rw [h,over_over]⟩

theorem Reversible.flexible {X : Type} [TopologicalSpace X] [ConnectedSpace X]
    (r : Reversible X) (hX : Surface X) : Flexible X := by
  obtain ⟨p,c,h⟩ := r
  exact flexible_of_reverse hX p c (turned_core h) fun z => by rw [h,over_rim]

lemma Reversible.congr {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (r : Reversible X) (e : X ≃ₜ Y) : Reversible Y := by
  obtain ⟨p,c,h⟩ := r
  refine ⟨⟨e ∘ p.map,e.isEmbedding.comp p.embedding,by
    rw [image_comp]; exact e.isOpenMap _ p.openCore⟩,(e.symm.trans c).trans e,fun z => ?_⟩
  change e (c (e.symm (e (p.map z)))) = e (p.map (over z))
  rw [e.symm_apply_apply,h]

/-- A small disc on the real axis of a disc. -/
def spot (s : ℝ) (hs : |s| = 1/2) (z : Chapter01.Disc) : Chapter01.Disc :=
  ⟨(1/4:ℂ)*z.val+(s:ℂ),by
    rw [mem_closedBall_zero_iff]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,hs]
    have := mem_closedBall_zero_iff.mp z.2
    norm_num; linarith⟩

lemma spot_over (s hs z) : over (spot s hs z) = spot s hs (over z) := Subtype.ext (by
  change conj ((1/4:ℂ)*z.val+(s:ℂ)) = (1/4:ℂ)*conj z.val+(s:ℂ)
  rw [map_add,map_mul,Complex.conj_ofReal,map_div₀,map_one,map_ofNat])

lemma spot_image (s hs) : spot s hs '' {z | ‖z.val‖ < 1} = {w | ‖w.val-(s:ℂ)‖ < 1/4} := by
  ext w
  constructor
  · rintro ⟨z,hz,rfl⟩
    change ‖(1/4:ℂ)*z.val+(s:ℂ)-(s:ℂ)‖ < 1/4
    rw [add_sub_cancel_right,norm_mul]
    change ‖z.val‖ < 1 at hz
    norm_num; linarith
  · intro h
    change ‖w.val-(s:ℂ)‖ < 1/4 at h
    have n : ‖(4:ℂ)*(w.val-(s:ℂ))‖ < 1 := by rw [norm_mul]; norm_num; linarith
    exact ⟨⟨_,mem_closedBall_zero_iff.mpr n.le⟩,n,Subtype.ext (by
      change (1/4:ℂ)*((4:ℂ)*(w.val-(s:ℂ)))+(s:ℂ) = w.val; ring)⟩

/-- The part of a disc over a small disc on its real axis. -/
def Patch.spot {X : Type} [TopologicalSpace X] (p : Patch X) (s : ℝ) (hs : |s| = 1/2) : Patch X where
  map := p.map ∘ Chapter04.spot s hs
  embedding := by
    refine p.embedding.comp (Continuous.isClosedEmbedding ?_ ?_).isEmbedding
    · unfold Chapter04.spot; fun_prop
    · intro z w h
      exact Subtype.ext (mul_left_cancel₀ (by norm_num : (1/4:ℂ) ≠ 0)
        (add_right_cancel (congrArg Subtype.val h)))
  openCore := by
    rw [image_comp,spot_image]
    have o : IsOpen {w : Chapter01.Disc | ‖w.val-(s:ℂ)‖ < 1/4} :=
      isOpen_lt (by fun_prop) continuous_const
    obtain ⟨V,oV,hV⟩ := p.embedding.isOpen_iff.mp o
    convert p.openCore.inter oV using 1
    ext x
    constructor
    · rintro ⟨w,hw,rfl⟩
      refine ⟨⟨w,?_,rfl⟩,?_⟩
      · change ‖w.val‖ < 1
        change ‖w.val-(s:ℂ)‖ < 1/4 at hw
        have := norm_add_le (w.val-(s:ℂ)) (s:ℂ)
        rw [sub_add_cancel,Complex.norm_real,Real.norm_eq_abs,hs] at this
        linarith
      · rw [← hV] at hw; exact hw
    · rintro ⟨⟨w,-,rfl⟩,h⟩
      exact ⟨w,by rw [← hV]; exact h,rfl⟩

lemma spots_apart {X : Type} [TopologicalSpace X] (p : Patch X) {s t : ℝ} (hs ht)
    (st : 1/2 < |s-t|) : Disjoint (range (p.spot s hs).map) (range (p.spot t ht).map) := by
  refine disjoint_left.mpr ?_
  rintro _ ⟨z,rfl⟩ ⟨w,h⟩
  have h : (1/4:ℂ)*w.val+(t:ℂ) = (1/4:ℂ)*z.val+(s:ℂ) :=
    congrArg Subtype.val (p.embedding.injective h)
  have k : ((s-t:ℝ):ℂ) = (1/4:ℂ)*(w.val-z.val) := by push_cast; linear_combination -h
  have n := congrArg norm k
  rw [Complex.norm_real,Real.norm_eq_abs,norm_mul] at n
  have := norm_sub_le w.val z.val
  have hz := mem_closedBall_zero_iff.mp z.2
  have hw := mem_closedBall_zero_iff.mp w.2
  norm_num at n
  linarith

/-- A connected sum made along discs which are both turned over is itself reversible. -/
theorem reversible_sum {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (hX : Surface X)
    (hY : Surface Y) (rX : Reversible X) (rY : Reversible Y) :
    ∃ (p : Patch X) (q : Patch Y),
      Reversible (ConnectedSum hX hY p q (Homeomorph.refl _)) := by
  letI := hX.1
  letI := hY.1
  obtain ⟨p,c,hc⟩ := rX
  obtain ⟨q,d,hd⟩ := rY
  have h1 : |(1/2:ℝ)| = 1/2 := abs_of_pos (by norm_num)
  have h2 : |(-(1/2):ℝ)| = 1/2 := by rw [abs_neg]; exact h1
  let p₁ := p.spot (1/2) h1
  let p₂ := p.spot (-(1/2)) h2
  let q₁ := q.spot (1/2) h1
  have cp (z) : c (p₁.map z) = p₁.map (over z) := (hc _).trans (congrArg p.map (spot_over _ _ z))
  have cp' (z) : c (p₂.map z) = p₂.map (over z) := (hc _).trans (congrArg p.map (spot_over _ _ z))
  have cq (z) : d (q₁.map z) = q₁.map (over z) := (hd _).trans (congrArg q.map (spot_over _ _ z))
  have ap : Disjoint (range p₂.map) (range p₁.map) :=
    spots_apart p h2 h1 (by rw [abs_of_neg] <;> norm_num)
  let E : p₁.rest ≃ₜ p₁.rest := (c.image _).trans (Homeomorph.setCongr (by
    rw [image_compl_eq c.bijective,turned_core cp]))
  let F : q₁.rest ≃ₜ q₁.rest := (d.image _).trans (Homeomorph.setCongr (by
    rw [image_compl_eq d.bijective,turned_core cq]))
  have s := summed hX hY p₁ q₁ (Homeomorph.refl _)
  obtain ⟨f,hf⟩ := s.same_on s (E.sumCongr F) (Equiv.inv Circle)
    (fun z => congrArg Sum.inl (Subtype.ext ((cp _).trans (by rw [over_rim]; rfl))))
    (fun z => congrArg Sum.inr (Subtype.ext ((cq _).trans (by rw [over_rim]; rfl))))
  have out (z) : p₂.map z ∈ p₁.coreᶜ := fun h =>
    disjoint_left.mp ap ⟨z,rfl⟩ (p₁.core_range h)
  let m : Chapter01.Disc → p₁.rest ⊕ q₁.rest := fun z => .inl ⟨p₂.map z,out z⟩
  have hm : IsEmbedding m := IsEmbedding.inl.comp (p₂.embedding.codRestrict p₁.coreᶜ out)
  have om : IsOpen (m '' {z | ‖z.val‖ < 1}) := by
    have : m '' {z | ‖z.val‖ < 1} = Sum.inl '' (Subtype.val ⁻¹' p₂.core) := by
      ext x
      constructor
      · rintro ⟨z,hz,rfl⟩; exact ⟨_,⟨z,hz,rfl⟩,rfl⟩
      · rintro ⟨⟨_,hx⟩,⟨z,hz,rfl⟩,rfl⟩; exact ⟨z,hz,rfl⟩
    rw [this]
    exact isOpenMap_inl _ (p₂.openCore.preimage continuous_subtype_val)
  have off (w z) : m w ≠ .inl (p₁.edge z) ∧
      m w ≠ .inr (q₁.edge ((Homeomorph.refl Circle) z)) :=
    ⟨fun k => disjoint_left.mp ap ⟨w,rfl⟩
      ⟨Chapter01.rim z,(congrArg Subtype.val (Sum.inl_injective k)).symm⟩,Sum.inl_ne_inr⟩
  refine ⟨p₁,q₁,s.patch m hm om off,f,fun z => ?_⟩
  refine (hf _).trans ?_
  exact congrArg (Quotient.mk _) (congrArg Sum.inl (Subtype.ext (cp' z)))

/-- Every connected sum of connected reversible surfaces is reversible. -/
theorem Reversible.sum {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [ConnectedSpace X]
    [ConnectedSpace Y] (hX : Surface X) (hY : Surface Y) (rX : Reversible X) (rY : Reversible Y)
    (p : Patch X) (q : Patch Y) (φ : Circle ≃ₜ Circle) :
    Reversible (ConnectedSum hX hY p q φ) := by
  obtain ⟨p',q',r⟩ := reversible_sum hX hY rX rY
  obtain ⟨e⟩ := sum_unique hX hY hX hY (rY.flexible hY) (.refl _) (.refl _) p' q' (.refl _) p q φ
  exact r.congr e

/-- Adding `Y` to `X` is the same as adding `X` to `Y`. -/
theorem sum_comm {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (hX : Surface X)
    (hY : Surface Y) (p : Patch X) (q : Patch Y) (φ : Circle ≃ₜ Circle) :
    Nonempty (ConnectedSum hX hY p q φ ≃ₜ ConnectedSum hY hX q p φ.symm) :=
  (summed hX hY p q φ).same (summed hY hX q p φ.symm).swap (Homeomorph.sumComm _ _) φ.toEquiv
    (fun z => congrArg (fun z => Sum.inr (p.edge z)) (φ.symm_apply_apply z).symm) fun _ => rfl

lemma sphere_reversible : Reversible Chapter01.Globe := by
  let b : ℂ × ℝ ≃ₜ ℂ × ℝ := Complex.conjCLE.toHomeomorph.prodCongr (Homeomorph.refl ℝ)
  have r : b '' Chapter01.shell = Chapter01.shell := by
    have sub {x : ℂ × ℝ} (h : x ∈ Chapter01.shell) : b x ∈ Chapter01.shell := by
      change Complex.normSq (conj x.1)+x.2^2 = 1
      rw [Complex.normSq_conj]; exact h
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩; exact sub hy
    · exact fun h => ⟨_,sub h,Prod.ext (Complex.conj_conj _) rfl⟩
  refine ⟨capPatch 1 (one_pow 2),(b.image _).trans (Homeomorph.setCongr r),fun z =>
    Subtype.ext (Prod.ext ?_ ?_)⟩
  · change conj (((latitude (1/2) : ℝ) : ℂ)*z.val) = ((latitude (1/2) : ℝ) : ℂ)*conj z.val
    rw [map_mul,Complex.conj_ofReal]
  · change (1:ℝ)*Real.sqrt (1-Complex.normSq (((latitude (1/2) : ℝ) : ℂ)*z.val)) =
      1*Real.sqrt (1-Complex.normSq (((latitude (1/2) : ℝ) : ℂ)*conj z.val))
    rw [Complex.normSq_mul,Complex.normSq_mul,Complex.normSq_conj]

lemma plane_reversible : Reversible ProjectivePlane := by
  obtain ⟨c,hc⟩ := mirror_plane
  refine ⟨middle,c,fun z => hc _ _ ?_⟩
  change (1/2:ℂ)*conj z.val = conj ((1/2:ℂ)*z.val)
  rw [map_mul,map_div₀,map_one,map_ofNat]

lemma torus_reversible : Reversible Torus := by
  let g : ℂ → Torus := fun z => (Circle.exp z.re,Circle.exp z.im)
  have og : IsOpenMap g := (isLocalHomeomorph_circleExp.isOpenMap.prodMap
    isLocalHomeomorph_circleExp.isOpenMap).comp Complex.equivRealProdCLM.toHomeomorph.isOpenMap
  have cg : Continuous g := by fun_prop
  have close {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) (h : Circle.exp x = Circle.exp y) : x = y := by
    obtain ⟨m,hm⟩ := Circle.exp_eq_exp.mp h
    have pi := Real.pi_gt_three
    have a := abs_le.mp hx
    have b := abs_le.mp hy
    have m1 : (m:ℝ) < 1 := by nlinarith
    have m2 : (-1:ℝ) < m := by nlinarith
    have m1 : m < 1 := by exact_mod_cast m1
    have m2 : -1 < m := by exact_mod_cast m2
    obtain rfl : m = 0 := by omega
    simpa using hm
  refine ⟨⟨fun z => g z.val,?_,?_⟩,(Homeomorph.refl Circle).prodCongr (.inv Circle),fun z => ?_⟩
  · refine (Continuous.isClosedEmbedding (by fun_prop) fun z w h => Subtype.ext ?_).isEmbedding
    have hz := mem_closedBall_zero_iff.mp z.2
    have hw := mem_closedBall_zero_iff.mp w.2
    exact Complex.ext
      (close ((Complex.abs_re_le_norm _).trans hz) ((Complex.abs_re_le_norm _).trans hw)
        (congrArg Prod.fst h))
      (close ((Complex.abs_im_le_norm _).trans hz) ((Complex.abs_im_le_norm _).trans hw)
        (congrArg Prod.snd h))
  · convert og _ (isOpen_ball (x := (0:ℂ)) (ε := 1)) using 1
    ext x
    constructor
    · rintro ⟨z,hz,rfl⟩; exact ⟨z.val,mem_ball_zero_iff.mpr hz,rfl⟩
    · rintro ⟨z,hz,rfl⟩
      exact ⟨⟨z,ball_subset_closedBall hz⟩,mem_ball_zero_iff.mp hz,rfl⟩
  · refine Prod.ext ?_ ?_
    · change Circle.exp z.val.re = Circle.exp (conj z.val).re
      rw [Complex.conj_re]
    · change (Circle.exp z.val.im)⁻¹ = Circle.exp (conj z.val).im
      rw [Complex.conj_im,Circle.exp_neg]

end
end Kinsey.TopologyOfSurfaces.Chapter04
