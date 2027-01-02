import Kinsey.TopologyOfSurfaces.Chapter11.CutPieces

/-! Figures 11.14 and 11.15: a disc opened along edges or tubes which join
small discs inside it to its boundary. -/

namespace Kinsey.TopologyOfSurfaces.Chapter11.Cuts
open Chapter02 Chapter10 Counting Metric Set Topology
noncomputable section

variable {m : ℕ}

/-- An edge from a set `P` to the boundary of `D`, meeting each only at an end. -/
def Joins {X : Type*} [TopologicalSpace X] (A P D : Set X) : Prop :=
  ∃ f : C(unitInterval,X), Function.Injective f ∧ range f = A ∧ f 0 ∈ P ∧ f 1 ∈ frontier D ∧
    (∀ t, 0 < t → f t ∉ P) ∧ ∀ t, t < 1 → f t ∈ interior D

lemma packed {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y] {B U : Set X}
    (hB : IsCompact B) {f : X → Y} (hf : Continuous f) (inj : InjOn f B) (h : U ⊆ B) :
    Nonempty (U ≃ₜ f '' U) := by
  haveI := isCompact_iff_compactSpace.mp hB
  have e : IsClosedEmbedding fun x : B => f x :=
    (hf.comp continuous_subtype_val).isClosedEmbedding inj.injective
  have g := e.isEmbedding.comp (IsEmbedding.inclusion h)
  exact ⟨g.toHomeomorph.trans (Homeomorph.setCongr (image_eq_range f U).symm)⟩

lemma ball_models : Nonempty (Inner (Point (m+1)) ≃ₜ ball (0 : Space m) 1) ∧
    Nonempty (Ball m ≃ₜ Round (Point (m+1))) := by
  obtain ⟨L,norm,-⟩ := upright (m := m) ∅
  have a : L.toHomeomorph '' ball 0 1 = Inner _ := by
    ext p
    rw [Homeomorph.image_eq_preimage_symm,mem_preimage,mem_ball_zero_iff]
    change ‖L.symm p‖ < 1 ↔ ‖p.1‖^2+p.2^2 < 1
    have := norm (L.symm p)
    rw [L.apply_symm_apply] at this
    rw [← this]
    constructor <;> intro <;> nlinarith [norm_nonneg (L.symm p)]
  have b : L.toHomeomorph '' closedBall 0 1 = Round _ := by
    ext p
    rw [Homeomorph.image_eq_preimage_symm,mem_preimage,mem_closedBall_zero_iff]
    change ‖L.symm p‖ ≤ 1 ↔ ‖p.1‖^2+p.2^2 ≤ 1
    have := norm (L.symm p)
    rw [L.apply_symm_apply] at this
    rw [← this]
    constructor <;> intro <;> nlinarith [norm_nonneg (L.symm p)]
  exact ⟨⟨((L.toHomeomorph.image _).trans (Homeomorph.setCongr a)).symm⟩,
    ⟨(L.toHomeomorph.image _).trans (Homeomorph.setCongr b)⟩⟩

/-- A convex body in the coordinates is a closed ball. -/
lemma body {B : Set (Point (m+1) × ℝ)} (hc : Convex ℝ B) (hk : IsCompact B)
    (hi : (interior B).Nonempty) : Nonempty (Ball m ≃ₜ B) := by
  obtain ⟨L,-,-⟩ := upright (m := m) ∅
  have k := hk.image L.symm.continuous
  have i : (interior (L.symm '' B)).Nonempty := by
    have := L.symm.toHomeomorph.image_interior B
    exact (this ▸ hi.image _ : (interior (L.symm.toHomeomorph '' B)).Nonempty)
  obtain ⟨g,-,hg,-⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    (hc.linear_image L.symm.toLinearEquiv.toLinearMap) i k.isBounded
  have hg' : g '' (L.symm '' B) = closedBall 0 1 := by
    rw [← hg]; congr 1; exact k.isClosed.closure_eq.symm
  exact ⟨((L.symm.toHomeomorph.image B).trans
    ((g.image (L.symm '' B)).trans (Homeomorph.setCongr hg'))).symm⟩

lemma tall_round {p : Point (m+1) × ℝ} (hp : p ∈ Tall _) : stretch p ∈ Round _ := by
  have c := cap_nonneg p.1
  exact round_iff.mpr ⟨hp.1.le,by
    change -cap p.1 ≤ cap p.1*p.2; nlinarith [hp.2.1],
    by
    change cap p.1*p.2 ≤ cap p.1; nlinarith [hp.2.2]⟩

lemma tall_compact {B : Set (Point (m+1) × ℝ)} (hB : IsClosed B) (h : B ⊆ Tall _) :
    IsCompact B :=
  ((isCompact_closedBall (0 : Point (m+1)) 1).prod (isCompact_Icc (a := (-1 : ℝ))
    (b := 1))).of_isClosed_subset hB fun _ hp =>
      ⟨mem_closedBall_zero_iff.mpr (h hp).1.le,(h hp).2⟩

lemma cyl_tall : Cyl (Point (m+1)) ⊆ Tall _ := fun _ h => ⟨h.1,h.2.1.le,h.2.2.le⟩

lemma unrolled (A : Set (Point (m+1) × ℝ)) :
    Inner _ ∩ {p | relax p ∈ A} = stretch '' (Cyl _ ∩ A) := by
  ext p
  constructor
  · exact fun h => ⟨_,⟨relax_cyl h.1,h.2⟩,stretch_relax (inner_iff.mp h.1).1⟩
  · rintro ⟨z,hz,rfl⟩
    refine ⟨(stretch_inner hz.1.1).mpr hz.1.2,?_⟩
    change relax (stretch z) ∈ A
    rw [relax_stretch hz.1.1]; exact hz.2

/-- Cylinder coordinates on the disc. -/
def drawn (K : Point (m+1) × ℝ → Space m) (p : Point (m+1) × ℝ) : Space m := K (stretch p)

namespace Layout
variable {D : Set (Space m)} {S : Finset (Space m)} {K : Point (m+1) × ℝ → Space m}
  {c : Space m → Point (m+1) × ℝ} (l : Layout D S K c)
include l

lemma drawn_cont : Continuous (drawn K) := l.cont.comp stretch_cont
lemma drawn_inj : InjOn (drawn K) (Tall _) := fun _ hp _ hq h =>
  stretch_inj hp.1 (l.inj (tall_round hp) (tall_round hq) h)
lemma drawn_mem {p} (hp : p ∈ Tall _) : drawn K p ∈ D :=
  l.onto ▸ mem_image_of_mem K (tall_round hp)
lemma drawn_cyl : drawn K '' Cyl _ = interior D := by
  rw [← l.inner]
  have := unrolled (m := m) univ
  simp only [mem_univ,setOf_true,inter_univ] at this
  rw [this,image_image]; rfl
lemma drawn_in {p} (hp : p ∈ Cyl _) : drawn K p ∈ interior D :=
  l.drawn_cyl ▸ mem_image_of_mem _ hp
lemma drawn_top {p} (hp : p ∈ Tall _) (h : p.2 = 1) : drawn K p ∈ frontier D := by
  rw [l.frontier_eq]
  refine mem_image_of_mem K ⟨tall_round hp,fun i => ?_⟩
  exact (((stretch_inner hp.1).mp i).2).ne h
lemma top_of {p} (hp : p ∈ Tall _) (h : -1 < p.2) (f : drawn K p ∈ frontier D) : p.2 = 1 := by
  by_contra n
  exact f.2 (l.drawn_in ⟨hp.1,h,lt_of_le_of_ne hp.2.2 n⟩)

lemma removed {X : Set (Point (m+1) × ℝ)} (h : X ⊆ Tall _) :
    drawn K '' (Cyl _ \ X) = interior D \ drawn K '' X := by
  ext x
  constructor
  · rintro ⟨p,hp,rfl⟩
    refine ⟨l.drawn_in hp.1,?_⟩
    rintro ⟨z,hz,e⟩
    exact hp.2 (l.drawn_inj (h hz) (cyl_tall hp.1) e ▸ hz)
  · rintro ⟨a,b⟩
    rw [← l.drawn_cyl] at a
    obtain ⟨p,hp,rfl⟩ := a
    exact ⟨p,⟨hp,fun z => b (mem_image_of_mem _ z)⟩,rfl⟩

lemma drawn_body {B : Set (Point (m+1) × ℝ)} (hc : Convex ℝ B) (hk : IsClosed B)
    (h : B ⊆ Tall _) (hi : (interior B).Nonempty) : Nonempty (Ball m ≃ₜ drawn K '' B) := by
  have k := tall_compact hk h
  obtain ⟨a⟩ := body hc k hi
  obtain ⟨b⟩ := packed k l.drawn_cont (l.drawn_inj.mono h) subset_rfl
  exact ⟨a.trans b⟩

/-- A horizontal plate is a disc of one dimension less. -/
lemma plate (q : Point (m+1)) {R t : ℝ} (hR : 0 < R)
    (h : {p : Point (m+1) × ℝ | ‖p.1-q‖ ≤ R ∧ p.2 = t} ⊆ Tall _) :
    Nonempty (Solid (m+1) ≃ₜ drawn K '' {p | ‖p.1-q‖ ≤ R ∧ p.2 = t}) := by
  let g (y : Point (m+1)) : Point (m+1) × ℝ := (q+R • y,t)
  have gc : Continuous g := by fun_prop
  have im : g '' closedBall 0 1 = {p | ‖p.1-q‖ ≤ R ∧ p.2 = t} := by
    ext p
    constructor
    · rintro ⟨y,hy,rfl⟩
      refine ⟨?_,rfl⟩
      change ‖q+R • y-q‖ ≤ R
      rw [add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hR.le]
      exact mul_le_of_le_one_right hR.le (mem_closedBall_zero_iff.mp hy)
    · rintro ⟨a,b⟩
      refine ⟨R⁻¹ • (p.1-q),?_,Prod.ext ?_ b.symm⟩
      · rw [mem_closedBall_zero_iff,norm_smul,norm_inv,Real.norm_of_nonneg hR.le]
        rwa [inv_mul_le_iff₀ hR,mul_one]
      · change q+R • R⁻¹ • (p.1-q) = p.1
        rw [smul_inv_smul₀ hR.ne',add_sub_cancel]
  have gi : InjOn (drawn K ∘ g) (closedBall 0 1) := by
    intro a ha b hb e
    have := l.drawn_inj (h (im ▸ mem_image_of_mem g ha)) (h (im ▸ mem_image_of_mem g hb)) e
    exact smul_right_injective _ hR.ne' (add_left_cancel (Prod.ext_iff.mp this).1)
  obtain ⟨e⟩ := packed (isCompact_closedBall _ _) (l.drawn_cont.comp gc) gi subset_rfl
  exact ⟨e.trans (Homeomorph.setCongr (by rw [image_comp,im]))⟩

lemma rod_joins {q : Point (m+1)} {h r : ℝ} {B : Set (Point (m+1) × ℝ)} (hB : B ⊆ Tall _)
    (hq : ‖q‖ < 1) (lo : -1 < h+r) (hi : h+r < 1) (start : (q,h+r) ∈ B)
    (top : ∀ p ∈ B, p.2 ≤ h+r) : Joins (drawn K '' rod q h r) (drawn K '' B) D := by
  let g (t : unitInterval) : Point (m+1) × ℝ := (q,h+r+t.val*(1-(h+r)))
  have gc : Continuous g := by fun_prop
  have pos : 0 < 1-(h+r) := by linarith
  have gt (t) : g t ∈ Tall _ := ⟨hq,by
    change -1 ≤ h+r+t.val*(1-(h+r))
    nlinarith [mul_nonneg t.2.1 pos.le],by
    change h+r+t.val*(1-(h+r)) ≤ 1
    nlinarith [t.2.2]⟩
  refine ⟨⟨drawn K ∘ g,l.drawn_cont.comp gc⟩,?_,?_,?_,?_,?_,?_⟩
  · intro a b e
    have := (Prod.ext_iff.mp (l.drawn_inj (gt a) (gt b) e)).2
    exact Subtype.ext (mul_right_cancel₀ pos.ne' (add_left_cancel this))
  · change range (drawn K ∘ g) = _
    rw [range_comp]
    congr 1
    ext p
    constructor
    · rintro ⟨t,rfl⟩
      exact ⟨rfl,le_add_of_nonneg_right (mul_nonneg t.2.1 pos.le),(gt t).2.2⟩
    · rintro ⟨a,b,d⟩
      refine ⟨⟨(p.2-(h+r))/(1-(h+r)),div_nonneg (by linarith) pos.le,
        (div_le_one pos).mpr (by linarith)⟩,Prod.ext a.symm ?_⟩
      change h+r+(p.2-(h+r))/(1-(h+r))*(1-(h+r)) = p.2
      rw [div_mul_cancel₀ _ pos.ne']; ring
  · refine ⟨_,start,congrArg (drawn K) (Prod.ext rfl ?_)⟩
    change h+r = h+r+(0 : ℝ)*_
    ring
  · refine l.drawn_top (gt 1) ?_
    change h+r+(1 : ℝ)*(1-(h+r)) = 1
    ring
  · rintro t ht ⟨p,hp,e⟩
    have := l.drawn_inj (hB hp) (gt t) e
    have a := top p hp
    rw [this] at a
    change h+r+t.val*(1-(h+r)) ≤ h+r at a
    have := mul_pos (show (0 : ℝ) < t.val from ht) pos
    linarith
  · intro t ht
    refine l.drawn_in ⟨hq,?_,?_⟩
    · change -1 < h+r+t.val*(1-(h+r))
      nlinarith [mul_nonneg t.2.1 pos.le]
    · change h+r+t.val*(1-(h+r)) < 1
      nlinarith [show t.val < (1 : ℝ) from ht]

/-- A point left by an upward or downward move lies on the boundary. -/
lemma rim_of {B : Set (Point (m+1) × ℝ)} {p : Point (m+1) × ℝ} (hp : p ∈ B) (s : ℝ)
    (h : ∀ᶠ a in 𝓝[>] (0 : ℝ), (p.1,p.2+a*s) ∈ Tall _ \ B) (hB : B ⊆ Tall _) :
    drawn K p ∈ frontier (drawn K '' B) := by
  rw [frontier_eq_closure_inter_closure]
  refine ⟨subset_closure (mem_image_of_mem _ hp),?_⟩
  have cont : Continuous fun a : ℝ => drawn K (p.1,p.2+a*s) :=
    l.drawn_cont.comp (by fun_prop)
  have t : Filter.Tendsto (fun a : ℝ => drawn K (p.1,p.2+a*s)) (𝓝[>] 0) (𝓝 (drawn K p)) := by
    have := (cont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    rwa [zero_mul,add_zero] at this
  refine mem_closure_of_tendsto t (h.mono fun a ha => ?_)
  rintro ⟨z,hz,e⟩
  exact ha.2 (l.drawn_inj (hB hz) ha.1 e ▸ hz)

lemma images_apart {A B : Set (Point (m+1) × ℝ)} (ha : A ⊆ Tall _) (hb : B ⊆ Tall _)
    (h : ∀ p, p ∈ A → p ∈ B → False) : Disjoint (drawn K '' A) (drawn K '' B) := by
  rw [disjoint_left]
  rintro _ ⟨p,hp,rfl⟩ ⟨z,hz,e⟩
  exact h p hp (l.drawn_inj (hb hz) (ha hp) e ▸ hz)

end Layout
end
end Kinsey.TopologyOfSurfaces.Chapter11.Cuts
