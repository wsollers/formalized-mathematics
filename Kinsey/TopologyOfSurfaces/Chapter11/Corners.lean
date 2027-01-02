import Kinsey.TopologyOfSurfaces.Chapter11.Smooth
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Figure 11.17: the round sphere and the surfaces of the tetrahedron and of the cube. All three
are homeomorphic. A diffeomorphism preserves the points at which every curve in the surface has
velocity zero, and the three surfaces have none, four and eight of them. -/

namespace Kinsey.TopologyOfSurfaces.Chapter11
open Chapter02 Set Filter Metric
open scoped ContDiff Topology RealInnerProductSpace
noncomputable section

/-- The points of a set at which every curve in the set has velocity zero. -/
def corners {N : ℕ} (M : Set (Point N)) : Set M := {p | ∀ w ∈ velocities M p.val, w = 0}

lemma corner_go {m n : ℕ} {A : Set (Point m)} {B : Set (Point n)} (e : A ≃ₜ B)
    (he : SmoothAlong fun x => (e x).val) (hs : SmoothAlong fun y => (e.symm y).val) {p : A}
    (hp : p ∈ corners A) : e p ∈ corners B := by
  rintro w ⟨γ,g0,hγ,hB⟩
  obtain ⟨F,dF,eF⟩ := he p
  obtain ⟨G,dG,eG⟩ := hs (e p)
  have back : ∀ᶠ y in 𝓝 (e p), F (e.symm y).val = y.val := by
    have c : Tendsto e.symm (𝓝 (e p)) (𝓝 p) := by
      have := e.symm.continuous.tendsto (e p)
      rwa [e.symm_apply_apply] at this
    filter_upwards [c.eventually eF] with y hy
    rw [hy,e.apply_symm_apply]
  obtain ⟨U,hU,sub⟩ := (mem_nhds_subtype _ _ _).mp (eG.and back)
  have near : ∀ᶠ t in 𝓝 (0:ℝ), γ t ∈ U := hγ.continuousAt.eventually (by rwa [g0])
  have good : ∀ᶠ t in 𝓝 (0:ℝ), G (γ t) ∈ A ∧ F (G (γ t)) = γ t := by
    filter_upwards [hB,near] with t h1 h2
    have k := sub (show (⟨γ t,h1⟩ : B) ∈ _ from h2)
    have k1 : G (γ t) = (e.symm ⟨γ t,h1⟩).val := k.1
    exact ⟨k1 ▸ (e.symm _).2,by rw [k1]; exact k.2⟩
  have gp : G (e p).val = p.val := eG.self_of_nhds.trans (congrArg Subtype.val (e.symm_apply_apply p))
  have d1 := ((dG.differentiableAt (by simp)).hasFDerivAt).comp_hasDerivAt_of_eq 0 hγ g0.symm
  have z := hp _ ⟨G ∘ γ,by simp [g0,gp],d1,good.mono fun _ h => h.1⟩
  rw [z] at d1
  have d2 := ((dF.differentiableAt (by simp)).hasFDerivAt).comp_hasDerivAt_of_eq 0 d1
    (by simp [g0,gp])
  rw [map_zero] at d2
  exact hγ.unique (d2.congr_of_eventuallyEq (good.mono fun _ h => h.2.symm))

/-- A diffeomorphism matches the corners. -/
theorem corners_same {m n : ℕ} {A : Set (Point m)} {B : Set (Point n)} {g : A → B}
    (h : AmbientDiffeomorphism g) : (corners A).ncard = (corners B).ncard := by
  obtain ⟨e,-,he,hs⟩ := h
  rw [← ncard_image_of_injective _ e.injective]
  congr 1
  ext y; constructor
  · rintro ⟨x,hx,rfl⟩; exact corner_go e he hs hx
  · exact fun hy => ⟨e.symm y,corner_go e.symm hs he hy,e.apply_symm_apply y⟩

section Polyhedra
variable {ι : Type} (φ : ι → Point 3 →L[ℝ] ℝ)

/-- A solid with flat faces around the origin. -/
def block : Set (Point 3) := {p | ∀ k, 0 ≤ 1 + φ k p}
/-- Its surface. -/
def shellOf : Set (Point 3) := {p | p ∈ block φ ∧ ∃ k, 1 + φ k p = 0}

lemma block_closed : IsClosed (block φ) := by
  have : block φ = ⋂ k, {p | 0 ≤ 1 + φ k p} := by ext; simp [block]
  rw [this]
  exact isClosed_iInter fun k => isClosed_le continuous_const (by fun_prop)

lemma block_convex : Convex ℝ (block φ) := by
  intro a ha b hb s t hs ht st k
  have := add_nonneg (mul_nonneg hs (ha k)) (mul_nonneg ht (hb k))
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  nlinarith

variable [Finite ι]

lemma block_inner : {p | ∀ k, 0 < 1 + φ k p} ⊆ interior (block φ) := by
  refine interior_maximal (fun p hp k => (hp k).le) ?_
  have : {p | ∀ k, 0 < 1 + φ k p} = ⋂ k, {p | 0 < 1 + φ k p} := by ext; simp
  rw [this]
  exact isOpen_iInter_of_finite fun k => isOpen_lt continuous_const (by fun_prop)

theorem block_frontier : frontier (block φ) = shellOf φ := by
  rw [(block_closed φ).frontier_eq]
  ext p; constructor
  · rintro ⟨h,n⟩
    refine ⟨h,?_⟩
    by_contra! c
    exact n (block_inner φ fun k => lt_of_le_of_ne (h k) (c k).symm)
  · rintro ⟨h,k,hk⟩
    refine ⟨h,fun n => ?_⟩
    have c : Tendsto (fun t : ℝ => (1+t) • p) (𝓝 0) (𝓝 p) := by
      have : Continuous fun t : ℝ => (1+t) • p := by fun_prop
      simpa using this.tendsto 0
    obtain ⟨r,r0,hr⟩ := Metric.eventually_nhds_iff.mp (c.eventually (mem_interior_iff_mem_nhds.mp n))
    have := hr (y := r/2) (by rw [dist_zero_right,Real.norm_of_nonneg (half_pos r0).le]; exact half_lt_self r0) k
    rw [map_smul,smul_eq_mul] at this
    nlinarith

theorem shell_round (bd : Bornology.IsBounded (block φ)) :
    Nonempty (shellOf φ ≃ₜ sphere (0 : Point 3) 1) := by
  have ne : (interior (block φ)).Nonempty := ⟨0,block_inner φ fun k => by simp⟩
  obtain ⟨h,-,-,hf⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    (block_convex φ) ne bd
  rw [block_frontier] at hf
  exact ⟨(h.image _).trans (Homeomorph.setCongr hf)⟩

/-- Curves in the surface can leave a point exactly in the directions common to all faces there. -/
theorem shell_corner (p : shellOf φ) :
    p ∈ corners (shellOf φ) ↔ ∀ w, (∀ k, 1 + φ k p.val = 0 → φ k w = 0) → w = 0 := by
  constructor
  · intro h w hw
    refine h w ⟨fun t => p.val + t • w,by simp,?_,?_⟩
    · simpa using (((hasDerivAt_id' (0:ℝ)).smul_const w).const_add p.val)
    · have pos : ∀ k, ∀ᶠ t in 𝓝 (0:ℝ), 0 ≤ 1 + φ k (p.val + t • w) := by
        intro k
        by_cases z : 1 + φ k p.val = 0
        · refine Eventually.of_forall fun t => ?_
          rw [map_add,map_smul,hw k z,smul_zero,add_zero,z]
        · have c : Continuous fun t : ℝ => 1 + φ k (p.val + t • w) := by fun_prop
          refine (c.continuousAt.eventually_const_lt (u := 0) ?_).mono fun _ h => h.le
          simpa using lt_of_le_of_ne (p.2.1 k) (Ne.symm z)
      obtain ⟨k,hk⟩ := p.2.2
      filter_upwards [eventually_all.mpr pos] with t ht
      exact ⟨ht,k,by rw [map_add,map_smul,hw k hk,smul_zero,add_zero,hk]⟩
  · rintro h w ⟨γ,g0,hγ,hB⟩
    refine h w fun k hk => ?_
    have d := ((φ k).hasFDerivAt.comp_hasDerivAt 0 hγ).const_add 1
    refine IsLocalMin.hasDerivAt_eq_zero (f := fun t => 1 + (φ k ∘ γ) t) ?_ d
    filter_upwards [hB] with t ht
    change 1 + φ k (γ 0) ≤ 1 + φ k (γ t)
    rw [g0,hk]; exact ht.1 k

end Polyhedra

/-- The corners of a regular tetrahedron. -/
def peak : Fin 4 → Point 3 := ![!₂[1,1,1],!₂[1,-1,-1],!₂[-1,1,-1],!₂[-1,-1,1]]

def tetraForm (k : Fin 4) : Point 3 →L[ℝ] ℝ := innerSL ℝ (peak k)
def TetraSurface : Set (Point 3) := shellOf tetraForm

def boxForm (k : Fin 3 × Bool) : Point 3 →L[ℝ] ℝ :=
  (if k.2 then (1:ℝ) else -1) • EuclideanSpace.proj k.1
def CubeSurface : Set (Point 3) := shellOf boxForm

lemma tetra_value (k : Fin 4) (p : Point 3) :
    tetraForm k p = peak k 0 * p 0 + peak k 1 * p 1 + peak k 2 * p 2 := by
  simp [tetraForm,PiLp.inner_apply,Fin.sum_univ_three,mul_comm]

lemma box_value (i : Fin 3) (p : Point 3) : boxForm (i,true) p = p i ∧ boxForm (i,false) p = -p i := by
  simp [boxForm]

lemma box_block : block boxForm = {p | ∀ i, |p i| ≤ 1} := by
  ext p; constructor
  · intro h i
    have a := h (i,true); have b := h (i,false)
    rw [(box_value i p).1] at a; rw [(box_value i p).2] at b
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  · rintro h ⟨i,b⟩
    have := abs_le.mp (h i)
    cases b
    · rw [(box_value i p).2]; linarith
    · rw [(box_value i p).1]; linarith

/-- The cubical surface is the boundary of the solid cube. -/
theorem cube_frontier : CubeSurface = frontier {p : Point 3 | ∀ i, |p i| ≤ 1} := by
  rw [← box_block,block_frontier]; rfl

lemma tetra_forms (p : Point 3) : tetraForm 0 p = p 0 + p 1 + p 2 ∧ tetraForm 1 p = p 0 - p 1 - p 2 ∧
    tetraForm 2 p = -p 0 + p 1 - p 2 ∧ tetraForm 3 p = -p 0 - p 1 + p 2 := by
  refine ⟨?_,?_,?_,?_⟩ <;> rw [tetra_value] <;> simp [peak] <;> ring

lemma peak_form (k l : Fin 4) : tetraForm k (peak l) = if k = l then 3 else -1 := by
  rw [tetra_value]
  fin_cases k <;> fin_cases l <;> simp [peak] <;> norm_num

lemma tetra_block : block tetraForm = convexHull ℝ (range peak) := by
  apply Subset.antisymm
  · intro p hp
    have e : p = ∑ k, ((1 + tetraForm k p)/4) • peak k := by
      obtain ⟨a,b,c,d⟩ := tetra_forms p
      ext i
      fin_cases i <;> simp [Fin.sum_univ_four,a,b,c,d,peak] <;> ring
    rw [e]
    refine (convex_convexHull ℝ _).sum_mem (fun k _ => div_nonneg (hp k) (by norm_num)) ?_
      fun k _ => subset_convexHull ℝ _ (mem_range_self k)
    obtain ⟨a,b,c,d⟩ := tetra_forms p
    rw [Fin.sum_univ_four,a,b,c,d]; ring
  · refine convexHull_min ?_ (block_convex _)
    rintro _ ⟨j,rfl⟩ k
    rw [peak_form]
    split_ifs <;> norm_num

/-- The tetrahedral surface is the boundary of the solid spanned by the four corners. -/
theorem tetra_frontier : TetraSurface = frontier (convexHull ℝ (range peak)) := by
  rw [← tetra_block,block_frontier]; rfl

lemma coord_bounded {S : Set (Point 3)} (h : ∀ p ∈ S, ∀ i, |p i| ≤ 1) : Bornology.IsBounded S := by
  refine (isBounded_closedBall (x := (0 : Point 3)) (r := 2)).subset fun p hp => ?_
  rw [mem_closedBall_zero_iff,EuclideanSpace.norm_eq,Fin.sum_univ_three]
  refine Real.sqrt_le_iff.mpr ⟨by norm_num,?_⟩
  have s (i) : ‖p i‖^2 ≤ 1 := by
    rw [Real.norm_eq_abs]; exact pow_le_one₀ (abs_nonneg _) (h p hp i)
  linarith [s 0,s 1,s 2]

lemma tetra_bounded : Bornology.IsBounded (block tetraForm) := by
  rw [tetra_block]; exact isBounded_convexHull.mpr (finite_range peak).isBounded

lemma box_bounded : Bornology.IsBounded (block boxForm) :=
  coord_bounded (by rw [box_block]; exact fun p hp => hp)

theorem cube_corner (p : CubeSurface) : p ∈ corners CubeSurface ↔ ∀ i, |p.val i| = 1 := by
  refine (shell_corner boxForm p).trans ⟨fun h i => ?_,fun h w hw => ?_⟩
  · by_contra n
    have := h (EuclideanSpace.single i 1) fun ⟨j,b⟩ hj => by
      by_cases e : j = i
      · subst e
        exfalso; apply n
        cases b
        · rw [(box_value j _).2] at hj; rw [show p.val j = 1 by linarith,abs_one]
        · rw [(box_value j _).1] at hj; rw [show p.val j = -1 by linarith,abs_neg,abs_one]
      · cases b
        · rw [(box_value j _).2]; simp [e]
        · rw [(box_value j _).1]; simp [e]
    simpa using congrArg (fun v : Point 3 => v i) this
  · ext i
    rcases eq_or_eq_neg_of_abs_eq (h i) with k | k
    · have := hw (i,false) (by rw [(box_value i _).2,k]; norm_num)
      rw [(box_value i _).2] at this
      exact neg_eq_zero.mp this
    · have := hw (i,true) (by rw [(box_value i _).1,k]; norm_num)
      rwa [(box_value i _).1] at this

/-- The cube has eight corners. -/
theorem cube_corners : (corners CubeSurface).ncard = 8 := by
  let c (s : Fin 3 → Bool) : Point 3 := WithLp.toLp 2 fun i => if s i then 1 else -1
  have cv (s i) : |c s i| = 1 := by
    change |if s i then (1:ℝ) else -1| = 1
    split_ifs <;> simp
  have mem (s) : c s ∈ CubeSurface := by
    refine ⟨by rw [box_block]; exact fun i => (cv s i).le,?_⟩
    rcases eq_or_eq_neg_of_abs_eq (cv s 0) with k | k
    · exact ⟨(0,false),by rw [(box_value 0 _).2,k]; norm_num⟩
    · exact ⟨(0,true),by rw [(box_value 0 _).1,k]; norm_num⟩
  let d (s) : CubeSurface := ⟨c s,mem s⟩
  have inj : Function.Injective d := by
    intro s t h
    funext i
    have : (if s i then (1:ℝ) else -1) = if t i then 1 else -1 :=
      congrArg (fun p : CubeSurface => p.val i) h
    revert this
    cases s i <;> cases t i <;> norm_num
  have : corners CubeSurface = range d := by
    ext p; rw [cube_corner]; constructor
    · intro h
      refine ⟨fun i => decide (p.val i = 1),Subtype.ext ?_⟩
      ext i
      change (if decide (p.val i = 1) then (1:ℝ) else -1) = p.val i
      rcases eq_or_eq_neg_of_abs_eq (h i) with k | k <;> rw [k] <;> norm_num
    · rintro ⟨s,rfl⟩; exact cv s
  rw [this,← image_univ,ncard_image_of_injective _ inj,ncard_univ]
  simp

theorem tetra_corner (p : TetraSurface) : p ∈ corners TetraSurface ↔ ∃ k, p.val = peak k := by
  obtain ⟨a,b,c,d⟩ := tetra_forms p.val
  refine (shell_corner tetraForm p).trans ⟨fun h => ?_,fun ⟨k,hk⟩ w hw => ?_⟩
  · have two : ∀ k l, k ≠ l → 1 + tetraForm k p.val = 0 ∨ 1 + tetraForm l p.val = 0 := by
      intro k l kl
      by_contra! n
      have z := h (peak k - peak l) fun m hm => by
        have mk : m ≠ k := by rintro rfl; exact n.1 hm
        have ml : m ≠ l := by rintro rfl; exact n.2 hm
        rw [map_sub,peak_form,peak_form,if_neg mk,if_neg ml,sub_self]
      have := congrArg (tetraForm k) z
      rw [map_sub,peak_form,peak_form,if_pos rfl,if_neg kl,map_zero] at this
      norm_num at this
    have h01 := two 0 1 (by decide)
    have h02 := two 0 2 (by decide)
    have h03 := two 0 3 (by decide)
    have h12 := two 1 2 (by decide)
    have h13 := two 1 3 (by decide)
    have h23 := two 2 3 (by decide)
    rw [a,b] at h01; rw [a,c] at h02; rw [a,d] at h03; rw [b,c] at h12; rw [b,d] at h13; rw [c,d] at h23
    have done (k : Fin 4) (h0 : p.val 0 = peak k 0) (h1 : p.val 1 = peak k 1)
        (h2 : p.val 2 = peak k 2) : ∃ k, p.val = peak k := ⟨k,by
      ext i; fin_cases i; exacts [h0,h1,h2]⟩
    by_cases k0 : 1 + (p.val 0 + p.val 1 + p.val 2) = 0
    · by_cases k1 : 1 + (p.val 0 - p.val 1 - p.val 2) = 0
      · by_cases k2 : 1 + (-p.val 0 + p.val 1 - p.val 2) = 0
        · refine done 3 ?_ ?_ ?_ <;> simp [peak] <;> linarith
        · have k3 := h23.resolve_left k2
          refine done 2 ?_ ?_ ?_ <;> simp [peak] <;> linarith
      · have k2 := h12.resolve_left k1
        have k3 := h13.resolve_left k1
        refine done 1 ?_ ?_ ?_ <;> simp [peak] <;> linarith
    · have k1 := h01.resolve_left k0
      have k2 := h02.resolve_left k0
      have k3 := h03.resolve_left k0
      refine done 0 ?_ ?_ ?_ <;> simp [peak] <;> linarith
  · have z (m) (hm : m ≠ k) : tetraForm m w = 0 := hw m (by
      rw [hk,peak_form,if_neg hm]; norm_num)
    have s : tetraForm 0 w + tetraForm 1 w + tetraForm 2 w + tetraForm 3 w = 0 := by
      obtain ⟨a,b,c,d⟩ := tetra_forms w
      rw [a,b,c,d]; ring
    have all (m) : tetraForm m w = 0 := by
      by_cases e : m = k
      · subst e
        fin_cases m
        · have := z 1 (by decide); have := z 2 (by decide); have := z 3 (by decide)
          change tetraForm 0 w = 0; linarith
        · have := z 0 (by decide); have := z 2 (by decide); have := z 3 (by decide)
          change tetraForm 1 w = 0; linarith
        · have := z 0 (by decide); have := z 1 (by decide); have := z 3 (by decide)
          change tetraForm 2 w = 0; linarith
        · have := z 0 (by decide); have := z 1 (by decide); have := z 2 (by decide)
          change tetraForm 3 w = 0; linarith
      · exact z m e
    obtain ⟨a,b,c,d⟩ := tetra_forms w
    have a0 := a.symm.trans (all 0); have b0 := b.symm.trans (all 1)
    have c0 := c.symm.trans (all 2); have d0 := d.symm.trans (all 3)
    ext i
    fin_cases i
    · change w 0 = 0; linarith
    · change w 1 = 0; linarith
    · change w 2 = 0; linarith

/-- The tetrahedron has four corners. -/
theorem tetra_corners : (corners TetraSurface).ncard = 4 := by
  have mem (k) : peak k ∈ TetraSurface := by
    refine ⟨by rw [tetra_block]; exact subset_convexHull ℝ _ (mem_range_self k),k+1,?_⟩
    rw [peak_form,if_neg (by fin_cases k <;> decide)]; norm_num
  let d (k) : TetraSurface := ⟨peak k,mem k⟩
  have inj : Function.Injective d := by
    intro k l h
    by_contra n
    have := congrArg (fun p : TetraSurface => tetraForm k p.val) h
    change tetraForm k (peak k) = tetraForm k (peak l) at this
    rw [peak_form,peak_form,if_pos rfl,if_neg n] at this
    norm_num at this
  have : corners TetraSurface = range d := by
    ext p; rw [tetra_corner]
    exact exists_congr fun k => ⟨fun h => Subtype.ext h.symm,fun h => congrArg Subtype.val h.symm⟩
  rw [this,← image_univ,ncard_image_of_injective _ inj,ncard_univ]
  simp

/-- A round sphere has no corners. -/
theorem sphere_corners : corners (sphere (0 : Point 3) 1) = ∅ := by
  refine eq_empty_of_forall_notMem fun p hp => ?_
  have pn : ‖p.val‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
  have p0 : p.val ≠ 0 := fun h => by rw [h,norm_zero] at pn; exact zero_ne_one pn
  haveI : Fact (Module.finrank ℝ (Point 3) = 2+1) := ⟨by simp [Point,p013_l25]⟩
  have fr := Submodule.finrank_orthogonal_span_singleton (𝕜 := ℝ) (n := 2) p0
  obtain ⟨v,hv,v0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := (Submodule.span ℝ {p.val})ᗮ)
    fun h => by rw [h,finrank_bot] at fr; omega
  let u := ‖v‖⁻¹ • v
  have un : ‖u‖ = 1 := norm_smul_inv_norm v0
  have pu : ⟪p.val,u⟫ = 0 := by
    rw [inner_smul_right,Submodule.mem_orthogonal_singleton_iff_inner_right.mp hv,mul_zero]
  have := hp u ⟨fun t => Real.cos t • p.val + Real.sin t • u,by simp,?_,Eventually.of_forall fun t => ?_⟩
  · rw [this,norm_zero] at un; exact zero_ne_one un
  · have k := ((Real.hasDerivAt_cos 0).smul_const p.val).add ((Real.hasDerivAt_sin 0).smul_const u)
    have e : -Real.sin 0 • p.val + Real.cos 0 • u = u := by simp
    rw [e] at k
    exact k
  · rw [mem_sphere_zero_iff_norm,← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero,
      norm_add_sq_real,norm_smul,norm_smul,pn,un,inner_smul_left,inner_smul_right,pu]
    simp [Real.cos_sq_add_sin_sq]

/-- Figure 11.17: the sphere, the tetrahedral surface and the cubical surface are homeomorphic, and
no two of them are diffeomorphic. -/
theorem figure_11_17 :
    Nonempty (TetraSurface ≃ₜ sphere (0 : Point 3) 1) ∧
    Nonempty (CubeSurface ≃ₜ sphere (0 : Point 3) 1) ∧
    Nonempty (TetraSurface ≃ₜ CubeSurface) ∧
    (¬ ∃ g : sphere (0 : Point 3) 1 → TetraSurface, AmbientDiffeomorphism g) ∧
    (¬ ∃ g : sphere (0 : Point 3) 1 → CubeSurface, AmbientDiffeomorphism g) ∧
    ¬ ∃ g : TetraSurface → CubeSurface, AmbientDiffeomorphism g := by
  obtain ⟨a⟩ := shell_round _ tetra_bounded
  obtain ⟨b⟩ := shell_round _ box_bounded
  refine ⟨⟨a⟩,⟨b⟩,⟨a.trans b.symm⟩,?_,?_,?_⟩ <;> rintro ⟨g,hg⟩ <;> have h := corners_same hg
  · rw [sphere_corners,tetra_corners,ncard_empty] at h; omega
  · rw [sphere_corners,cube_corners,ncard_empty] at h; omega
  · rw [tetra_corners,cube_corners] at h; omega
abbrev SmoothAndCorneredSpheres := figure_11_17

end
end Kinsey.TopologyOfSurfaces.Chapter11
