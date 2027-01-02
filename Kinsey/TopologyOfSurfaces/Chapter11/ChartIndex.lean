import Kinsey.TopologyOfSurfaces.Chapter11.Windows
import Kinsey.TopologyOfSurfaces.Chapter11.Displacements

/-! The index of a tangent field at an isolated zero does not depend on the
chart in which it is computed. -/

namespace Kinsey.TopologyOfSurfaces.Chapter11
open Chapter02 Chapter07 Chapter08 Chapter10 Octahedra Counting Metric Set Filter
open scoped Topology ContDiff
noncomputable section

variable {m N : ℕ}

/-- The index only depends on the field near the point. -/
lemma index_germ {U V : Space m → Space m} {p : Space m} (h : U =ᶠ[𝓝 p] V)
    (hU : Continuous U) (hV : Continuous V) : index U p = index V p := by
  obtain ⟨r,hr,k⟩ := nhds_basis_closedBall.mem_iff.mp h
  by_cases a : ∃ s, 0 < s ∧ Alone U p s
  · obtain ⟨s,hs,a⟩ := a
    exact index_congr hU hV hr (fun z hz => k hz) hs a
  · have b : ¬∃ s, 0 < s ∧ Alone V p s := by
      rintro ⟨s,hs,b⟩
      refine a ⟨min r s,lt_min hr hs,fun z hz e => ?_⟩
      refine b z (closedBall_subset_closedBall (min_le_right _ _) hz) ?_
      exact (k (closedBall_subset_closedBall (min_le_left _ _) hz)).symm.trans e
    rw [index,index,dif_neg a,dif_neg b]

lemma index_free {U : Space m → Space m} (hU : Continuous U) {p : Space m} (h : U p ≠ 0) :
    index U p = 0 := by
  obtain ⟨r,hr,k⟩ := nhds_basis_closedBall.mem_iff.mp (hU.continuousAt.eventually_ne h)
  rw [index_eq hU hr fun z hz e => (k hz e).elim]
  exact round_free hU hr.le fun z hz => k hz

lemma spin_near {u v : Rim m → Space m} (hu : Continuous u) (hv : Continuous v)
    (h : ∀ x, ‖u x - v x‖ < ‖v x‖) : spin u = spin v := by
  refine spin_line hu hv fun x t a b e => ?_
  have k : v x = (1-t) • (v x - u x) := by
    have : (1-t) • (v x - u x) = v x - ((1-t) • u x + t • v x) := by module
    rw [this,e,sub_zero]
  have l := congrArg norm k
  rw [norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr b),norm_sub_rev] at l
  have := mul_le_mul_of_nonneg_right (show 1-t ≤ 1 by linarith) (norm_nonneg (u x - v x))
  linarith [h x]

/-- An injective linear map acts on windings by a factor. -/
lemma spin_linear {A : Space m →L[ℝ] Space m} (inj : ∀ c, A c = 0 → c = 0)
    {k : Rim m → Space m} (hk : Continuous k) (k0 : ∀ x, k x ≠ 0) :
    spin (fun x => A (k x)) = spin (fun x : Rim m => A x.val) * spin k := by
  have a : Continuous fun x : Rim m => A x.val := A.continuous.comp continuous_subtype_val
  have a0 (x : Rim m) : A x.val ≠ 0 := fun e => sphere_ne x (inj _ e)
  rw [← spin_onto a a0 hk k0]
  have d : Continuous fun x => (direct (k x) (k0 x)).val := by
    have : Continuous fun x => ‖k x‖⁻¹ := hk.norm.inv₀ fun x => norm_ne_zero_iff.mpr (k0 x)
    exact this.smul hk
  have e : (fun x => A (k x)) = fun x => ‖k x‖ • A (direct (k x) (k0 x)).val := by
    funext x
    have : (direct (k x) (k0 x)).val = ‖k x‖⁻¹ • k x := rfl
    rw [this,map_smul,smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr (k0 x)),one_smul]
  rw [e]
  exact spin_scale (A.continuous.comp d) (fun x => a0 _) hk.norm fun x => norm_pos_iff.mpr (k0 x)

lemma stretches {A : Space m →L[ℝ] Space m} (inj : ∀ c, A c = 0 → c = 0) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ c, κ * ‖c‖ ≤ ‖A c‖ := by
  obtain ⟨κ,h,k⟩ := A.toLinearMap.injective_iff_antilipschitz.mp
    ((injective_iff_map_eq_zero A.toLinearMap).mpr inj)
  have h' : (0:ℝ) < κ := h
  refine ⟨κ⁻¹,inv_pos.mpr h',fun c => ?_⟩
  have := k.le_mul_dist c 0
  rw [map_zero,dist_zero_right,dist_zero_right] at this
  rw [inv_mul_le_iff₀ h']
  exact this

/-- A change of coordinates with invertible derivative, and a field read on
both sides, have the same index at corresponding isolated zeros. -/
theorem index_change {V W : Space m → Space m} (hV : Continuous V) (hW : Continuous W)
    {φ : Space m → Space m} {O : Set (Space m)} {y : Space m} (hO : O ∈ 𝓝 y)
    (cφ : ContinuousOn φ O) (iφ : InjOn φ O) {A : Space m → Space m →L[ℝ] Space m}
    (hA : ContinuousAt A y) (der : HasFDerivAt φ (A y) y) (inj : ∀ c, A y c = 0 → c = 0)
    (same : ∀ x ∈ O, W (φ x) = A x (V x)) {ρ : ℝ} (hρ : 0 < ρ) (alone : Alone W (φ y) ρ) :
    index V y = index W (φ y) := by
  obtain ⟨κ,κ0,hκ⟩ := stretches inj
  have n₁ : ∀ᶠ x in 𝓝 y, ‖A x - A y‖ < κ := by
    have := hA (ball_mem_nhds _ κ0)
    filter_upwards [this] with x hx using mem_ball_iff_norm.mp hx
  have n₂ : ∀ᶠ x in 𝓝 y, ‖φ x - φ y - A y (x-y)‖ ≤ κ/2 * ‖x-y‖ :=
    hasFDerivAt_iff_isLittleO.mp der |>.def (half_pos κ0)
  have n₃ : ∀ᶠ x in 𝓝 y, φ x ∈ closedBall (φ y) ρ :=
    (cφ.continuousAt hO) (closedBall_mem_nhds _ hρ)
  have n₄ : ∀ᶠ x in 𝓝 y, Function.Injective (A x) := by
    filter_upwards [n₁] with x hx
    refine (injective_iff_map_eq_zero (A x)).mpr fun c hc => ?_
    by_contra c0
    have pos := norm_pos_iff.mpr c0
    have a := (A x - A y).le_opNorm c
    rw [sub_apply,hc,zero_sub,norm_neg] at a
    nlinarith [hκ c,mul_lt_mul_of_pos_right hx pos]
  obtain ⟨r,hr,sub⟩ := nhds_basis_closedBall.mem_iff.mp
    (inter_mem hO (inter_mem n₁ (inter_mem n₂ (inter_mem n₃ n₄))))
  have O' {x} (hx : x ∈ closedBall y r) : x ∈ O := (sub hx).1
  have aV : Alone V y r := by
    intro x hx e
    have k := same x (O' hx)
    rw [e,map_zero] at k
    exact iφ (O' hx) (O' (mem_closedBall_self hr.le)) (alone _ (sub hx).2.2.2.1 k)
  have inside (b : Ball m) : y + r • b.val ∈ closedBall y r := by
    rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hr.le]
    exact mul_le_of_le_one_right hr.le (Chapter10.bound b)
  let h (b : Ball m) : Space m := φ (y + r • b.val)
  have hc : Continuous h := cφ.comp_continuous (by fun_prop) fun b => O' (inside b)
  have hi : Function.Injective h := by
    intro a b e
    have := iφ (O' (inside a)) (O' (inside b)) e
    exact Subtype.ext (smul_right_injective _ hr.ne' (add_left_cancel this))
  have z0 : ‖(0 : Space m)‖ < 1 := by rw [norm_zero]; exact one_pos
  have h0 : h (clip 0) = φ y := by
    change φ (y + r • (clip 0).val) = φ y
    rw [clip_small z0.le,smul_zero,add_zero]
  have through := index_through hc hi hW z0 hρ (by rw [h0]; exact alone)
  rw [h0] at through
  have cU : Continuous fun x => W (h (clip x)) := hW.comp (hc.comp clip_cont)
  have aU : Alone (fun x => W (h (clip x))) 0 1 := by
    intro x hx e
    have l : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.mp hx
    have k := alone _ (sub (inside (clip x))).2.2.2.1 e
    have := hi (k.trans h0.symm)
    have := congrArg Subtype.val this
    rwa [clip_small l,clip_small z0.le] at this
  have rim (x : Rim m) : y + r • x.val ∈ closedBall y r := inside (includeSkin x)
  have ne (x : Rim m) : V (y + r • x.val) ≠ 0 := fun e => by
    have := aV _ (rim x) e
    exact smul_ne_zero hr.ne' (sphere_ne x) (by simpa using this)
  have cV : Continuous fun x : Rim m => V (y + r • x.val) := hV.comp (by fun_prop)
  have left : index (fun x => W (h (clip x))) 0 = spin (fun x : Rim m => A y x.val) * index V y := by
    rw [index_eq cU one_pos aU,round_disc,index_eq hV hr aV]
    refine Eq.trans ?_ (spin_linear inj cV ne)
    have e : (fun x : Rim m => W (h (clip x.val))) = fun x => A (y + r • x.val) (V (y + r • x.val)) := by
      funext x
      rw [clip_rim]
      exact same _ (O' (rim x))
    have c : Continuous fun x : Rim m => W (h (clip x.val)) := cU.comp continuous_subtype_val
    rw [e] at c ⊢
    refine spin_near c ((A y).continuous.comp cV) fun x => ?_
    have pos := norm_pos_iff.mpr (ne x)
    have a := (A (y + r • x.val) - A y).le_opNorm (V (y + r • x.val))
    rw [sub_apply] at a
    exact (a.trans_lt (mul_lt_mul_of_pos_right (sub (rim x)).2.1 pos)).trans_le (hκ _)
  have right : turn h = spin (fun x : Rim m => A y x.val) := by
    have a : Continuous fun x : Rim m => A y x.val := (A y).continuous.comp continuous_subtype_val
    have a0 (x : Rim m) : A y x.val ≠ 0 := fun e => sphere_ne x (inj _ e)
    rw [← spin_scale a a0 (c := fun _ => r) continuous_const fun _ => hr]
    unfold turn
    rw [h0]
    refine spin_near ((hc.comp skin_cont).sub continuous_const) (a.const_smul r) fun x => ?_
    have k := (sub (rim x)).2.2.1
    have e : y + r • x.val - y = r • x.val := add_sub_cancel_left _ _
    simp only [mem_setOf_eq] at k
    rw [e,map_smul,size x hr.le] at k
    refine lt_of_le_of_lt k ?_
    have := hκ (r • x.val)
    rw [map_smul,size x hr.le] at this
    nlinarith [mul_pos κ0 hr]
  rw [left,right] at through
  rcases turn_sign hc hi with s | s <;> rw [right] at s <;> rw [s] at through <;> linarith

variable {M : Set (Point N)}

/-- A zero with no other zero nearby, or no zero at all. -/
def Lone {X E : Type*} [TopologicalSpace X] [Zero E] (v : X → E) (x : X) :=
  ∀ᶠ y in 𝓝 x, v y = 0 → y = x

lemma Window.alone (σ : Window (m+1+1) M) {v : M → Point N}
    (tan : ∀ p, v p ∈ velocities M p.val) {z : Space m} (l : Lone v (σ.map z)) :
    ∃ ρ : ℝ, 0 < ρ ∧ Alone (σ.pull v) z ρ := by
  obtain ⟨ρ,hρ,sub⟩ := nhds_basis_closedBall.mem_iff.mp (σ.opened.continuous.continuousAt l)
  exact ⟨ρ,hρ,fun x hx e => σ.opened.injective (sub hx ((σ.pull_zero x (tan _)).mp e))⟩

/-- The local index of a tangent field does not depend on the smooth chart. -/
theorem p241_l07 (τ σ : Window (m+1+1) M) {v : M → Point N} (hv : Continuous v)
    (tan : ∀ p, v p ∈ velocities M p.val) {y z : Space m} (e : τ.map y = σ.map z)
    (l : Lone v (τ.map y)) : index (τ.pull v) y = index (σ.pull v) z := by
  let s := σ.opened.toOpenPartialHomeomorph
  let φ (x : Space m) : Space m := s.symm (τ.map x)
  let O : Set (Space m) := τ.map ⁻¹' range σ.map
  have oO : IsOpen O := σ.opened.isOpen_range.preimage τ.opened.continuous
  have yO : y ∈ O := ⟨z,e.symm⟩
  have back (x : Space m) : s.symm (σ.map x) = x := s.left_inv (mem_univ x)
  have over {x} (hx : x ∈ O) : σ.map (φ x) = τ.map x := by
    obtain ⟨a,ha⟩ := hx
    change σ.map (s.symm (τ.map x)) = τ.map x
    rw [← ha,back]
  have φy : φ y = z := by change s.symm (τ.map y) = z; rw [e,back]
  have cφ : ContinuousOn φ O := by
    refine ContinuousOn.comp (s := O) (t := range σ.map) ?_ τ.opened.continuous.continuousOn fun x hx => hx
    have := s.continuousOn_symm
    rwa [show s.target = range σ.map from image_univ] at this
  have iφ : InjOn φ O := fun a ha b hb k => τ.opened.injective <| by
    rw [← over ha,← over hb,k]
  obtain ⟨G,hG,eG⟩ := σ.back z
  have near : φ =ᶠ[𝓝 y] fun x => G (τ.map x).val := by
    have t : Tendsto φ (𝓝 y) (𝓝 z) := φy ▸ (cφ.continuousAt (oO.mem_nhds yO))
    filter_upwards [t eG,oO.mem_nhds yO] with x hx xO
    rw [← over xO]
    exact (show G (σ.map (φ x)).val = φ x from hx).symm
  have dφ : ∃ B : Space m →L[ℝ] Space m, HasFDerivAt φ B y := by
    have dg := (hG.differentiableAt (by simp)).hasFDerivAt
    rw [← e] at dg
    exact ⟨_,(dg.comp y (τ.slope_at y)).congr_of_eventuallyEq near⟩
  obtain ⟨B,dB⟩ := dφ
  have chain : τ.slope y = (σ.slope z).comp B := by
    have a := σ.slope_at z
    rw [← φy] at a
    have b := (a.comp y dB).congr_of_eventuallyEq (f₁ := fun x => (τ.map x).val) <| by
      filter_upwards [oO.mem_nhds yO] with x xO
      exact congrArg Subtype.val (over xO).symm
    rw [φy] at b
    exact (τ.slope_at y).unique b
  let A (x : Space m) : Space m →L[ℝ] Space m := (σ.read (φ x)).comp (τ.slope x)
  have Ay : A y = B := by
    ext1 c
    change σ.read (φ y) (τ.slope y c) = B c
    rw [φy,chain]
    exact σ.read_slope z _
  have hA : ContinuousAt A y :=
    ContinuousAt.clm_comp (σ.read_cont.continuousAt.comp (cφ.continuousAt (oO.mem_nhds yO)))
      τ.slope_cont.continuousAt
  have inj (c) (hc : A y c = 0) : c = 0 := by
    rw [Ay] at hc
    refine τ.slope_inj y ?_
    rw [chain,map_zero]
    exact (congrArg (σ.slope z) hc).trans (map_zero _)
  rw [e] at l
  obtain ⟨ρ,hρ,alone⟩ := σ.alone tan l
  have k := index_change (τ.pull_cont hv) (σ.pull_cont hv) (oO.mem_nhds yO) cφ iφ hA
    (Ay.symm ▸ dB) inj (fun x hx => ?_) hρ (φy.symm ▸ alone)
  · rw [k,φy]
  · change σ.read (φ x) (v (σ.map (φ x))) = σ.read (φ x) (τ.slope x (τ.pull v x))
    rw [τ.slope_pull x (tan _),over hx]
abbrev ChartFreeIndex := @p241_l07

end
end Kinsey.TopologyOfSurfaces.Chapter11
