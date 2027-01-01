import Kinsey.TopologyOfSurfaces.Chapter04.Collars
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn

/-! On a connected manifold some homeomorphism carries any given point to any other. -/

namespace Kinsey.TopologyOfSurfaces.Chapter04
open Set Topology Function Metric
noncomputable section

section Slides
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Push the origin to `v` and fix everything outside the unit ball. -/
def slideMap (v z : E) : E := z + max 0 (1-‖z‖) • v

lemma slide_exists [CompleteSpace E] {v : E} (hv : ‖v‖ < 1) :
    ∃ h : E ≃ₜ E, h 0 = v ∧ ∀ z, 1 ≤ ‖z‖ → h z = z := by
  have approx : ApproximatesLinearOn (slideMap v) ((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E) : E →L[ℝ] E)
      univ ‖v‖₊ := by
    intro x _ y _
    have e : slideMap v x-slideMap v y-(x-y) = (max 0 (1-‖x‖)-max 0 (1-‖y‖)) • v := by
      unfold slideMap; rw [sub_smul]; abel
    change ‖slideMap v x-slideMap v y-(x-y)‖ ≤ _
    rw [e,norm_smul,mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have := abs_max_sub_max_le_abs (1-‖x‖) (1-‖y‖) 0
    rw [max_comm 0,max_comm 0,Real.norm_eq_abs]
    refine this.trans ?_
    rw [show 1-‖x‖-(1-‖y‖) = ‖y‖-‖x‖ by ring,abs_sub_comm]
    exact abs_norm_sub_norm_le x y
  have small : Subsingleton E ∨
      ‖v‖₊ < ‖((ContinuousLinearEquiv.refl ℝ E).symm : E →L[ℝ] E)‖₊⁻¹ := by
    rcases subsingleton_or_nontrivial E with s | s
    · exact .inl s
    · right
      have : ‖((ContinuousLinearEquiv.refl ℝ E).symm : E →L[ℝ] E)‖₊ = 1 :=
        NNReal.eq (ContinuousLinearMap.norm_id (𝕜 := ℝ) (E := E))
      rw [this,inv_one]
      exact_mod_cast hv
  refine ⟨approx.toHomeomorph _ small,?_,fun z hz => ?_⟩
  · change slideMap v 0 = v
    simp [slideMap]
  · change slideMap v z = z
    rw [slideMap,max_eq_left (by linarith),zero_smul,add_zero]

end Slides

section Spread
variable {X E : Type*} [TopologicalSpace X] [TopologicalSpace E]

/-- Move the points of an open chart and leave the others alone. -/
def spread (f : E → X) (g : E → E) (x : X) : X :=
  open Classical in if h : ∃ z, f z = x then f (g h.choose) else x

omit [TopologicalSpace X] [TopologicalSpace E] in
lemma spread_at {f : E → X} (hf : Injective f) (g : E → E) (z : E) : spread f g (f z) = f (g z) := by
  have h : ∃ w, f w = f z := ⟨z,rfl⟩
  rw [spread,dif_pos h,hf h.choose_spec]

omit [TopologicalSpace X] [TopologicalSpace E] in
lemma spread_off {f : E → X} (g : E → E) {x : X} (h : ¬ ∃ z, f z = x) : spread f g x = x := by
  rw [spread,dif_neg h]

lemma spread_continuous [T2Space X] {f : E → X} (hf : IsOpenEmbedding f) {g : E → E}
    (hg : Continuous g) {K : Set E} (cK : IsCompact K) (fix : ∀ z ∉ K, g z = z) :
    Continuous (spread f g) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases h : ∃ z, f z = x
  · obtain ⟨z,rfl⟩ := h
    rw [← hf.continuousAt_iff]
    have : spread f g ∘ f = f ∘ g := funext (spread_at hf.injective g)
    rw [this]
    exact (hf.continuous.comp hg).continuousAt
  · have o : (f '' K)ᶜ ∈ 𝓝 x := (cK.image hf.continuous).isClosed.isOpen_compl.mem_nhds
      fun ⟨z,_,e⟩ => h ⟨z,e⟩
    refine continuousAt_id.congr (Filter.mem_of_superset o fun y hy => ?_)
    change y = spread f g y
    by_cases k : ∃ z, f z = y
    · obtain ⟨z,rfl⟩ := k
      rw [spread_at hf.injective,fix z fun w => hy ⟨z,w,rfl⟩]
    · exact (spread_off g k).symm

/-- A homeomorphism of a chart with compact support extends to the whole space. -/
lemma spread_homeomorph [T2Space X] {f : E → X} (hf : IsOpenEmbedding f) (g : E ≃ₜ E) {K : Set E}
    (cK : IsCompact K) (fix : ∀ z ∉ K, g z = z) : ∃ h : X ≃ₜ X, ∀ z, h (f z) = f (g z) := by
  have back : ∀ z ∉ K, g.symm z = z := fun z hz => by rw [g.symm_apply_eq,fix z hz]
  have inv {a b : E → E} (ab : ∀ z, b (a z) = z) (x : X) : spread f b (spread f a x) = x := by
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
    continuous_invFun := spread_continuous hf g.symm.continuous cK back },spread_at hf.injective g⟩

end Spread

/-- Any point of a connected manifold can be carried to any other. -/
theorem homogeneous {n : ℕ} {X : Type} [TopologicalSpace X] [ConnectedSpace X] (h : Manifold n X)
    (x y : X) : ∃ e : X ≃ₜ X, e x = y := by
  letI := h.1
  have near (p : X) : ∃ U ∈ 𝓝 p, ∀ q ∈ U, ∃ e : X ≃ₜ X, e p = q := by
    obtain ⟨f,hf,a,rfl⟩ := round_iff.mp (h.2 p)
    refine ⟨f '' ball a 1,(hf.isOpenMap _ isOpen_ball).mem_nhds ⟨a,mem_ball_self one_pos,rfl⟩,?_⟩
    rintro _ ⟨b,hb,rfl⟩
    obtain ⟨g,g0,gf⟩ := slide_exists (v := b-a) (mem_ball_iff_norm.mp hb)
    let g' := (Homeomorph.addRight (-a)).trans (g.trans (Homeomorph.addRight a))
    obtain ⟨e,he⟩ := spread_homeomorph hf g' (isCompact_closedBall a 1) fun z hz => by
      change g (z+-a)+a = z
      rw [gf _ (by rw [← sub_eq_add_neg]; exact (not_le.mp (fun k => hz (mem_closedBall_iff_norm.mpr k))).le)]
      abel
    refine ⟨e,(he a).trans (congrArg f ?_)⟩
    change g (a+-a)+a = b
    rw [add_neg_cancel,g0,sub_add_cancel]
  let O : Set X := {y | ∃ e : X ≃ₜ X, e x = y}
  have op : IsOpen O := isOpen_iff_mem_nhds.mpr fun p ⟨e,he⟩ => by
    obtain ⟨U,hU,k⟩ := near p
    refine Filter.mem_of_superset hU fun q hq => ?_
    obtain ⟨g,hg⟩ := k q hq
    exact ⟨e.trans g,(congrArg g he).trans hg⟩
  have cl : IsOpen Oᶜ := isOpen_iff_mem_nhds.mpr fun p hp => by
    obtain ⟨U,hU,k⟩ := near p
    refine Filter.mem_of_superset hU fun q hq ⟨e,he⟩ => hp ?_
    obtain ⟨g,hg⟩ := k q hq
    exact ⟨e.trans g.symm,(congrArg g.symm he).trans (g.symm_apply_eq.mpr hg.symm)⟩
  have : O = univ := IsClopen.eq_univ ⟨isOpen_compl_iff.mp cl,op⟩ ⟨x,Homeomorph.refl X,rfl⟩
  exact (Set.ext_iff.mp this y).mpr (mem_univ y)

end
end Kinsey.TopologyOfSurfaces.Chapter04
