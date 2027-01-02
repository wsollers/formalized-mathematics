import Kinsey.TopologyOfSurfaces.Chapter04.SewnRims
import Mathlib.Analysis.Real.Pi.Bounds

/-!
Half-disc neighbourhoods along the rim of a removed disc, and along the rim of a disc.
-/

namespace Kinsey.TopologyOfSurfaces.Chapter04
open Set Topology Function Metric
open scoped ComplexConjugate
noncomputable section

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- A hem stays a hem in a larger space of which the old one is an open part. -/
lemma Hem.push {c : ℝ → Y} {rims : Set Y} {δ : ℝ} {α : ℂ → Y} (h : Hem c rims δ α)
    {j : Y → Z} (hj : IsOpenEmbedding j) {more : Set Z} (only : ∀ y, j y ∈ more → y ∈ rims) :
    Hem (fun t => j (c t)) more δ (j ∘ α) where
  cont := hj.continuous.comp_continuousOn h.cont
  inj := hj.injective.comp_injOn h.inj
  opens V hV s := by rw [image_comp]; exact hj.isOpenMap _ (h.opens V hV s)
  flat w hw k := congrArg j (h.flat w hw k)
  high w hw k e := h.high w hw k (only _ e)

/-- A chart in an ambient space, one side of which lies in the subspace `S`, gives a hem. -/
lemma hem_of_box {S : Set X} {c : ℝ → S} {rims : Set S} {δ : ℝ} {E : ℂ → X}
    (cont : ContinuousOn E (box δ)) (inj : InjOn E (box δ))
    (opens : ∀ V, IsOpen V → V ⊆ box δ → IsOpen (E '' V))
    (side : ∀ w ∈ box δ, E w ∈ S ↔ 0 ≤ w.im)
    (flat : ∀ w ∈ box δ, w.im = 0 → E w = c w.re)
    (high : ∀ w ∈ box δ, 0 < w.im → ∀ y ∈ rims, E w ≠ y) :
    ∃ α : ℂ → S, Hem c rims δ α := by
  classical
  let α : ℂ → S := fun w => if h : E w ∈ S then ⟨E w,h⟩ else c 0
  have val {w : ℂ} (hw : w ∈ box δ) (k : 0 ≤ w.im) : (α w : X) = E w := by
    simp only [α,dif_pos ((side w hw).mpr k)]
  refine ⟨α,?_,?_,?_,?_,?_⟩
  · refine IsInducing.subtypeVal.continuousOn_iff.mpr ?_
    exact (cont.mono inter_subset_left).congr fun w hw => val hw.1 hw.2
  · intro v hv w hw e
    refine inj hv.1 hw.1 ?_
    rw [← val hv.1 hv.2,← val hw.1 hw.2,e]
  · intro V oV s
    convert (opens V oV s).preimage (continuous_subtype_val (p := (· ∈ S))) using 1
    ext y
    constructor
    · rintro ⟨w,hw,rfl⟩
      exact ⟨w,hw.1,(val (s hw.1) hw.2).symm⟩
    · rintro ⟨w,hw,e⟩
      have k := (side w (s hw)).mp (by rw [e]; exact y.property)
      exact ⟨w,⟨hw,k⟩,Subtype.ext ((val (s hw) k).trans e)⟩
  · exact fun w hw k => Subtype.ext ((val hw k.ge).trans (flat w hw k))
  · exact fun w hw k m => high w hw k _ m (val hw k.le).symm

/-- Polar coordinates around the unit circle near `u`, outside first. -/
def around (u : Circle) (w : ℂ) : ℂ := u*Complex.exp (Complex.I*conj w)

lemma around_norm (u : Circle) (w : ℂ) : ‖around u w‖ = Real.exp w.im := by
  rw [around,norm_mul,Circle.norm_coe,one_mul,Complex.norm_exp]
  simp

lemma around_flat (u : Circle) {w : ℂ} (h : w.im = 0) :
    around u w = ((u*Circle.exp w.re : Circle) : ℂ) := by
  rw [around,Complex.conj_eq_iff_im.mpr h,Circle.coe_mul,Circle.coe_exp]
  congr 2
  rw [mul_comm]; congr 1
  exact Complex.ext rfl (by simpa using h)

lemma around_cont (u : Circle) : Continuous (around u) := by unfold around; fun_prop

lemma around_open (u : Circle) : IsOpenMap (around u) := by
  have e : around u = (fun z => (u:ℂ)*z) ∘ Complex.exp ∘ (fun z => Complex.I*z) ∘ conj := rfl
  rw [e]
  exact (Homeomorph.mulLeft₀ (u:ℂ) (Circle.coe_ne_zero u)).isOpenMap.comp
    (Complex.isOpenMap_exp.comp ((Homeomorph.mulLeft₀ Complex.I Complex.I_ne_zero).isOpenMap.comp
      Complex.conjCLE.toHomeomorph.isOpenMap))

lemma around_inj (u : Circle) {δ : ℝ} (h : δ ≤ 1) : InjOn (around u) (box δ) := by
  intro v hv w hw e
  have e := mul_left_cancel₀ (Circle.coe_ne_zero u) e
  have pi := Real.pi_gt_three
  have b {w : ℂ} (hw : w ∈ box δ) : |w.re| < 1 := hw.1.trans_le h
  have e := Complex.exp_inj_of_neg_pi_lt_of_le_pi (x := Complex.I*conj v) (y := Complex.I*conj w)
    (by simp; linarith [neg_abs_le v.re,b hv]) (by simp; linarith [le_abs_self v.re,b hv])
    (by simp; linarith [neg_abs_le w.re,b hw]) (by simp; linarith [le_abs_self w.re,b hw]) e
  exact (starRingEnd ℂ).injective (mul_left_cancel₀ Complex.I_ne_zero e)

/-- A plane chart which carries the unit circle to the rim gives a hem outside the circle. -/
lemma hem_outside {S : Set X} {c : Circle → S} {rims : Set S} {F : ℂ → X} (hF : IsOpenEmbedding F)
    (circle : ∀ z : Circle, F z = c z) {O : Set X} (oO : IsOpen O) (hO : ∀ z : Circle, F z ∈ O)
    (side : ∀ z, F z ∈ O → (F z ∈ S ↔ 1 ≤ ‖z‖))
    (only : ∀ z, F z ∈ O → ∀ y ∈ rims, F z = y → ‖z‖ = 1) (u : Circle) :
    ∃ δ > 0, ∃ α, Hem (fun t => c (u*Circle.exp t)) rims δ α := by
  have a0 : around u 0 = u := by simp [around]
  obtain ⟨δ,d0,hd⟩ := box_small (((oO.preimage (hF.continuous.comp (around_cont u))).mem_nhds
    (show F (around u 0) ∈ O by rw [a0]; exact hO u)))
  have inO {w : ℂ} (hw : w ∈ box (min δ 1)) : F (around u w) ∈ O := hd (box_mono (min_le_left _ _) hw)
  refine ⟨min δ 1,lt_min d0 one_pos,hem_of_box (E := F ∘ around u) ?_ ?_ ?_ ?_ ?_ ?_⟩
  · exact (hF.continuous.comp (around_cont u)).continuousOn
  · exact hF.injective.comp_injOn (around_inj u (min_le_right _ _))
  · intro V oV _
    rw [image_comp]
    exact hF.isOpenMap _ (around_open u V oV)
  · intro w hw
    exact (side _ (inO hw)).trans (by rw [around_norm,Real.one_le_exp_iff])
  · intro w hw k
    change F (around u w) = _
    rw [around_flat u k]; exact circle _
  · intro w hw k y hy e
    have := only _ (inO hw) y hy e
    rw [around_norm,Real.exp_eq_one_iff] at this
    exact k.ne' this

/-- The closed unit disc has a hem along its rim. -/
lemma hem_inside (u : Circle) : ∃ δ > 0, ∃ α,
    Hem (fun t => Chapter01.rim (u*Circle.exp t)) (range Chapter01.rim) δ α := by
  refine ⟨1,one_pos,hem_of_box (E := around u ∘ conj) ?_ ?_ ?_ ?_ ?_ ?_⟩
  · exact ((around_cont u).comp Complex.continuous_conj).continuousOn
  · exact (around_inj u le_rfl).comp (starRingEnd ℂ).injective.injOn fun w hw => box_conj hw
  · intro V oV _
    exact ((around_open u).comp Complex.conjCLE.toHomeomorph.isOpenMap) V oV
  · intro w hw
    change around u (conj w) ∈ closedBall 0 1 ↔ _
    rw [mem_closedBall_zero_iff,around_norm,Real.exp_le_one_iff]
    simp
  · intro w hw k
    change around u (conj w) = _
    rw [around_flat u (by simpa using k)]
    simp [Chapter01.rim]
  · rintro w hw k _ ⟨z,rfl⟩ e
    have : ‖around u (conj w)‖ = 1 := by
      change around u (conj w) = z at e
      rw [e,Circle.norm_coe]
    rw [around_norm,Real.exp_eq_one_iff] at this
    simp at this
    exact k.ne' this

/-- A homeomorphism of the circle spread over the plane, radius by radius. -/
def swirl (φ : Circle → Circle) (z : ℂ) : ℂ :=
  if h : z = 0 then 0 else
    ‖z‖*(φ ⟨z/‖z‖,mem_sphere_zero_iff_norm.mpr (by
      rw [norm_div,Complex.norm_real,norm_norm,div_self (norm_ne_zero_iff.mpr h)])⟩ : ℂ)

lemma swirl_norm (φ : Circle → Circle) (z : ℂ) : ‖swirl φ z‖ = ‖z‖ := by
  by_cases h : z = 0
  · simp [swirl,h]
  · simp [swirl,h,Circle.norm_coe]

lemma swirl_polar (φ : Circle → Circle) {t : ℝ} (ht : 0 ≤ t) (u : Circle) :
    swirl φ (t*u) = t*φ u := by
  rcases ht.eq_or_lt with rfl | ht
  · simp [swirl]
  · have n : ‖(t:ℂ)*u‖ = t := by
      rw [norm_mul,Circle.norm_coe,mul_one,Complex.norm_real,Real.norm_of_nonneg ht.le]
    have h : (t:ℂ)*u ≠ 0 := by rw [← norm_ne_zero_iff,n]; exact ht.ne'
    rw [swirl,dif_neg h]
    have e : (⟨(t:ℂ)*u/‖(t:ℂ)*u‖,mem_sphere_zero_iff_norm.mpr (by
        rw [norm_div,Complex.norm_real,norm_norm,div_self (norm_ne_zero_iff.mpr h)])⟩ : Circle) = u := by
      refine Subtype.ext ?_
      change (t:ℂ)*u/_ = u
      rw [n]; exact mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr ht.ne')
    refine (congrArg (fun v : Circle => (‖(t:ℂ)*u‖ : ℂ)*(φ v : ℂ)) e).trans ?_
    change (‖(t:ℂ)*u‖ : ℂ)*(φ u : ℂ) = _
    rw [n]

lemma polar_form (z : ℂ) : ∃ (t : ℝ) (u : Circle), 0 ≤ t ∧ z = t*u := by
  refine ⟨‖z‖,Circle.exp z.arg,norm_nonneg _,?_⟩
  rw [Circle.coe_exp,Complex.norm_mul_exp_arg_mul_I]

lemma swirl_cont {φ : Circle → Circle} (h : Continuous φ) : Continuous (swirl φ) := by
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hz : z = 0
  · subst z
    rw [ContinuousAt,show swirl φ 0 = 0 by simp [swirl],tendsto_zero_iff_norm_tendsto_zero]
    simp only [swirl_norm]
    exact (continuous_norm (E := ℂ)).tendsto' 0 0 norm_zero
  · have : ContinuousOn (swirl φ) {z | z ≠ 0} := by
      rw [continuousOn_iff_continuous_restrict]
      have e : ({z : ℂ | z ≠ 0}).restrict (swirl φ) = fun z => (‖z.val‖ : ℂ)*(φ ⟨z.val/‖z.val‖,
          mem_sphere_zero_iff_norm.mpr (by rw [norm_div,Complex.norm_real,norm_norm,
            div_self (norm_ne_zero_iff.mpr z.property)])⟩ : ℂ) := by
        funext z; exact dif_neg z.property
      rw [e]
      have n : Continuous fun z : {z : ℂ | z ≠ 0} => (‖z.val‖ : ℂ) := by fun_prop
      refine n.mul (continuous_subtype_val.comp (h.comp (Continuous.subtype_mk
        (continuous_subtype_val.div n fun z => ?_) _)))
      exact Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr z.property)
    exact this.continuousAt (isOpen_ne.mem_nhds hz)

/-- The swirl extension as a homeomorphism of the plane. -/
def swirlHomeo (φ : Circle ≃ₜ Circle) : ℂ ≃ₜ ℂ where
  toFun := swirl φ
  invFun := swirl φ.symm
  left_inv z := by
    obtain ⟨t,u,ht,rfl⟩ := polar_form z
    rw [swirl_polar _ ht,swirl_polar _ ht,φ.symm_apply_apply]
  right_inv z := by
    obtain ⟨t,u,ht,rfl⟩ := polar_form z
    rw [swirl_polar _ ht,swirl_polar _ ht,φ.apply_symm_apply]
  continuous_toFun := swirl_cont φ.continuous
  continuous_invFun := swirl_cont φ.symm.continuous

lemma swirlHomeo_circle (φ : Circle ≃ₜ Circle) (z : Circle) : swirlHomeo φ z = φ z := by
  have := swirl_polar φ zero_le_one z
  rw [Complex.ofReal_one,one_mul,one_mul] at this
  exact this

end
end Kinsey.TopologyOfSurfaces.Chapter04
