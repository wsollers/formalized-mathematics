import Kinsey.TopologyOfSurfaces.Chapter11.ChartIndex

/-! The index sum of a tangent field on a smooth submanifold, and its
invariance when the field is changed inside one chart. -/

namespace Kinsey.TopologyOfSurfaces.Chapter11
open Chapter02 Chapter07 Chapter08 Chapter10 Octahedra Counting Metric Set Filter
open scoped Topology ContDiff
noncomputable section

variable {m N : ℕ} {M : Set (Point N)}

namespace Window
variable {n : ℕ} (τ : Window n M) {E : Type*} [TopologicalSpace E] [Zero E]

/-- Extension by zero of a map given in a chart. -/
def spread (f : Point n → E) : M → E := Function.extend τ.map f 0

lemma spread_at (f : Point n → E) (y : Point n) : τ.spread f (τ.map y) = f y :=
  τ.opened.injective.extend_apply _ _ _

lemma spread_off (f : Point n → E) {p : M} (h : p ∉ range τ.map) : τ.spread f p = 0 :=
  Function.extend_apply' _ _ _ h

lemma spread_far {f : Point n → E} {R : ℝ} (off : ∀ y, R ≤ ‖y‖ → f y = 0) {p : M}
    (h : p ∉ τ.map '' ball 0 R) : τ.spread f p = 0 := by
  by_cases k : p ∈ range τ.map
  · obtain ⟨y,rfl⟩ := k
    rw [spread_at]
    refine off y (not_lt.mp fun l => h ⟨y,mem_ball_zero_iff.mpr l,rfl⟩)
  · exact τ.spread_off f k

lemma spread_cont {f : Point n → E} (hf : Continuous f) {R : ℝ} (off : ∀ y, R ≤ ‖y‖ → f y = 0) :
    Continuous (τ.spread f) := by
  refine continuous_iff_continuousAt.mpr fun p => ?_
  by_cases k : p ∈ range τ.map
  · obtain ⟨y,rfl⟩ := k
    refine τ.opened.continuousAt_iff.mp ?_
    have : τ.spread f ∘ τ.map = f := funext (τ.spread_at f)
    rw [this]
    exact hf.continuousAt
  · have c : IsClosed (τ.map '' closedBall 0 R) :=
      ((isCompact_closedBall _ _).image τ.opened.continuous).isClosed
    have near : (τ.map '' closedBall 0 R)ᶜ ∈ 𝓝 p :=
      c.isOpen_compl.mem_nhds fun h => k (image_subset_range _ _ h)
    refine (continuousAt_const (y := (0:E))).congr ?_
    filter_upwards [near] with q hq
    exact (τ.spread_far off fun h => hq (image_mono ball_subset_closedBall h)).symm

/-- A cutoff: one within `a`, zero beyond `b`, in the chart. -/
def fade (a b : ℝ) (y : Point n) : ℝ := min 1 (max 0 ((b-‖y‖)/(b-a)))

lemma fade_cont (a b : ℝ) : Continuous (fade (n := n) a b) := by unfold fade; fun_prop
lemma fade_nonneg (a b : ℝ) (y : Point n) : 0 ≤ fade a b y :=
  le_min zero_le_one (le_max_left _ _)
lemma fade_le (a b : ℝ) (y : Point n) : fade a b y ≤ 1 := min_le_left _ _
lemma fade_one {a b : ℝ} (ab : a < b) {y : Point n} (h : ‖y‖ ≤ a) : fade a b y = 1 := by
  refine min_eq_left (le_max_of_le_right ?_)
  rw [one_le_div (by linarith)]
  linarith
lemma fade_zero {a b : ℝ} (ab : a < b) {y : Point n} (h : b ≤ ‖y‖) : fade a b y = 0 := by
  have : (b-‖y‖)/(b-a) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  rw [fade,max_eq_left this]
  exact min_eq_right zero_le_one

def cutoff (a b : ℝ) : M → ℝ := τ.spread (fade a b)

lemma cutoff_cont {a b : ℝ} (ab : a < b) : Continuous (τ.cutoff a b) :=
  τ.spread_cont (fade_cont a b) fun _ h => fade_zero ab h
lemma cutoff_range (a b : ℝ) (p : M) : 0 ≤ τ.cutoff a b p ∧ τ.cutoff a b p ≤ 1 := by
  by_cases k : p ∈ range τ.map
  · obtain ⟨y,rfl⟩ := k
    rw [cutoff,spread_at]
    exact ⟨fade_nonneg a b y,fade_le a b y⟩
  · rw [cutoff,τ.spread_off _ k]
    exact ⟨le_rfl,zero_le_one⟩
lemma cutoff_one {a b : ℝ} (ab : a < b) {p : M} (h : p ∈ τ.map '' closedBall 0 a) :
    τ.cutoff a b p = 1 := by
  obtain ⟨y,hy,rfl⟩ := h
  rw [cutoff,spread_at]
  exact fade_one ab (mem_closedBall_zero_iff.mp hy)
lemma cutoff_zero {a b : ℝ} (ab : a < b) {p : M} (h : p ∉ τ.map '' ball 0 b) :
    τ.cutoff a b p = 0 := τ.spread_far (fun _ h => fade_zero ab h) h

end Window

/-- Tangent planes are closed under linear combinations. -/
lemma tangent_mix {n : ℕ} (h : SmoothSubmanifold n M) (p : M) {u w : Point N}
    (hu : u ∈ velocities M p.val) (hw : w ∈ velocities M p.val) (a b : ℝ) :
    a • u + b • w ∈ velocities M p.val := by
  obtain ⟨W,rfl⟩ := window_exists h p
  rw [W.planes] at *
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ hu) (Submodule.smul_mem _ _ hw)

variable (h : SmoothSubmanifold (m+1+1) M)

/-- Index of a tangent field at a point, read in some chart about it. -/
def site (v : M → Point N) (p : M) : ℤ := index ((window_exists h p).choose.pull v) (0 : Space m)

/-- The index sum. Only finitely many terms count when the zeros are finite
in number. -/
def total (v : M → Point N) : ℤ := ∑ᶠ p, site h v p

variable {v w : M → Point N} (hv : TangentVectorField h v) (hw : TangentVectorField h w)
include hv

lemma site_eq (τ : Window (m+1+1) M) (y : Space m) (l : Lone v (τ.map y)) :
    site h v (τ.map y) = index (τ.pull v) y :=
  (p241_l07 τ _ hv.1 hv.2 (window_exists h (τ.map y)).choose_spec.symm l).symm

lemma site_free {p : M} (ne : v p ≠ 0) : site h v p = 0 := by
  have e := (window_exists h p).choose_spec
  refine index_free (Window.pull_cont _ hv.1) fun z => ne ?_
  have := (Window.pull_zero _ _ (hv.2 _)).mp z
  rwa [e] at this

include hw in
lemma site_germ {p : M} (e : v =ᶠ[𝓝 p] w) : site h v p = site h w p := by
  refine index_germ ?_ (Window.pull_cont _ hv.1) (Window.pull_cont _ hw.1)
  let W := (window_exists h p).choose
  have t : Tendsto W.map (𝓝 0) (𝓝 p) := by
    have := W.opened.continuous.tendsto 0
    rwa [(window_exists h p).choose_spec] at this
  filter_upwards [t e] with x hx
  exact congrArg (W.read x) hx

lemma total_eq {Z : Finset M} (hZ : ∀ p, v p = 0 → p ∈ Z) : total h v = ∑ p ∈ Z, site h v p := by
  refine finsum_eq_sum_of_support_subset _ fun p hp => ?_
  by_contra k
  exact hp (site_free h hv fun e => k (hZ p e))

/-- Fields with the same zeros, and the same values near them. -/
lemma total_same (hw : TangentVectorField h w) (e : ∀ p, v p = 0 ∨ w p = 0 → v =ᶠ[𝓝 p] w) :
    total h v = total h w := by
  refine finsum_congr fun p => ?_
  by_cases k : v p = 0 ∨ w p = 0
  · exact site_germ h hv hw (e p k)
  · rw [not_or] at k
    rw [site_free h hv k.1,site_free h hw k.2]

omit hv in
lemma lone_of (fin : {p | v p = 0}.Finite) (p : M) : Lone v p := by
  have := (fin.subset sdiff_subset : ({p | v p = 0} \ {p}).Finite).isClosed.isOpen_compl.mem_nhds
    (show p ∈ ({p | v p = 0} \ {p})ᶜ from fun k => k.2 rfl)
  filter_upwards [this] with q hq e
  by_contra k
  exact hq ⟨e,k⟩

private def big {R : ℝ} (hR : 0 < R) : Ball m ≃ₜ closedBall (0 : Space m) R where
  toFun b := ⟨R • b.val,mem_closedBall_zero_iff.mpr (by
    rw [norm_smul,Real.norm_of_nonneg hR.le]
    exact mul_le_of_le_one_right hR.le (Chapter10.bound b))⟩
  invFun b := ⟨R⁻¹ • b.val,mem_closedBall_zero_iff.mpr (by
    rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr hR).le,inv_mul_le_iff₀ hR,mul_one]
    exact mem_closedBall_zero_iff.mp b.2)⟩
  left_inv b := Subtype.ext (inv_smul_smul₀ hR.ne' _)
  right_inv b := Subtype.ext (smul_inv_smul₀ hR.ne' _)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

open Classical in
private lemma inner_total (τ : Window (m+1+1) M) (fin : {p | v p = 0}.Finite) {R : ℝ} (hR : 0 < R)
    (ne : ∀ y : Space m, ‖y‖ = R → v (τ.map y) ≠ 0) {Z : Finset M} (hZ : ∀ p, v p = 0 → p ∈ Z) :
    rimWinding (τ.pull v) (big hR) (Homeomorph.refl _) =
      (∑ p ∈ Z.filter (· ∈ τ.map '' closedBall 0 R), site h v p) *
        orientation (big (m := m) hR) (Homeomorph.refl _) := by
  have fS : {y : Space m | y ∈ closedBall 0 R ∧ τ.pull v y = 0}.Finite := by
    refine (fin.preimage τ.opened.injective.injOn).subset fun y hy => ?_
    exact (τ.pull_zero y (hv.2 _)).mp hy.2
  have hS (y) : y ∈ fS.toFinset ↔ y ∈ closedBall 0 R ∧ τ.pull v y = 0 := fS.mem_toFinset
  rw [winding_sum _ _ (τ.pull_cont hv.1) (fun _ _ => rfl) hS fun y hy => ?_]
  · congr 1
    rw [Finset.sum_congr rfl fun y _ => (site_eq h hv τ y (lone_of fin _)).symm,
      ← Finset.sum_image (f := site h v) (g := τ.map) τ.opened.injective.injOn]
    refine Finset.sum_subset (fun p hp => ?_) fun p hp k => site_free h hv fun e => k ?_
    · obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hp
      have := (hS y).mp hy
      exact Finset.mem_filter.mpr ⟨hZ _ ((τ.pull_zero y (hv.2 _)).mp this.2),y,this.1,rfl⟩
    · obtain ⟨y,hy,rfl⟩ := (Finset.mem_filter.mp hp).2
      exact Finset.mem_image_of_mem _ ((hS y).mpr ⟨hy,(τ.pull_zero y (hv.2 _)).mpr e⟩)
  · have a := (hS y).mp hy
    have l : ‖y‖ < R := lt_of_le_of_ne (mem_closedBall_zero_iff.mp a.1) fun e =>
      ne y e ((τ.pull_zero y (hv.2 _)).mp a.2)
    exact mem_of_superset (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr l)) ball_subset_closedBall

/-- Changing a field inside a disc, with no zero on its boundary, leaves the
index sum unchanged. -/
theorem total_swap (hw : TangentVectorField h w) (fv : {p | v p = 0}.Finite)
    (fw : {p | w p = 0}.Finite) (τ : Window (m+1+1) M) {R : ℝ} (hR : 0 < R)
    (off : ∀ p, p ∉ τ.map '' ball 0 R → v p = w p)
    (ne : ∀ y : Space m, ‖y‖ = R → v (τ.map y) ≠ 0) : total h v = total h w := by
  classical
  let Z := fv.toFinset ∪ fw.toFinset
  have zv (p) (e : v p = 0) : p ∈ Z := Finset.mem_union_left _ (fv.mem_toFinset.mpr e)
  have zw (p) (e : w p = 0) : p ∈ Z := Finset.mem_union_right _ (fw.mem_toFinset.mpr e)
  have rim (y : Space m) (e : ‖y‖ = R) : v (τ.map y) = w (τ.map y) := by
    refine off _ fun ⟨a,ha,k⟩ => ?_
    rw [τ.opened.injective k,mem_ball_zero_iff,e] at ha
    exact lt_irrefl _ ha
  have a := inner_total h hv τ fv hR ne zv
  have b := inner_total h hw τ fw hR (fun y e => by rw [← rim y e]; exact ne y e) zw
  have c : rimWinding (τ.pull v) (big hR) (Homeomorph.refl _) =
      rimWinding (τ.pull w) (big (m := m) hR) (Homeomorph.refl _) := by
    refine congrArg spin (funext fun x => ?_)
    have e : ‖(rimChart (big (m := m) hR) (Homeomorph.refl _) x).val‖ = R := size x hR.le
    exact congrArg (τ.read _) (rim _ e)
  rw [a,b] at c
  have inner := mul_right_cancel₀ (by
    rcases orientation_sign (big (m := m) hR) (Homeomorph.refl _) with o | o <;> rw [o] <;> norm_num) c
  rw [total_eq h hv zv,total_eq h hw zw,
    ← Finset.sum_filter_add_sum_filter_not Z (· ∈ τ.map '' closedBall 0 R) (site h v),
    ← Finset.sum_filter_add_sum_filter_not Z (· ∈ τ.map '' closedBall 0 R) (site h w),inner]
  congr 1
  refine Finset.sum_congr rfl fun p hp => site_germ h hv hw ?_
  have cl : IsClosed (τ.map '' closedBall 0 R) :=
    ((isCompact_closedBall _ _).image τ.opened.continuous).isClosed
  filter_upwards [cl.isOpen_compl.mem_nhds (Finset.mem_filter.mp hp).2] with q hq
  exact off q fun k => hq (image_mono ball_subset_closedBall k)

end
end Kinsey.TopologyOfSurfaces.Chapter11
