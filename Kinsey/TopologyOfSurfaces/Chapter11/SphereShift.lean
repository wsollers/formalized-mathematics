import Kinsey.TopologyOfSurfaces.Chapter11.CylinderSphere
import Kinsey.TopologyOfSurfaces.Chapter11.LiftedFields

/-! Moving the unit sphere along its axis, and sewing the two caps left by a cut
cylinder into a sphere that carries a tangent field. -/

namespace Kinsey.TopologyOfSurfaces.Chapter11
open Chapter02 Chapter10 Counting Metric Set Filter Topology Real
open scoped ContDiff InnerProductSpace
noncomputable section

section general
variable {n K N : ℕ} {A : Set (Point K)} {M : Set (Point N)}

/-- A chart carried along by a diffeomorphism. -/
def Window.carry (W : Window n A) (e : A ≃ₜ M) (f : SmoothAlong fun x => (e x).val)
    (g : SmoothAlong fun y => (e.symm y).val) : Window n M where
  map y := e (W.map y)
  opened := e.isOpenEmbedding.comp W.opened
  smooth := contDiff_iff_contDiffAt.mpr fun y => by
    obtain ⟨G,hG,eG⟩ := f (W.map y)
    have c : ContDiffAt ℝ ∞ (fun z => G (W.map z).val) y := hG.comp y W.smooth.contDiffAt
    exact c.congr_of_eventuallyEq
      ((W.opened.continuous.continuousAt.eventually eG).mono fun z hz => hz.symm)
  back y := by
    obtain ⟨G,hG,eG⟩ := g (e (W.map y))
    obtain ⟨H,hH,eH⟩ := W.back y
    have at' : G (e (W.map y)).val = (W.map y).val :=
      eG.self_of_nhds.trans (congrArg Subtype.val (e.symm_apply_apply _))
    refine ⟨H ∘ G,ContDiffAt.comp _ (at' ▸ hH) hG,?_⟩
    filter_upwards [(e.continuous.comp W.opened.continuous).continuousAt.eventually eG,eH] with z hz k
    change H (G (e (W.map z)).val) = z
    change G (e (W.map z)).val = (e.symm (e (W.map z))).val at hz
    rw [hz,e.symm_apply_apply,k]

lemma diffeo_local (h : SmoothSubmanifold n A) (e : A ≃ₜ M) (f : SmoothAlong fun x => (e x).val)
    (g : SmoothAlong fun y => (e.symm y).val) : LocalDiffeomorphism n e := fun x => by
  obtain ⟨W,hW⟩ := window_exists h x
  exact ⟨W,W.carry e f g,⟨0,hW⟩,fun _ => rfl⟩

/-- The lift of a field read in two parametrizations that match under `q`. -/
lemma lift_steep {q : A → M} (loc : LocalDiffeomorphism n q) {v : M → Point N}
    (tan : ∀ p, v p ∈ velocities M p.val) {F : Point n → A} {G : Point n → M} (hF : Immersed F)
    (hG : Immersed G) (oF : IsOpenMap F) (oG : IsOpenMap G) (c : ∀ y, q (F y) = G y)
    {y a : Point n} (e : steep G y a = v (G y)) : lift loc v (F y) = steep F y a := by
  obtain ⟨r,hr,ir⟩ := hF.local_inj y
  obtain ⟨s,hs,is⟩ := hG.local_inj y
  have h : 0 < min r s := lt_min hr hs
  obtain ⟨σ,eσ⟩ := hF.window oF y h (ir.mono (ball_subset_ball (min_le_left _ _)))
  obtain ⟨τ,eτ⟩ := hG.window oG y h (is.mono (ball_subset_ball (min_le_right _ _)))
  have o : Over q σ τ := fun z => by rw [eσ,eτ,c]
  have zσ : σ.map 0 = F y := by rw [eσ,blow_zero]
  have zτ : τ.map 0 = G y := by rw [eτ,blow_zero]
  have l := lift_eq loc tan o 0
  have p := τ.slope_pull 0 (tan _)
  rw [hF.window_slope h eσ,zσ,blow_zero] at l
  rw [hG.window_slope h eτ,zτ,blow_zero] at p
  rw [l]
  exact congrArg (steep F y) (hG.inj y (p.trans e.symm))

/-- A parametrization after an affine change of the plane. -/
def slide (F : Point n → M) (L : Point n →L[ℝ] Point n) (c y : Point n) : M := F (L y+c)

lemma Immersed.slide_steep {F : Point n → M} (hF : Immersed F) (L : Point n →L[ℝ] Point n)
    (c y : Point n) : steep (slide F L c) y = (steep F (L y+c)).comp L :=
  ((hF.der (L y+c)).comp (g := fun y => (F y).val) y (L.hasFDerivAt.add_const c)).fderiv

lemma Immersed.slide {F : Point n → M} (hF : Immersed F) {L : Point n →L[ℝ] Point n}
    (inj : Function.Injective L) (c : Point n) : Immersed (slide F L c) where
  smooth := hF.smooth.comp (L.contDiff.add contDiff_const)
  inj y := by
    rw [hF.slide_steep]
    exact (hF.inj _).comp inj
end general

/-- The plane with its second axis turned over when `ε` is minus one. -/
def flip (ε : ℝ) : Point 2 →L[ℝ] Point 2 := LinearMap.toContinuousLinearMap
  { toFun := fun a => !₂[a 0,ε*a 1]
    map_add' := fun a b => by ext i; fin_cases i <;> simp [mul_add]
    map_smul' := fun r a => by ext i; fin_cases i <;> simp [mul_left_comm] }

lemma flip_zero (ε : ℝ) (a : Point 2) : flip ε a 0 = a 0 := rfl
lemma flip_one (ε : ℝ) (a : Point 2) : flip ε a 1 = ε*a 1 := rfl

section flip
variable {ε : ℝ} (hε : ε^2 = 1)
include hε
lemma flip_twice (a : Point 2) : flip ε (flip ε a) = a := by
  ext i
  fin_cases i
  · rfl
  · change ε*(ε*a 1) = a 1
    linear_combination a 1*hε

lemma flip_inj : Function.Injective (flip ε) :=
  Function.LeftInverse.injective (g := flip ε) (flip_twice hε)
end flip

/-- The unit step along the first axis. -/
def east : Point 2 := !₂[1,0]

/-- Motion of space along the axis of the sphere. -/
def pushed (κ ε : ℝ) (p : Point 3) : Point 3 :=
  !₂[p 0/cosh κ/(1+tanh κ*p 2),ε*p 1/cosh κ/(1+tanh κ*p 2),(p 2+tanh κ)/(1+tanh κ*p 2)]

private lemma tall (p : UnitTwoSphere) : |p.val 2| ≤ 1 := by
  rw [← sq_le_one_iff_abs_le_one]
  nlinarith [globe_sum p,sq_nonneg (p.val 0),sq_nonneg (p.val 1)]

private lemma bottom (κ : ℝ) (p : UnitTwoSphere) : 0 < 1+tanh κ*p.val 2 := by
  have : |tanh κ*p.val 2| < 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (tall p)).trans_lt (abs_tanh_lt_one κ)
  linarith [(abs_lt.mp this).1]

private lemma sech (κ : ℝ) : (cosh κ^2)⁻¹ = 1-tanh κ^2 := by
  have := cosh_pos κ
  rw [tanh_eq_sinh_div_cosh]
  field_simp
  linarith [cosh_sq κ]

section push
variable {ε : ℝ} (hε : ε^2 = 1)

def push (κ : ℝ) (p : UnitTwoSphere) : UnitTwoSphere := ⟨pushed κ ε p.val,by
  have b := (bottom κ p).ne'
  have c := (cosh_pos κ).ne'
  have g := globe_sum p
  rw [mem_sphere_zero_iff_norm,← sq_eq_sq₀ (norm_nonneg _) zero_le_one,EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_three]
  simp only [Real.norm_eq_abs,sq_abs]
  change (p.val 0/cosh κ/(1+tanh κ*p.val 2))^2+(ε*p.val 1/cosh κ/(1+tanh κ*p.val 2))^2+
    ((p.val 2+tanh κ)/(1+tanh κ*p.val 2))^2 = 1^2
  have e : (p.val 0/cosh κ/(1+tanh κ*p.val 2))^2+(ε*p.val 1/cosh κ/(1+tanh κ*p.val 2))^2+
      ((p.val 2+tanh κ)/(1+tanh κ*p.val 2))^2 =
      ((cosh κ^2)⁻¹*(p.val 0^2+ε^2*p.val 1^2)+(p.val 2+tanh κ)^2)/(1+tanh κ*p.val 2)^2 := by
    field_simp
  rw [e,sech,hε,div_eq_iff (pow_ne_zero 2 b)]
  linear_combination (1-tanh κ^2)*g⟩

lemma push_val (κ : ℝ) (p : UnitTwoSphere) : (push hε κ p).val = pushed κ ε p.val := rfl
lemma push_two (κ : ℝ) (p : UnitTwoSphere) :
    (push hε κ p).val 2 = (p.val 2+tanh κ)/(1+tanh κ*p.val 2) := rfl

private lemma push_back (κ : ℝ) (p : UnitTwoSphere) : push hε (-κ) (push hε κ p) = p := by
  refine Subtype.ext ?_
  have b := (bottom κ p).ne'
  have c := (cosh_pos κ).ne'
  have s := sech κ
  have t : 1-tanh κ^2 ≠ 0 := s ▸ inv_ne_zero (pow_ne_zero 2 c)
  have d : 1+ -tanh κ*((p.val 2+tanh κ)/(1+tanh κ*p.val 2)) =
      (1-tanh κ^2)/(1+tanh κ*p.val 2) := by
    field_simp
    ring
  have s' : cosh κ^2*(1-tanh κ^2) = 1 := by rw [← s]; exact mul_inv_cancel₀ (pow_ne_zero 2 c)
  ext i
  fin_cases i
  · change p.val 0/cosh κ/(1+tanh κ*p.val 2)/cosh (-κ)/
      (1+tanh (-κ)*((p.val 2+tanh κ)/(1+tanh κ*p.val 2))) = p.val 0
    rw [cosh_neg,tanh_neg,d]
    field_simp
    linear_combination -p.val 0*s'
  · change ε*(ε*p.val 1/cosh κ/(1+tanh κ*p.val 2))/cosh (-κ)/
      (1+tanh (-κ)*((p.val 2+tanh κ)/(1+tanh κ*p.val 2))) = p.val 1
    rw [cosh_neg,tanh_neg,d]
    field_simp
    linear_combination p.val 1*hε-p.val 1*s'
  · change ((p.val 2+tanh κ)/(1+tanh κ*p.val 2)+tanh (-κ))/
      (1+tanh (-κ)*((p.val 2+tanh κ)/(1+tanh κ*p.val 2))) = p.val 2
    have n : (p.val 2+tanh κ)/(1+tanh κ*p.val 2)+ -tanh κ =
        p.val 2*(1-tanh κ^2)/(1+tanh κ*p.val 2) := by
      rw [← sub_eq_add_neg,div_sub' b]
      congr 1
      ring
    rw [tanh_neg,d,n,div_div_div_cancel_right₀ b,mul_div_cancel_right₀ _ t]

private lemma push_along (κ : ℝ) : SmoothAlong fun p => (push hε κ p).val := fun p => by
  refine ⟨pushed κ ε,?_,Eventually.of_forall fun _ => rfl⟩
  have x (i : Fin 3) : ContDiffAt ℝ ∞ (fun p : Point 3 => p i) p.val :=
    (contDiff_euclidean.mp contDiff_id i).contDiffAt
  have b := (bottom κ p).ne'
  have d : ContDiffAt ℝ ∞ (fun p : Point 3 => 1+tanh κ*p 2) p.val :=
    contDiffAt_const.add (contDiffAt_const.mul (x 2))
  refine contDiffAt_euclidean.mpr fun i => ?_
  fin_cases i
  · exact ((x 0).div_const _).div d b
  · exact ((contDiffAt_const.mul (x 1)).div_const _).div d b
  · exact ((x 2).add contDiffAt_const).div d b

private lemma push_cont (κ : ℝ) : Continuous (push hε κ) := by
  refine continuous_induced_rng.mpr (continuous_iff_continuousAt.mpr fun p => ?_)
  obtain ⟨G,hG,eG⟩ := push_along hε κ p
  exact ((hG.continuousAt.comp continuous_subtype_val.continuousAt).congr eG)

/-- The motion of the sphere by `κ`. It keeps the poles. -/
def pushMap (κ : ℝ) : UnitTwoSphere ≃ₜ UnitTwoSphere where
  toFun := push hε κ
  invFun := push hε (-κ)
  left_inv := push_back hε κ
  right_inv p := by
    have := push_back hε (-κ) p
    rwa [neg_neg] at this
  continuous_toFun := push_cont hε κ
  continuous_invFun := push_cont hε (-κ)

/-- The motion is a diffeomorphism of the sphere. -/
theorem push_diffeo (κ : ℝ) : AmbientDiffeomorphism (push hε κ) :=
  ⟨pushMap hε κ,fun _ => rfl,push_along hε κ,push_along hε (-κ)⟩

lemma push_local (κ : ℝ) : LocalDiffeomorphism 2 (pushMap hε κ) :=
  diffeo_local sphere_smooth _ (push_along hε κ) (push_along hε (-κ))

/-- On the cylinder the motion is a step to the side, with a turn over for `ε = -1`. -/
lemma push_roll (c : ℝ) (y : Point 2) (sign : ε = 1 ∨ ε = -1) :
    push hε (2*π*c) (roll y) = slide roll (flip ε) (c•east) y := by
  refine Subtype.ext ?_
  have c1 := (cosh_pos (2*π*c)).ne'
  have c2 := (cosh_pos (2*π*y 0)).ne'
  have c3 := (cosh_pos (2*π*y 0+2*π*c)).ne'
  have a0 : 2*π*(flip ε y+c•east) 0 = 2*π*y 0+2*π*c := by
    change 2*π*(y 0+c*1) = _
    ring
  have a1 : 2*π*(flip ε y+c•east) 1 = ε*(2*π*y 1) := by
    change 2*π*(ε*y 1+c*0) = _
    ring
  have d : 1+tanh (2*π*c)*tanh (2*π*y 0) =
      cosh (2*π*y 0+2*π*c)/(cosh (2*π*c)*cosh (2*π*y 0)) := by
    rw [tanh_eq_sinh_div_cosh,tanh_eq_sinh_div_cosh,cosh_add]
    field_simp
  have co : cos (ε*(2*π*y 1)) = cos (2*π*y 1) := by
    rcases sign with rfl | rfl
    · rw [one_mul]
    · rw [neg_one_mul,cos_neg]
  have si : sin (ε*(2*π*y 1)) = ε*sin (2*π*y 1) := by
    rcases sign with rfl | rfl
    · rw [one_mul,one_mul]
    · rw [neg_one_mul,sin_neg,neg_one_mul]
  ext i
  fin_cases i
  · change (roll y).val 0/cosh (2*π*c)/(1+tanh (2*π*c)*(roll y).val 2) = (roll _).val 0
    rw [roll_zero,roll_two,roll_zero,a0,a1,d,co]
    field_simp
  · change ε*(roll y).val 1/cosh (2*π*c)/(1+tanh (2*π*c)*(roll y).val 2) = (roll _).val 1
    rw [roll_one,roll_two,roll_one,a0,a1,d,si]
    field_simp
  · change ((roll y).val 2+tanh (2*π*c))/(1+tanh (2*π*c)*(roll y).val 2) = (roll _).val 2
    rw [roll_two,roll_two,a0,d,tanh_eq_sinh_div_cosh,tanh_eq_sinh_div_cosh,tanh_eq_sinh_div_cosh,
      sinh_add]
    field_simp

lemma push_height (κ : ℝ) (p : UnitTwoSphere) : tanh κ ≤ (push hε κ p).val 2 ↔ 0 ≤ p.val 2 := by
  rw [push_two,le_div_iff₀ (bottom κ p)]
  have t := tanh_sq_lt_one κ
  constructor
  · intro h
    by_contra k
    push Not at k
    nlinarith
  · intro h
    nlinarith
end push

end
end Kinsey.TopologyOfSurfaces.Chapter11
