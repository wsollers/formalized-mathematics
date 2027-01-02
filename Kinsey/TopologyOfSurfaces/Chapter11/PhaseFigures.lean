import Kinsey.TopologyOfSurfaces.Chapter11.CurvedIndex

/-! The critical points drawn in Fig. 11.11, and their division into the sectors of
Fig. 11.12. The center is drawn with circles instead of ellipses. -/

namespace Kinsey.TopologyOfSurfaces.Chapter11
open Set Filter Topology
open scoped Real ComplexConjugate
noncomputable section

namespace Phase

def sink (z : ℂ) : ℂ := -z
def source (z : ℂ) : ℂ := z
/-- A center for `a = 0`, a focus for `a ≠ 0`. -/
def whirl (a b : ℝ) (z : ℂ) : ℂ := (a+b*Complex.I)*z
def saddle (z : ℂ) : ℂ := -conj z
/-- The middle line of the drawing is the imaginary axis, traversed upwards. -/
def dipole (z : ℂ) : ℂ := -Complex.I*z^2

/-- The line of the dipole that is at `z` at time zero. -/
def loopLine (z : ℂ) (t : ℝ) : ℂ := z/(1+t*Complex.I*z)

lemma whirl_zero {a b : ℝ} (hb : b ≠ 0) (z : ℂ) : whirl a b z = 0 ↔ z = 0 := by
  have : (a+b*Complex.I : ℂ) ≠ 0 := fun h => hb (by simpa using congrArg Complex.im h)
  simp [whirl,this]

lemma loopLine_deriv {z : ℂ} {t : ℝ} (h : 1+t*Complex.I*z ≠ 0) :
    HasDerivAt (loopLine z) (dipole (loopLine z t)) t := by
  have k : HasDerivAt (fun t : ℝ => 1+(t:ℂ)*Complex.I*z) (Complex.I*z) t := by
    simpa using (((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const Complex.I).mul_const z).const_add 1
  have q := (hasDerivAt_const t z).div k h
  refine q.congr_deriv ?_
  unfold dipole loopLine
  field_simp
  ring

lemma loopLine_ne {z : ℂ} (h : z.re ≠ 0) (t : ℝ) : 1+t*Complex.I*z ≠ 0 := by
  intro e
  have a := congrArg Complex.re e
  have b := congrArg Complex.im e
  simp at a b
  rcases b with rfl|b
  · simp at a
  · exact h b

lemma loopLine_end {z : ℂ} (h : z ≠ 0) {l : Filter ℝ} (hl : Tendsto (fun t : ℝ => |t|) l atTop) :
    Tendsto (loopLine z) l (𝓝 0) := by
  have n : 0 < ‖z‖ := norm_pos_iff.mpr h
  have g : Tendsto (fun t : ℝ => 1+(t:ℂ)*Complex.I*z) l (Bornology.cobounded ℂ) := by
    refine tendsto_norm_atTop_iff_cobounded.mp ?_
    refine tendsto_atTop_mono (fun t => ?_)
      (tendsto_atTop_add_const_right _ (-1:ℝ) (hl.atTop_mul_const n))
    have k := norm_sub_norm_le ((t:ℂ)*Complex.I*z) (-1)
    rw [norm_mul,norm_mul,Complex.norm_I,Complex.norm_real,norm_neg,norm_one,mul_one,
      sub_neg_eq_add,add_comm _ (1:ℂ)] at k
    rw [Real.norm_eq_abs] at k
    linarith
  have := (tendsto_inv₀_cobounded.comp g).const_mul z
  rw [mul_zero] at this
  exact this.congr fun t => (div_eq_mul_inv _ _).symm

lemma loopLine_circle {z : ℂ} (h : z.re ≠ 0) (t : ℝ) :
    ((loopLine z t)⁻¹).re = (z⁻¹).re := by
  have n : z ≠ 0 := by rintro rfl; exact h rfl
  have e : (loopLine z t)⁻¹ = z⁻¹+t*Complex.I := by
    rw [loopLine,inv_div]; field_simp
  rw [e]; simp

lemma spiral_flow (a b : ℝ) (z : ℂ) (t : ℝ) :
    HasDerivAt (spiral a b z) (whirl a b (spiral a b z t)) t :=
  ((((hasDerivAt_id' t).ofReal_comp.mul_const
    ((a : ℂ)+b*Complex.I)).cexp).mul_const z).congr_deriv (by
      simp only [spiral,whirl,Complex.ofReal_one,one_mul]; ring)

lemma cross_deriv (t : ℝ) (z : ℂ) :
    HasDerivAt (fun t => cross t z) (saddle (cross t z)) t := by
  have e : (fun t => cross t z) = fun t =>
      ((Real.exp (-t)*z.re : ℝ) : ℂ)+(Real.exp t*z.im : ℝ)*Complex.I := by
    funext t; exact Complex.mk_eq_add_mul_I _ _
  rw [e]
  have a := (((hasDerivAt_neg' t).exp).mul_const z.re).ofReal_comp
  have b := (((Real.hasDerivAt_exp t).mul_const z.im).ofReal_comp).mul_const Complex.I
  refine (a.add b).congr_deriv ?_
  refine Complex.ext ?_ ?_
  · rw [Complex.add_re,Complex.ofReal_re,Complex.re_ofReal_mul,Complex.I_re]
    simp [saddle,cross]
  · rw [Complex.add_im,Complex.ofReal_im,Complex.im_ofReal_mul,Complex.I_im]
    simp [saddle,cross]

end Phase
open Phase

/-- The six pictures: a sink, a center, a source, a focus, a saddle point and a dipole. In
each the origin is the only critical point, and the flow lines run as drawn. Arbitrarily
small changes of a center give a focus. -/
theorem figure_11_11 :
    ((∀ z, sink z = 0 ↔ z = 0) ∧ ∀ z : ℂ, (fun t : ℝ => (Real.exp (-t) : ℂ)*z) ∈ Portrait sink univ ∧
      Tendsto (fun t : ℝ => (Real.exp (-t) : ℂ)*z) atTop (𝓝 0)) ∧
    (∀ b : ℝ, b ≠ 0 → (∀ z, whirl 0 b z = 0 ↔ z = 0) ∧
      ∀ z, spiral 0 b z ∈ Portrait (whirl 0 b) univ ∧ (∀ t, ‖spiral 0 b z t‖ = ‖z‖) ∧
        Function.Periodic (spiral 0 b z) (2*π/b)) ∧
    ((∀ z, source z = 0 ↔ z = 0) ∧ ∀ z : ℂ, (fun t : ℝ => (Real.exp t : ℂ)*z) ∈ Portrait source univ ∧
      Tendsto (fun t : ℝ => (Real.exp t : ℂ)*z) atBot (𝓝 0)) ∧
    (∀ a b : ℝ, a < 0 → b ≠ 0 → (∀ z, whirl a b z = 0 ↔ z = 0) ∧
      ∀ z ≠ 0, spiral a b z ∈ Portrait (whirl a b) univ ∧ (∀ t, spiral a b z t ≠ 0) ∧
        Tendsto (spiral a b z) atTop (𝓝 0) ∧
        ∀ t, ∃ ρ : ℝ, 0 < ρ ∧ spiral a b z t = ρ*Complex.exp ((b*t : ℝ)*Complex.I)*z) ∧
    ((∀ z, saddle z = 0 ↔ z = 0) ∧ ∀ z : ℂ, (fun t => cross t z) ∈ Portrait saddle univ ∧
      (∀ t, (cross t z).re*(cross t z).im = z.re*z.im) ∧
      (z.im = 0 → Tendsto (fun t => cross t z) atTop (𝓝 0)) ∧
      (z.re = 0 → Tendsto (fun t => cross t z) atBot (𝓝 0))) ∧
    ((∀ z, dipole z = 0 ↔ z = 0) ∧ ∀ z : ℂ, z.re ≠ 0 → loopLine z ∈ Portrait dipole univ ∧
      loopLine z 0 = z ∧ (∀ t, ((loopLine z t)⁻¹).re = (z⁻¹).re) ∧
      Tendsto (loopLine z) atTop (𝓝 0) ∧ Tendsto (loopLine z) atBot (𝓝 0)) ∧
    (∀ b : ℝ, b ≠ 0 → ∀ ε > 0, ∃ a : ℝ, a < 0 ∧ ∀ z, ‖whirl a b z-whirl 0 b z‖ ≤ ε*‖z‖) := by
  have scale {f : ℝ → ℝ} {l : Filter ℝ} (h : Tendsto f l (𝓝 0)) (z : ℂ) :
      Tendsto (fun t => (f t : ℂ)*z) l (𝓝 0) := by
    have := ((Complex.continuous_ofReal.tendsto 0).comp h).mul_const z
    simpa using this
  refine ⟨⟨fun z => neg_eq_zero,fun z => ⟨fun t _ => ?_,
    scale Real.tendsto_exp_neg_atTop_nhds_zero z⟩⟩,?_,⟨fun z => Iff.rfl,fun z =>
    ⟨fun t _ => ((Real.hasDerivAt_exp t).ofReal_comp.mul_const z).congr_deriv rfl,
      scale Real.tendsto_exp_atBot z⟩⟩,?_,⟨fun z => by simp [saddle],fun z =>
    ⟨fun t _ => cross_deriv t z,fun t => ?_,fun h => ?_,fun h => ?_⟩⟩,
    ⟨fun z => by simp [dipole],fun z h => ⟨fun t _ => loopLine_deriv (loopLine_ne h t),
      by simp [loopLine],loopLine_circle h,?_,?_⟩⟩,?_⟩
  · refine (((hasDerivAt_neg' t).exp).ofReal_comp.mul_const z).congr_deriv ?_
    simp [sink]
  · intro b hb
    refine ⟨whirl_zero hb,fun z => ⟨fun t _ => ?_,fun t => ?_,fun t => ?_⟩⟩
    · exact spiral_flow 0 b z t
    · unfold spiral; rw [norm_mul,Complex.norm_exp]; simp
    · unfold spiral
      have hb' := Complex.ofReal_ne_zero.mpr hb
      have e : ((t+2*π/b : ℝ) : ℂ)*((0:ℝ)+b*Complex.I) =
          t*((0:ℝ)+b*Complex.I)+2*π*Complex.I := by
        push_cast; field_simp; ring
      rw [e,Complex.exp_add,Complex.exp_two_pi_mul_I,mul_one]
  · intro a b ha hb
    refine ⟨whirl_zero hb,fun z hz => ?_⟩
    have p (t : ℝ) : spiral a b z t = (Real.exp (a*t) : ℝ)*Complex.exp ((b*t : ℝ)*Complex.I)*z := by
      unfold spiral
      rw [Complex.ofReal_exp,← Complex.exp_add]
      congr 2; push_cast; ring
    refine ⟨fun t _ => spiral_flow a b z t,fun t => mul_ne_zero (Complex.exp_ne_zero _) hz,?_,
      fun t => ⟨_,Real.exp_pos _,p t⟩⟩
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    have l : Tendsto (fun t => Real.exp (a*t)*‖z‖) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg ha)).mul_const ‖z‖
    refine l.congr fun t => ?_
    rw [p,norm_mul,norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one,Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]
  · change Real.exp (-t)*z.re*(Real.exp t*z.im) = _
    have := Real.exp_add (-t) t
    rw [neg_add_cancel,Real.exp_zero] at this
    linear_combination -(z.re*z.im)*this
  · refine (scale Real.tendsto_exp_neg_atTop_nhds_zero z).congr fun t => ?_
    exact Complex.ext (Complex.re_ofReal_mul _ _) (by rw [Complex.im_ofReal_mul]; simp [cross,h])
  · refine (scale Real.tendsto_exp_atBot z).congr fun t => ?_
    exact Complex.ext (by rw [Complex.re_ofReal_mul]; simp [cross,h]) (Complex.im_ofReal_mul _ _)
  · exact loopLine_end (by rintro rfl; exact h rfl) tendsto_abs_atTop_atTop
  · exact loopLine_end (by rintro rfl; exact h rfl) tendsto_abs_atBot_atTop
  · intro b _ ε hε
    refine ⟨-ε,by linarith,fun z => le_of_eq ?_⟩
    have : whirl (-ε) b z-whirl 0 b z = ((-ε : ℝ) : ℂ)*z := by unfold whirl; push_cast; ring
    rw [this,norm_mul,Complex.norm_real,norm_neg,Real.norm_of_nonneg hε.le]
abbrev IsolatedCriticalPointTypes := figure_11_11

namespace Phase

/-- A power map on the quadrant, turned so that the first edge has direction `α`. -/
private lemma chart {g : ℂ → ℂ} (cg : Continuous g) {W : Set ℂ}
    (big : ∀ R : ℝ, ∃ M : ℝ, ∀ z, ‖g z‖ ≤ R → ‖z‖ ≤ M) (inj : InjOn g Quadrant)
    (im : g '' Quadrant = W) : ∃ e : Quadrant ≃ₜ ↥(W ∩ univ), ∀ p, (e p).val = g p.val := by
  have closedQ : IsClosed Quadrant :=
    (isClosed_le continuous_const Complex.continuous_re).inter
      (isClosed_le continuous_const Complex.continuous_im)
  have pg : IsProperMap g := isProperMap_iff_isCompact_preimage.mpr ⟨cg,fun K hK => by
    obtain ⟨R,hR⟩ := hK.isBounded.exists_norm_le
    obtain ⟨M,hM⟩ := big R
    refine Metric.isCompact_of_isClosed_isBounded (hK.isClosed.preimage cg) ?_
    exact isBounded_iff_forall_norm_le.mpr ⟨M,fun z hz => hM z (hR _ hz)⟩⟩
  have c : IsClosedEmbedding (fun p : Quadrant => g p.val) :=
    IsClosedEmbedding.of_continuous_injective_isClosedMap (cg.comp continuous_subtype_val)
      (fun p q h => Subtype.ext (inj p.2 q.2 h))
      (pg.isClosedMap.comp closedQ.isClosedMap_subtype_val)
  have e : range (fun p : Quadrant => g p.val) = W ∩ univ := by
    rw [inter_univ,← im,image_eq_range]
  exact ⟨c.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr e),fun p => rfl⟩

lemma quadrant_polar {z : ℂ} (h : z ∈ Quadrant) :
    ∃ φ ∈ Icc 0 (π/2), z = ‖z‖*Complex.exp (φ*Complex.I) := by
  refine ⟨Complex.arg z,⟨Complex.arg_nonneg_iff.mpr h.2,?_⟩,(Complex.norm_mul_exp_arg_mul_I z).symm⟩
  exact (abs_le.mp (Complex.abs_arg_le_pi_div_two_iff.mpr h.1)).2

lemma polar_quadrant {ρ φ : ℝ} (hρ : 0 ≤ ρ) (h : φ ∈ Icc 0 (π/2)) :
    (ρ:ℂ)*Complex.exp (φ*Complex.I) ∈ Quadrant := by
  refine ⟨?_,?_⟩
  · rw [Complex.re_ofReal_mul,Complex.exp_ofReal_mul_I_re]
    exact mul_nonneg hρ (Real.cos_nonneg_of_mem_Icc ⟨by linarith [h.1,Real.pi_pos],h.2⟩)
  · rw [Complex.im_ofReal_mul,Complex.exp_ofReal_mul_I_im]
    exact mul_nonneg hρ (Real.sin_nonneg_of_nonneg_of_le_pi h.1 (by linarith [h.2,Real.pi_pos]))

lemma dir_norm (α : ℝ) : ‖Complex.exp (α*Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I α

/-- The quadrant placed between perpendicular directions. -/
lemma quarter (α : ℝ) : ∃ e : Quadrant ≃ₜ ↥(wedge 0 α (α+π/2) ∩ univ),
    (∀ p, (e p).val = Complex.exp (α*Complex.I)*p.val) ∧
    (∀ p, p.val.im = 0 ↔ (e p).val ∈ ray 0 α) ∧
    ∀ p, p.val.re = 0 ↔ (e p).val ∈ ray 0 (α+π/2) := by
  have n := Complex.exp_ne_zero (α*Complex.I)
  obtain ⟨e,he⟩ := chart (g := fun z => Complex.exp (α*Complex.I)*z) (W := wedge 0 α (α+π/2))
    (by fun_prop) (fun R => ⟨R,fun z h => by rwa [norm_mul,dir_norm,one_mul] at h⟩)
    (fun z _ w _ h => mul_left_cancel₀ n h) (by
      ext w; constructor
      · rintro ⟨z,hz,rfl⟩
        obtain ⟨φ,hφ,h⟩ := quadrant_polar hz
        refine ⟨‖z‖,norm_nonneg _,α+φ,⟨by linarith [hφ.1],by linarith [hφ.2]⟩,?_⟩
        conv_lhs => rw [h]
        push_cast; rw [add_mul,Complex.exp_add]; ring
      · rintro ⟨ρ,hρ,θ,hθ,rfl⟩
        refine ⟨_,polar_quadrant hρ (φ := θ-α) ⟨by linarith [hθ.1],by linarith [hθ.2]⟩,?_⟩
        have : (θ:ℂ)*Complex.I = α*Complex.I+(θ-α : ℝ)*Complex.I := by push_cast; ring
        rw [this,Complex.exp_add]; ring)
  have i : Complex.exp ((α+π/2 : ℝ)*Complex.I) = Complex.exp (α*Complex.I)*Complex.I := by
    push_cast; rw [add_mul,Complex.exp_add,Complex.exp_pi_div_two_mul_I]
  refine ⟨e,he,fun p => ?_,fun p => ?_⟩
  · rw [he]; constructor
    · intro h
      refine ⟨p.val.re,p.2.1,?_⟩
      rw [show (p.val.re : ℂ) = p.val from Complex.ext rfl (by simp [h])]; ring
    · rintro ⟨ρ,-,h⟩
      have : p.val = ρ := mul_left_cancel₀ n (by rw [h]; ring)
      rw [this]; simp
  · rw [he]; constructor
    · intro h
      refine ⟨p.val.im,p.2.2,?_⟩
      have q : p.val = p.val.im*Complex.I := Complex.ext (by simp [h]) (by simp)
      rw [i]; conv_lhs => rw [q]
      ring
    · rintro ⟨ρ,-,h⟩
      have : p.val = ρ*Complex.I := mul_left_cancel₀ n (by rw [h,i]; ring)
      rw [this]; simp

/-- The quadrant opened to a half plane by squaring. -/
lemma half (α : ℝ) : ∃ e : Quadrant ≃ₜ ↥(wedge 0 α (α+π) ∩ univ),
    (∀ p, (e p).val = Complex.exp (α*Complex.I)*p.val^2) ∧
    (∀ p, p.val.im = 0 ↔ (e p).val ∈ ray 0 α) ∧
    ∀ p, p.val.re = 0 ↔ (e p).val ∈ ray 0 (α+π) := by
  have n := Complex.exp_ne_zero (α*Complex.I)
  obtain ⟨e,he⟩ := chart (g := fun z => Complex.exp (α*Complex.I)*z^2) (W := wedge 0 α (α+π))
    (by fun_prop) (fun R => ⟨max R 1,fun z h => by
      rw [norm_mul,dir_norm,one_mul,norm_pow] at h
      by_contra! c
      have a := (le_max_left R 1).trans_lt c
      have b := (le_max_right R 1).trans_lt c
      nlinarith⟩)
    (fun z hz w hw h => by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (mul_left_cancel₀ n h) with h|h
      · exact h
      · have a := congrArg Complex.re h
        have b := congrArg Complex.im h
        simp only [Complex.neg_re,Complex.neg_im] at a b
        exact Complex.ext (by linarith [hz.1,hw.1]) (by linarith [hz.2,hw.2])) (by
      ext w; constructor
      · rintro ⟨z,hz,rfl⟩
        obtain ⟨φ,hφ,h⟩ := quadrant_polar hz
        refine ⟨‖z‖^2,by positivity,α+2*φ,⟨by linarith [hφ.1],by linarith [hφ.2]⟩,?_⟩
        have e : Complex.exp ((α+2*φ : ℝ)*Complex.I) =
            Complex.exp (α*Complex.I)*Complex.exp (φ*Complex.I)^2 := by
          rw [← Complex.exp_nat_mul,← Complex.exp_add]; push_cast; ring_nf
        rw [e]; conv_lhs => rw [h]
        push_cast; ring
      · rintro ⟨ρ,hρ,θ,hθ,rfl⟩
        refine ⟨_,polar_quadrant (Real.sqrt_nonneg ρ) (φ := (θ-α)/2)
          ⟨by linarith [hθ.1],by linarith [hθ.2]⟩,?_⟩
        have e : Complex.exp (θ*Complex.I) =
            Complex.exp (α*Complex.I)*Complex.exp (((θ-α)/2 : ℝ)*Complex.I)^2 := by
          rw [← Complex.exp_nat_mul,← Complex.exp_add]; push_cast; ring_nf
        have q : ((Real.sqrt ρ : ℝ):ℂ)^2 = ρ := by exact_mod_cast Real.sq_sqrt hρ
        change Complex.exp (α*Complex.I)*(_*_)^2 = _
        rw [e,mul_pow,q]; ring)
  have i : Complex.exp ((α+π : ℝ)*Complex.I) = -Complex.exp (α*Complex.I) := by
    push_cast; rw [add_mul,Complex.exp_add,Complex.exp_pi_mul_I]; ring
  refine ⟨e,he,fun p => ?_,fun p => ?_⟩
  · rw [he]; constructor
    · intro h
      refine ⟨p.val.re^2,by positivity,?_⟩
      have q : (p.val.re : ℂ) = p.val := Complex.ext rfl (by simp [h])
      push_cast; rw [q]; ring
    · rintro ⟨ρ,hρ,h⟩
      have h : p.val^2 = ρ := mul_left_cancel₀ n (by rw [h]; ring)
      have a := congrArg Complex.re h
      have b := congrArg Complex.im h
      simp only [pow_two,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im] at a b
      by_contra c
      have r : p.val.re = 0 := by
        have : p.val.re*p.val.im = 0 := by linarith
        exact (mul_eq_zero.mp this).resolve_right c
      rw [r] at a
      have := mul_self_pos.mpr c
      linarith
  · rw [he]; constructor
    · intro h
      refine ⟨p.val.im^2,by positivity,?_⟩
      have q : p.val = p.val.im*Complex.I := Complex.ext (by simp [h]) (by simp)
      rw [i]; conv_lhs => rw [q]
      rw [mul_pow,Complex.I_sq]; push_cast; ring
    · rintro ⟨ρ,hρ,h⟩
      have h : p.val^2 = -ρ := mul_left_cancel₀ n (by rw [h,i]; ring)
      have a := congrArg Complex.re h
      have b := congrArg Complex.im h
      simp only [pow_two,Complex.mul_re,Complex.mul_im,Complex.neg_re,Complex.neg_im,
        Complex.ofReal_re,Complex.ofReal_im] at a b
      by_contra c
      have r : p.val.im = 0 := by
        have : p.val.re*p.val.im = 0 := by linarith
        exact (mul_eq_zero.mp this).resolve_left c
      rw [r] at a
      have := mul_self_pos.mpr c
      linarith

/-- A curve that solves the equation itself. -/
lemma along_flow {v : ℂ → ℂ} {γ : ℝ → ℂ} (h : ∀ t, HasDerivAt γ (v (γ t)) t) : Along v γ :=
  ⟨id,γ,strictMono_id,continuous_id,fun t _ => h t,fun _ => rfl⟩

/-- A curve `t ↦ c/(w+λσ(t))` that runs along a line of the dipole at another speed. -/
lemma along_dipole {c w : ℂ} {μ : ℝ} (hμ : (μ:ℂ) = Complex.I*c) {σ : ℝ → ℝ}
    (mono : StrictMono σ) (cσ : Continuous σ) (n : ∀ t, w+μ*σ t ≠ 0) {γ : ℝ → ℂ}
    (hγ : ∀ t, γ t = c/(w+μ*σ t)) : Along dipole γ := by
  refine ⟨σ,fun s => c/(w+μ*s),mono,cσ,?_,fun t => (hγ t).symm⟩
  rintro _ ⟨t,rfl⟩
  have k : HasDerivAt (fun s : ℝ => w+(μ:ℂ)*s) μ (σ t) := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := σ t)).const_mul (μ:ℂ)).const_add w
  refine ((hasDerivAt_const _ c).div k (n t)).congr_deriv ?_
  unfold dipole
  have := n t
  field_simp
  rw [hμ]; ring

lemma sectored {v : ℂ → ℂ} (cv : Continuous v) (nv : ∀ z ≠ 0, v z ≠ 0) {n : ℕ} {s : ℕ → Sector}
    (θ : ℕ → ℝ) (close : θ n = θ 0+2*π) (h : ∀ i < n, θ i < θ (i+1) ∧ θ (i+1) < θ i+2*π ∧
      SectorDrawing (s i) v (fun z => z) (θ i) (θ (i+1))) : Sectored v 0 n s :=
  ⟨fun z => z,θ,IsOpenEmbedding.id,rfl,by simpa using figure_11_6,cv.continuousOn,nv,close,h⟩

lemma corner_zero : corner.val = 0 := rfl

/-- The square of the conjugate along a passing line, whose inverse runs along a loop. -/
lemma loop_time (q : ℂ) (t : ℝ) : conj (cross t q)^2 = conj q^2+
    (((Real.exp (-t)*q.re)^2-(Real.exp t*q.im)^2-(q.re^2-q.im^2) : ℝ) : ℂ) := by
  have e := Real.exp_add (-t) t
  rw [neg_add_cancel,Real.exp_zero] at e
  refine Complex.ext ?_ ?_ <;> simp only [cross,pow_two,Complex.mul_re,Complex.mul_im,
    Complex.add_re,Complex.add_im,Complex.conj_re,Complex.conj_im,Complex.ofReal_re,
    Complex.ofReal_im]
  · ring
  · linear_combination 2*q.re*q.im*e

lemma loop_mono {q : ℂ} (h : q ≠ 0) :
    StrictAnti fun t : ℝ => (Real.exp (-t)*q.re)^2-(Real.exp t*q.im)^2-(q.re^2-q.im^2) := by
  intro t u l
  have a : Real.exp (-u) < Real.exp (-t) := Real.exp_lt_exp.mpr (by linarith)
  have b : Real.exp t < Real.exp u := Real.exp_lt_exp.mpr l
  have a' := pow_lt_pow_left₀ a (Real.exp_pos _).le two_ne_zero
  have b' := pow_lt_pow_left₀ b (Real.exp_pos _).le two_ne_zero
  simp only [mul_pow]
  by_cases r : q.re = 0
  · have i : q.im ≠ 0 := fun i => h (Complex.ext r i)
    have := mul_lt_mul_of_pos_right b' (sq_pos_of_ne_zero i)
    simp only [r]; linarith
  · have := mul_lt_mul_of_pos_right a' (sq_pos_of_ne_zero r)
    have := mul_le_mul_of_nonneg_right b'.le (sq_nonneg q.im)
    linarith

lemma loop_eq (c : ℂ) (t : ℝ) (p : ℂ) :
    c*(run .returning t p)^2 = c/conj (cross t (invert p))^2 := by
  simp only [run]
  rw [invert,inv_pow,div_eq_mul_inv]

end Phase

/-- The critical points of Fig. 11.11 other than the center and the focus, divided into
sectors: a sink and a source into parabolic ones, a saddle point into four hyperbolic
ones, and a dipole into two elliptic ones. -/
theorem figure_11_12 : Sectored sink 0 4 (fun _ => .radial) ∧
    Sectored source 0 4 (fun _ => .radial) ∧ Sectored saddle 0 4 (fun _ => .crossing) ∧
    Sectored dipole 0 2 (fun _ => .returning) := by
  have pos := Real.pi_pos
  have turn (t : ℝ) (c p : ℂ) : c*run .radial t p = (Real.exp (-t) : ℝ)*(c*p) := by
    simp only [run]; ring
  refine ⟨sectored continuous_neg (fun z h => neg_ne_zero.mpr h) (fun i => i*(π/2))
      (by push_cast; ring) fun i _ => ⟨by push_cast; linarith,by push_cast; linarith,?_⟩,
    sectored continuous_id (fun z h => h) (fun i => i*(π/2))
      (by push_cast; ring) fun i _ => ⟨by push_cast; linarith,by push_cast; linarith,?_⟩,
    sectored Complex.continuous_conj.neg (fun z h => by simpa [saddle] using h)
      (fun i => i*(π/2)) (by push_cast; ring)
      fun i hi => ⟨by push_cast; linarith,by push_cast; linarith,?_⟩,
    sectored (by unfold dipole; fun_prop) (fun z h => by simp [dipole,h])
      (fun i => π/2+i*π) (by push_cast; ring)
      fun i hi => ⟨by push_cast; linarith,by push_cast; linarith,?_⟩⟩
  · obtain ⟨e,he,a,b⟩ := quarter (i*(π/2))
    rw [show ((i+1 : ℕ) : ℝ)*(π/2) = i*(π/2)+π/2 by push_cast; ring]
    refine ⟨e,by rw [he,corner_zero,mul_zero],a,b,.inl fun p _ => along_flow fun t => ?_⟩
    simp only [he,drift,turn]
    exact ((((hasDerivAt_neg' t).exp).ofReal_comp.mul_const _).congr_deriv (by simp [sink]))
  · obtain ⟨e,he,a,b⟩ := quarter (i*(π/2))
    rw [show ((i+1 : ℕ) : ℝ)*(π/2) = i*(π/2)+π/2 by push_cast; ring]
    refine ⟨e,by rw [he,corner_zero,mul_zero],a,b,.inr fun p _ => along_flow fun t => ?_⟩
    simp only [he,drift,turn,neg_neg]
    exact ((Real.hasDerivAt_exp t).ofReal_comp.mul_const _).congr_deriv rfl
  · obtain ⟨e,he,a,b⟩ := quarter (i*(π/2))
    rw [show ((i+1 : ℕ) : ℝ)*(π/2) = i*(π/2)+π/2 by push_cast; ring]
    have even (k : conj (Complex.exp ((i*(π/2) : ℝ)*Complex.I)) =
        Complex.exp ((i*(π/2) : ℝ)*Complex.I)) :
        SectorDrawing .crossing saddle (fun z => z) (i*(π/2)) (i*(π/2)+π/2) := by
      refine ⟨e,by rw [he,corner_zero,mul_zero],a,b,.inl fun p _ => along_flow fun t => ?_⟩
      simp only [he,drift,run]
      refine ((cross_deriv t p.val).const_mul _).congr_deriv ?_
      unfold saddle; rw [map_mul,k]; ring
    have odd (k : conj (Complex.exp ((i*(π/2) : ℝ)*Complex.I)) =
        -Complex.exp ((i*(π/2) : ℝ)*Complex.I)) :
        SectorDrawing .crossing saddle (fun z => z) (i*(π/2)) (i*(π/2)+π/2) := by
      refine ⟨e,by rw [he,corner_zero,mul_zero],a,b,.inr fun p _ => along_flow fun t => ?_⟩
      simp only [he,drift,run]
      have d := (cross_deriv (-t) p.val).scomp t (hasDerivAt_neg' t)
      refine (d.const_mul _).congr_deriv ?_
      unfold saddle; rw [map_mul,k]; simp
    have value (k : ℕ) : Complex.exp ((k*(π/2) : ℝ)*Complex.I) = Complex.I^k := by
      conv_rhs => rw [← Complex.exp_pi_div_two_mul_I,← Complex.exp_nat_mul]
      push_cast; ring_nf
    interval_cases i
    · exact even (by rw [value]; simp)
    · exact odd (by rw [value]; simp)
    · exact even (by rw [value]; simp)
    · exact odd (by rw [value]; simp [pow_succ])
  · obtain ⟨e,he,a,b⟩ := half (π/2+i*π)
    rw [show π/2+((i+1 : ℕ) : ℝ)*π = π/2+i*π+π by push_cast; ring]
    have n {p : Quadrant} (hp : p ≠ Phase.corner) : invert p.val ≠ 0 :=
      invert_ne fun q => hp ((corner_iff p).mpr q)
    have cσ (q : ℂ) : Continuous fun t : ℝ =>
        (Real.exp (-t)*q.re)^2-(Real.exp t*q.im)^2-(q.re^2-q.im^2) := by fun_prop
    have ne {q : ℂ} (h : q ≠ 0) (t : ℝ) : conj (cross t q)^2 ≠ 0 :=
      pow_ne_zero _ ((map_ne_zero _).mpr (cross_ne h))
    interval_cases i
    · have c : Complex.exp ((π/2+(0:ℕ)*π : ℝ)*Complex.I) = Complex.I := by
        simpa using Complex.exp_pi_div_two_mul_I
      refine ⟨e,by rw [he,corner_zero]; simp,a,b,.inl fun p hp => ?_⟩
      refine along_dipole (c := Complex.I) (w := conj (invert p.val)^2) (μ := -1) (by simp)
        (loop_mono (n hp)).neg (cσ _).neg (fun t => ?_) fun t => ?_
      · have := ne (n hp) t
        rw [loop_time] at this
        simpa using this
      · simp only [he,drift,c,loop_eq]
        rw [loop_time]; simp
    · have c : Complex.exp ((π/2+(1:ℕ)*π : ℝ)*Complex.I) = -Complex.I := by
        push_cast
        rw [one_mul,add_mul,Complex.exp_add,Complex.exp_pi_mul_I,
          Complex.exp_pi_div_two_mul_I]; ring
      refine ⟨e,by rw [he,corner_zero]; simp,a,b,.inr fun p hp => ?_⟩
      refine along_dipole (c := -Complex.I) (w := conj (invert p.val)^2) (μ := 1) (by simp)
        (fun t u l => loop_mono (n hp) (neg_lt_neg l)) ((cσ _).comp continuous_neg)
        (fun t => ?_) fun t => ?_
      · have := ne (n hp) (-t)
        rw [loop_time] at this
        simpa using this
      · simp only [he,drift,c,loop_eq]
        rw [loop_time]; simp
abbrev CriticalPointSectors := figure_11_12

end
end Kinsey.TopologyOfSurfaces.Chapter11
