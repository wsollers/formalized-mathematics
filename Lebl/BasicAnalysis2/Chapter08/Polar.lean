import Lebl.BasicAnalysis2.Chapter08.Charts
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle

noncomputable section
namespace Lebl.BasicAnalysis2.Chapter08
open Real Function Set Filter Metric
open scoped Topology Matrix ContDiff

def polar (z : E 2) := plane (z 0*cos (z 1)) (z 0*sin (z 1))
def spiral (z : E 2) := plane (exp (z 0)*cos (z 1)) (exp (z 0)*sin (z 1))
def sector := {z : E 2 | 0 < z 0 ∧ z 1 ∈ Ico 0 (2*π)}

theorem polarLength (z : E 2) : ‖polar z‖ = |z 0| := by
  have e : ‖polar z‖^2 = (z 0)^2 := by
    rw [normSquarePlane]; simp only [polar,plane]
    simp [plane,mul_pow,← mul_add,cos_sq_add_sin_sq]
  rw [← sqrt_sq (norm_nonneg (polar z)),e,sqrt_sq_eq_abs]

theorem polarRepresentation (w : E 2) (hw : w ≠ 0) : ∃ z ∈ sector, polar z = w := by
  let a : ℂ := ⟨w 0,w 1⟩
  have ha : a ≠ 0 := by
    intro h; apply hw; ext i; fin_cases i
    · exact congrArg Complex.re h
    · exact congrArg Complex.im h
  let θ := toIcoMod two_pi_pos 0 a.arg
  have e : (θ : Angle) = a.arg := Angle.coe_toIcoMod _ _
  have ec : cos θ = cos a.arg := by simpa using congrArg Angle.cos e
  have es : sin θ = sin a.arg := by simpa using congrArg Angle.sin e
  refine ⟨plane ‖a‖ θ,⟨norm_pos_iff.mpr ha,toIcoMod_mem_Ico' _ _⟩,?_⟩
  ext i; fin_cases i
  · change ‖a‖*cos θ = a.re; rw [ec,Complex.norm_mul_cos_arg]
  · change ‖a‖*sin θ = a.im; rw [es,Complex.norm_mul_sin_arg]

theorem exercise_8_5_3_a : range spiral = {0}ᶜ := by
  ext w
  constructor
  · rintro ⟨z,rfl⟩
    have k := polarLength (plane (exp (z 0)) (z 1))
    change ‖spiral z‖ = |exp (z 0)| at k
    exact norm_ne_zero_iff.mp (k.symm ▸ abs_ne_zero.mpr (exp_pos _).ne')
  intro h
  obtain ⟨z,hz,rfl⟩ := polarRepresentation w h
  exact ⟨plane (log (z 0)) (z 1),by simp [spiral,polar,plane,exp_log hz.1]⟩
abbrev SpiralCover := exercise_8_5_3_a -- 58:19-25 Logarithmic radius and a choice of argument cover the punctured plane.

theorem exercise_8_5_3_b (z : E 2) :
    DifferentiableAt ℝ spiral z ∧ (fderiv ℝ spiral z).IsInvertible := by
  let a := exp (z 0)
  let A : Mat 2 2 := !![a*cos (z 1),-a*sin (z 1);a*sin (z 1),a*cos (z 1)]
  have d : HasFDerivAt spiral (op A) z := by
    have x : HasFDerivAt (fun u : E 2 => u 0) (coord 0) z := (coord 0).hasFDerivAt
    have y : HasFDerivAt (fun u : E 2 => u 1) (coord 1) z := (coord 1).hasFDerivAt
    apply vectorDerivative.mpr
    intro i; fin_cases i
    · convert! x.exp.mul y.cos using 1
      ext v; simp [A,a,coord,p025_l44,Fin.sum_univ_two,Matrix.vecHead,Matrix.vecTail]; ring
    · convert! x.exp.mul y.sin using 1
      ext v; simp [A,a,coord,p025_l44,Fin.sum_univ_two,Matrix.vecHead,Matrix.vecTail]; ring
  refine ⟨d.differentiableAt,?_⟩
  rw [d.fderiv]
  apply opRegular
  have e : A.det = a^2 := by
    simp [A,Matrix.det_fin_two]
    linear_combination a^2 * cos_sq_add_sin_sq (z 1)
  rw [e]
  exact pow_ne_zero 2 (exp_pos _).ne'
abbrev SpiralRegular := exercise_8_5_3_b -- 58:26-26 The determinant is the exponential radius squared, hence positive.

private theorem infiniteFiber {F : E 2 → E 2} (z : E 2)
    (h : ∀ k : ℕ, F (plane (z 0) (z 1+k*(2*π))) = F z) :
    Set.Infinite {x | F x = F z} := by
  let g (k : ℕ) := plane (z 0) (z 1+k*(2*π))
  have e : Injective g := by
    intro i j he
    have k : z 1+i*(2*π) = z 1+j*(2*π) := congrArg (fun w : E 2 => w 1) he
    exact_mod_cast mul_right_cancel₀ two_pi_pos.ne' (add_left_cancel k)
  exact (Set.infinite_range_of_injective e).mono (by rintro _ ⟨k,rfl⟩; exact h k)

theorem exercise_8_5_3_c {w : E 2} (hw : w ≠ 0) : Set.Infinite {z | spiral z = w} := by
  obtain ⟨z,rfl⟩ := (show w ∈ range spiral by rw [exercise_8_5_3_a]; exact hw)
  apply infiniteFiber z
  intro k; simp [spiral,plane,cos_add_nat_mul_two_pi,sin_add_nat_mul_two_pi]
abbrev SpiralMultiplicity := @exercise_8_5_3_c -- 58:27-34 Distinct full turns give infinitely many preimages of each nonzero point.

theorem exercise_8_5_8_a (k : ℕ) : ContDiff ℝ k polar := by
  rw [contDiff_piLp]
  intro i; fin_cases i <;> simp [polar,plane] <;> fun_prop
abbrev PolarRegularity := exercise_8_5_8_a -- 59:3-5 The signed-radius map is smooth even where its differential degenerates.

def polarMatrix (z : E 2) : Mat 2 2 := !![cos (z 1),-z 0*sin (z 1);sin (z 1),z 0*cos (z 1)]
theorem polarDerivative (z : E 2) : HasFDerivAt polar (op (polarMatrix z)) z := by
  have x : HasFDerivAt (fun u : E 2 => u 0) (coord 0) z := (coord 0).hasFDerivAt
  have y : HasFDerivAt (fun u : E 2 => u 1) (coord 1) z := (coord 1).hasFDerivAt
  apply vectorDerivative.mpr
  intro i; fin_cases i
  · convert! x.mul y.cos using 1
    ext v; simp [polarMatrix,coord,p025_l44,Fin.sum_univ_two,Matrix.vecHead,Matrix.vecTail]; ring
  · convert! x.mul y.sin using 1
    ext v; simp [polarMatrix,coord,p025_l44,Fin.sum_univ_two,Matrix.vecHead,Matrix.vecTail]; ring
theorem exercise_8_5_8_b (θ : ℝ) : HasFDerivAt polar (op !![cos θ,0;sin θ,0]) (plane 0 θ) := by
  simpa [polarMatrix,plane] using polarDerivative (plane 0 θ)
abbrev CollapsedAngularColumn := exercise_8_5_8_b -- 59:6-6 The angular column vanishes on the zero-radius line.

theorem polarRegular {z : E 2} (hz : z 0 ≠ 0) : (op (polarMatrix z)).IsInvertible := by
  apply opRegular
  have e : (polarMatrix z).det = z 0 := by
    simp [polarMatrix,Matrix.det_fin_two]
    linear_combination z 0 * cos_sq_add_sin_sq (z 1)
  exact e.symm ▸ hz

theorem exercise_8_5_8_c {z : E 2} (hz : z 0 ≠ 0) :
    (fderiv ℝ polar z).IsInvertible ∧
    ∃ e : OpenPartialHomeomorph (E 2) (E 2), (e : E 2 → E 2) = polar ∧ z ∈ e.source := by
  refine ⟨by rw [(polarDerivative z).fderiv]; exact polarRegular hz,?_⟩
  obtain ⟨A,ha⟩ := polarRegular hz
  have d : HasFDerivAt polar A.toContinuousLinearMap z := ha.symm ▸ polarDerivative z
  have c : ContDiffAt ℝ 1 polar z := (exercise_8_5_8_a 1).contDiffAt
  exact ⟨c.toOpenPartialHomeomorph polar d one_ne_zero,rfl,c.mem_toOpenPartialHomeomorph_source d one_ne_zero⟩
abbrev PolarLocalInverse := @exercise_8_5_8_c -- 59:7-7 The determinant is the signed radius; its nonvanishing gives a local inverse.

theorem exercise_8_5_8_d : Surjective polar ∧ ∀ w, Set.Infinite {z | polar z = w} := by
  have s : Surjective polar := by
    intro w
    by_cases h : w = 0
    · exact ⟨0,by ext i; fin_cases i <;> simp [polar,plane,h]⟩
    obtain ⟨z,_,e⟩ := polarRepresentation w h
    exact ⟨z,e⟩
  refine ⟨s,fun w => ?_⟩
  obtain ⟨z,rfl⟩ := s w
  apply infiniteFiber z
  intro k; simp [polar,plane,cos_add_nat_mul_two_pi,sin_add_nat_mul_two_pi]
abbrev AllPolarFibers := exercise_8_5_8_d -- 59:8-8 Include the origin as well as all nonzero fibers.

theorem exercise_8_5_8_e : ¬ IsOpenMap polar ∧ ∀ V : Set (E 2), IsOpen V →
    V ⊆ {z | 0 < z 0} → IsOpen (polar '' V) := by
  constructor
  · intro o
    let S := {z : E 2 | 0 < cos (z 1)}
    have os : IsOpen S := isOpen_lt continuous_const (by fun_prop)
    have e : (0:E 2) ∈ polar '' S := ⟨0,by simp [S],by ext i; fin_cases i <;> simp [polar,plane]⟩
    have c : Continuous (fun t : ℝ => plane 0 t) := continuousPlane continuous_const continuous_id
    have z : plane 0 0 = 0 := by ext i; fin_cases i <;> simp [plane]
    have h := (c.tendsto 0).eventually ((o _ os).mem_nhds (z.symm ▸ e))
    obtain ⟨t,ht,x,hx,eq⟩ := ((eventually_mem_set.mpr self_mem_nhdsWithin).and (h.filter_mono (nhdsWithin_le_nhds (s := {(0:ℝ)}ᶜ)))).exists
    have a : x 0*cos (x 1) = 0 := congrArg (fun u : E 2 => u 0) eq
    have b : x 0*sin (x 1) = t := congrArg (fun u : E 2 => u 1) eq
    rw [(mul_eq_zero.mp a).resolve_right (ne_of_gt hx),zero_mul] at b
    exact ht b.symm
  intro V ov sub
  refine corollary_8_5_2 ov (exercise_8_5_8_a 1).contDiffOn (fun z hz => ?_) ov Subset.rfl
  obtain ⟨A,h⟩ := polarRegular (ne_of_gt (sub hz))
  exact ⟨A,by rw [h]; exact polarDerivative z⟩
abbrev PolarOpenAwayFromAxis := exercise_8_5_8_e -- 59:9-11 A small angular strip misses the punctured vertical axis but contains zero in its image; positive radii give open images.

theorem sameAngle {z w : E 2} (hz : 0 < z 0) (hw : 0 < w 0) (h : polar z = polar w) :
    z 0 = w 0 ∧ (z 1 : Angle) = w 1 := by
  have a := congrArg norm h
  rw [polarLength,polarLength,abs_of_pos hz,abs_of_pos hw] at a
  have x : z 0*cos (z 1) = w 0*cos (w 1) := congrArg (fun u : E 2 => u 0) h
  have y : z 0*sin (z 1) = w 0*sin (w 1) := congrArg (fun u : E 2 => u 1) h
  rw [← a] at x y
  exact ⟨a,Angle.cos_sin_inj (mul_left_cancel₀ hz.ne' x) (mul_left_cancel₀ hz.ne' y)⟩
theorem exercise_8_5_8_f : BijOn polar sector {0}ᶜ := by
  refine ⟨fun z hz => norm_ne_zero_iff.mp (by rw [polarLength]; exact abs_ne_zero.mpr hz.1.ne'),
    ?_,fun w hw => polarRepresentation w hw⟩
  intro z hz w hw e
  obtain ⟨a,b⟩ := sameAngle hz.1 hw.1 e
  obtain ⟨k,ek⟩ := Angle.angle_eq_iff_two_pi_dvd_sub.mp b
  have k0 : k = 0 := by
    rcases lt_trichotomy k 0 with h|h|h
    · have d : (k:ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
      nlinarith [two_pi_pos,hz.2.1,hw.2.2]
    · exact h
    · have d : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
      nlinarith [two_pi_pos,hw.2.1,hz.2.2]
  simp [k0] at ek
  ext i; fin_cases i; exact a; exact sub_eq_zero.mp ek
abbrev UniquePrincipalPolar := exercise_8_5_8_f -- 59:12-17 The half-open angular convention selects exactly one positive-radius representative.

private theorem positiveRepresentative (φ : E 2 → ℝ)
    (flip : ∀ r θ, φ (plane r θ) = φ (plane (-r) (θ+π))) (z : E 2) (hz : polar z ≠ 0) :
    ∃ w : E 2, 0 < w 0 ∧ polar w = polar z ∧ φ w = φ z := by
  have nz : z 0 ≠ 0 := abs_ne_zero.mp (by rw [← polarLength]; exact norm_ne_zero_iff.mpr hz)
  rcases lt_or_gt_of_ne nz with h|h
  · refine ⟨plane (-z 0) (z 1+π),neg_pos.mpr h,?_,(flip _ _).symm.trans (congrArg φ (planeEta _))⟩
    simp [polar,plane,cos_add_pi,sin_add_pi]
  exact ⟨z,h,rfl,rfl⟩

theorem exercise_8_6_4 (k : ℕ) (φ : E 2 → ℝ) (c : ContDiff ℝ k φ)
    (zero : ∀ θ ψ, φ (plane 0 θ) = φ (plane 0 ψ))
    (turn : ∀ r θ, φ (plane r θ) = φ (plane r (θ+2*π)))
    (flip : ∀ r θ, φ (plane r θ) = φ (plane (-r) (θ+π))) :
    ∃! g : E 2 → ℝ, g ∘ polar = φ ∧ ContDiffOn ℝ k g {0}ᶜ := by
  have fiber (z w : E 2) (e : polar z = polar w) : φ z = φ w := by
    by_cases h : polar z = 0
    · have h₀ (p : E 2) (hp : polar p = 0) : p = plane 0 (p 1) := by
        have q : p 0 = 0 := abs_eq_zero.mp (by rw [← polarLength,hp,norm_zero])
        exact (planeEta p).symm.trans (by rw [q])
      exact (congrArg φ (h₀ z h)).trans ((zero _ _).trans (congrArg φ (h₀ w (e.symm.trans h))).symm)
    obtain ⟨a,ha,ea,pa⟩ := positiveRepresentative φ flip z h
    obtain ⟨b,hb,eb,pb⟩ := positiveRepresentative φ flip w (e ▸ h)
    obtain ⟨r,q⟩ := sameAngle ha hb (ea.trans (e.trans eb.symm))
    obtain ⟨j,hj⟩ := Angle.angle_eq_iff_two_pi_dvd_sub.mp q
    have angle : a 1 = b 1+j • (2*π) := by rw [zsmul_eq_mul]; linarith
    have πp : Periodic (fun t => φ (plane (b 0) t)) (2*π) := fun t => (turn _ t).symm
    rw [← pa,← pb]
    calc
      φ a = φ (plane (a 0) (a 1)) := congrArg φ (planeEta a).symm
      _ = φ (plane (b 0) (b 1)) := by rw [r,angle]; exact πp.zsmul j (b 1)
      _ = φ b := congrArg φ (planeEta b)
  choose v hv using exercise_8_5_8_d.1
  let g := φ ∘ v
  have fact (z : E 2) : g (polar z) = φ z := fiber _ _ (hv _)
  refine ⟨g,⟨funext fact,?_⟩,?_⟩
  · intro y hy
    obtain ⟨z,hz,rfl⟩ := polarRepresentation y hy
    obtain ⟨A,hA⟩ := polarRegular hz.1.ne'
    have d : HasFDerivAt polar A.toContinuousLinearMap z := by rw [hA]; exact polarDerivative z
    have cp : ContDiffAt ℝ (↑(k+1:ℕ)) polar z := (exercise_8_5_8_a _).contDiffAt
    have ne : (↑(k+1:ℕ) : ℕ∞ω) ≠ 0 := by simp
    let e := cp.toOpenPartialHomeomorph polar d ne
    have ci : ContDiffAt ℝ k e.symm (polar z) :=
      (cp.to_localInverse d ne).of_le (by exact_mod_cast Nat.le_succ k)
    refine ((c.contDiffAt.comp (polar z) ci).congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [e.open_target.mem_nhds (cp.image_mem_toOpenPartialHomeomorph_target d ne)] with w hw
    exact (congrArg g (e.right_inv hw)).symm.trans (fact (e.symm w))
  · rintro g' ⟨h,_⟩; ext y
    exact (congrArg g' (hv y)).symm.trans (congrFun h (v y))
abbrev SmoothPolarDescent := exercise_8_6_4 -- 62:56-61 Normalize signed radii and compare angles modulo a turn; local inverses provide smoothness off the collapsed fiber.

def complexSquare (z : E 2) := plane (z 0^2-z 1^2) (2*z 0*z 1)
private def asNumber (z : E 2) : ℂ := ⟨z 0,z 1⟩
private theorem asNumber_injective : Injective asNumber := by
  intro z w h; ext i; fin_cases i
  · exact congrArg Complex.re h
  · exact congrArg Complex.im h
private theorem asNumber_square (z : E 2) : asNumber (complexSquare z) = asNumber z ^ 2 := by
  apply Complex.ext <;> simp [complexSquare,asNumber,plane,pow_two] <;> ring
theorem example_8_5_4 :
    (∀ z ≠ 0, complexSquare z ≠ 0 ∧
      HasFDerivAt complexSquare (op !![2*z 0,-2*z 1;2*z 1,2*z 0]) z ∧
      (fderiv ℝ complexSquare z).IsInvertible) ∧
    ∀ w ≠ 0, ∃ a : E 2, a ≠ -a ∧ ∀ z, complexSquare z = w ↔ z = a ∨ z = -a := by
  have o : asNumber 0 = 0 := rfl
  constructor
  · intro z hz
    have d : HasFDerivAt complexSquare (op !![2*z 0,-2*z 1;2*z 1,2*z 0]) z := by
      have x := (coord (0:Fin 2)).hasFDerivAt (x := z)
      have y := (coord (1:Fin 2)).hasFDerivAt (x := z)
      rw [vectorDerivative]; intro i; fin_cases i
      · convert! (x.pow 2).sub (y.pow 2) using 1
        ext v; simp [coord,p025_l44,Fin.sum_univ_two,Matrix.vecHead,Matrix.vecTail]; ring
      · convert! (x.const_mul 2).mul y using 1
        ext v; simp [coord,p025_l44,Fin.sum_univ_two,Matrix.vecHead,Matrix.vecTail]; ring
    refine ⟨fun h => hz (asNumber_injective ?_),d,?_⟩
    · have e := congrArg asNumber h
      rw [asNumber_square,o] at e
      rw [o]; exact sq_eq_zero_iff.mp e
    rw [d.fderiv]; apply opRegular
    have h := sq_pos_of_pos (norm_pos_iff.mpr hz)
    rw [normSquarePlane] at h
    simp [Matrix.det_fin_two]; nlinarith
  intro w hw
  obtain ⟨z,hz,rfl⟩ := polarRepresentation w hw
  let a := polar (plane (√(z 0)) (z 1/2))
  have e : complexSquare a = polar z := by
    have t : z 1 = 2*(z 1/2) := by ring
    ext i; fin_cases i
    · change (√(z 0)*cos (z 1/2))^2-(√(z 0)*sin (z 1/2))^2 = z 0*cos (z 1)
      rw [mul_pow,mul_pow,sq_sqrt hz.1.le,congrArg cos t,cos_two_mul]
      linear_combination -z 0 * sin_sq_add_cos_sq (z 1/2)
    · change 2*(√(z 0)*cos (z 1/2))*(√(z 0)*sin (z 1/2)) = z 0*sin (z 1)
      rw [congrArg sin t,sin_two_mul]
      linear_combination 2*cos (z 1/2)*sin (z 1/2) * sq_sqrt hz.1.le
  refine ⟨a,?_,fun u => ?_⟩
  · intro h
    have h0 : a = 0 := by
      ext i
      have b : a i = -a i := congrArg (fun z : E 2 => z i) h
      change a i = 0; linarith
    exact hw (by rw [← e,h0]; ext i; fin_cases i <;> simp [complexSquare,plane])
  rw [← e,← asNumber_injective.eq_iff,asNumber_square,asNumber_square,
    sq_eq_sq_iff_eq_or_eq_neg,← show asNumber (-a) = -asNumber a from rfl,
    asNumber_injective.eq_iff,asNumber_injective.eq_iff]
abbrev SquareDoubleCover := example_8_5_4 -- 54:26-40 Polar half-angles give a root; factoring the difference of complex squares rules out any others.

end Lebl.BasicAnalysis2.Chapter08
