import Zorich.MathematicalAnalysis1.Chapter08.Fields
import Zorich.MathematicalAnalysis1.Chapter05.Kinematics

namespace Zorich.MathematicalAnalysis1.Chapter08
noncomputable section
open Set Filter Topology

namespace RotatingGlass

-- PDF 470:27–30. Measure the paraboloid from its height L at
-- the wall. Zero on the dry disk records absence of liquid.
def height (q R L r : ℝ) := max 0 (L - q * (R^2 - r^2))

-- All volumes below are divided by π.
def volume (q R L : ℝ) := ∫ r in (0 : ℝ)..R, 2*r * height q R L r

-- Wall height required to retain all the original liquid.
def fullLevel (q R h : ℝ) :=
  if q * R^2 ≤ 2*h then h + q * R^2 / 2 else q * √(2 * R^2 * h / q)

variable {q R h L M : ℝ}

lemma fullLevel_nonneg (speed : 0 ≤ q) (depth : 0 ≤ h) :
    0 ≤ fullLevel q R h := by
  unfold fullLevel
  split <;> positivity

lemma height_wall (q R : ℝ) (level : 0 ≤ L) : height q R L R = L := by
  simp [height,max_eq_right level]

-- Only the wall need be tested for overflow. The pressure
-- calculation of part (f) determines the entire wet annulus.
lemma profile {U : ℝ → ℝ} {A ρ g ω : ℝ} (density : 0 < ρ) (gravity : 0 < g)
    (inner : A ∈ Icc 0 R) (bottom : 0 ≤ U A) (edge : A = 0 ∨ U A = 0)
    (dry : ∀ r ∈ Ico 0 A, U r = 0) (continuous : ContinuousOn U (Icc A R))
    (balance : ∀ r ∈ Ioo A R, ∃ v, HasDerivAt U v r ∧ ρ*ω^2*r - ρ*g*v = 0) :
    EqOn U (height (ω^2 / (2*g)) R (U R)) (Icc 0 R) := by
  have shape := exercise_8_3_4_f_profile U A R ρ g ω density gravity continuous balance
  have wall := shape R (right_mem_Icc.mpr inner.2)
  intro r radial
  unfold height
  rw [wall,show U A + ω^2*(R^2-A^2)/(2*g) - ω^2/(2*g)*(R^2-r^2) =
    U A + ω^2*(r^2-A^2)/(2*g) by ring]
  rcases lt_or_ge r A with outside | inside
  · have contact := edge.resolve_left (fun eq => (not_lt_of_ge radial.1) (outside.trans_eq eq))
    rw [dry r ⟨radial.1,outside⟩,contact,zero_add]
    exact (max_eq_left (div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _)
        (sub_nonpos.mpr (pow_le_pow_left₀ radial.1 outside.le 2))) (by positivity))).symm
  rw [shape r ⟨inside,radial.2⟩]
  have rise := sub_nonneg.mpr (pow_le_pow_left₀ inner.1 inside 2)
  exact (max_eq_right (add_nonneg bottom (by positivity))).symm

-- At every positive depth the truncation is locally inactive.
lemma slope {g ω r : ℝ} (gravity : 0 < g) (wet : 0 < height (ω^2/(2*g)) R L r) :
    HasDerivAt (height (ω^2/(2*g)) R L) (ω^2/g*r) r := by
  let q := ω^2/(2*g)
  have positive : 0 < L - q*(R^2-r^2) := (lt_max_iff.mp wet).resolve_left (lt_irrefl _)
  have nearby : ∀ᶠ t in 𝓝 r, 0 < L - q*(R^2-t^2) :=
    (show Continuous (fun t : ℝ => L - q*(R^2-t^2)) by fun_prop).continuousAt.eventually
      (lt_mem_nhds positive)
  apply (Chapter05.exercise_5_1_3_b ω g (L - q*R^2) r gravity).congr_of_eventuallyEq
  filter_upwards [nearby] with t ht
  change max 0 (L - q*(R^2-t^2)) = L - q*R^2 + q*t^2
  rw [max_eq_right ht.le]
  ring

lemma volume_strict (q : ℝ) (radius : 0 < R) (level : 0 ≤ L) (higher : L < M) :
    volume q R L < volume q R M := by
  apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt radius
  · unfold height
    fun_prop
  · unfold height
    fun_prop
  · intro r member
    exact mul_le_mul_of_nonneg_left (max_le_max le_rfl (sub_le_sub higher.le le_rfl))
      (mul_nonneg (by norm_num) member.1.le)
  refine ⟨R,right_mem_Icc.mpr radius.le,?_⟩
  rw [height_wall q R level,height_wall q R (level.trans higher.le)]
  exact mul_lt_mul_of_pos_left higher (by positivity)

-- For a submerged center, use the full-bottom integral from part (f).
lemma volume_wet {g ω : ℝ} (gravity : 0 < g) (radius : 0 < R)
    (wet : ω^2/(2*g)*R^2 ≤ 2*h) :
    volume (ω^2/(2*g)) R (fullLevel (ω^2/(2*g)) R h) = R^2*h := by
  let H := h - ω^2*R^2/(4*g)
  have bottom : 0 ≤ H := by
    unfold H
    rw [show ω^2*R^2/(4*g) = ω^2/(2*g)*R^2/2 by ring]
    linarith
  have total := (exercise_8_3_4_f_wet H h g ω R gravity radius bottom).2.mpr rfl
  unfold volume fullLevel
  rw [if_pos wet,← total]
  apply intervalIntegral.integral_congr
  intro r _
  have positive := (exercise_8_3_4_f_wet H h g ω R gravity radius bottom).1 r
  unfold height
  dsimp only at positive ⊢
  rw [show h + ω^2/(2*g)*R^2/2 - ω^2/(2*g)*(R^2-r^2) =
    H + ω^2*r^2/(2*g) by unfold H; ring, max_eq_right positive.1]

-- With a dry core, its radius is the nonnegative square root
-- of the value forced by the annular volume equation.
lemma volume_dry (speed : 0 ≤ q) (radius : 0 < R) (depth : 0 ≤ h)
    (dry : 2*h < q * R^2) :
    volume q R (fullLevel q R h) = R^2*h := by
  have positive : 0 < q := lt_of_le_of_ne speed (by
    intro zero
    rw [← zero,zero_mul] at dry
    linarith)
  have bound : √(2*R^2*h/q) ≤ R^2 := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨sq_nonneg _,(div_le_iff₀ positive).mpr ?_⟩
    nlinarith [mul_le_mul_of_nonneg_left dry.le (sq_nonneg R)]
  let A := √(R^2 - √(2*R^2*h/q))
  have inner : 0 ≤ A := Real.sqrt_nonneg _
  have square : A^2 = R^2 - √(2*R^2*h/q) := Real.sq_sqrt (sub_nonneg.mpr bound)
  have outer : A ≤ R := by nlinarith [Real.sqrt_nonneg (2*R^2*h/q)]
  obtain ⟨disk,annular⟩ := exercise_8_3_4_f_dry R A q h positive inner outer depth
  have shape (r) : height q R (fullLevel q R h) r = max 0 (q*(r^2-A^2)) := by
    rw [height,fullLevel,if_neg (not_le.mpr dry),square]
    congr 1
    ring
  let f := fun r => 2*r * height q R (fullLevel q R h) r
  have continuous : Continuous f := by unfold f height; fun_prop
  change (∫ r in (0 : ℝ)..R, f r) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals (continuous.intervalIntegrable 0 A)
    (continuous.intervalIntegrable A R)]
  have empty : (∫ r in (0 : ℝ)..A, f r) = 0 := by
    have vanish : EqOn f (fun _ => 0) (uIcc 0 A) := by
      rw [uIcc_of_le inner]
      intro r hr
      unfold f
      rw [shape,(disk r ⟨hr.1,hr.2.trans outer⟩).mpr hr.2,mul_zero]
    rw [intervalIntegral.integral_congr vanish]
    simp
  rw [empty,zero_add,← annular.mpr square]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le outer]
  intro r hr
  have rise := sub_nonneg.mpr (pow_le_pow_left₀ inner hr.1 2)
  unfold f
  rw [shape,max_eq_right (mul_nonneg speed rise)]

lemma full_volume {g ω : ℝ} (gravity : 0 < g) (radius : 0 < R) (depth : 0 ≤ h) :
    volume (ω^2/(2*g)) R (fullLevel (ω^2/(2*g)) R h) = R^2*h := by
  rcases le_or_gt (ω^2/(2*g)*R^2) (2*h) with wet | dry
  · exact volume_wet gravity radius wet
  exact volume_dry (by positivity) radius depth dry

-- For gradual spin-up without splashing, lost volume requires
-- the stationary free surface to reach the rim.
def Steady (q R h rim L : ℝ) :=
  0 ≤ L ∧ L ≤ rim ∧ volume q R L ≤ R^2*h ∧ (volume q R L = R^2*h ∨ L = rim)

lemma steady_iff {g ω rim : ℝ} (gravity : 0 < g) (radius : 0 < R) (depth : 0 ≤ h)
    (initial : h ≤ rim) :
    Steady (ω^2/(2*g)) R h rim L ↔ L = min rim (fullLevel (ω^2/(2*g)) R h) := by
  let q := ω^2/(2*g)
  have positive : 0 ≤ fullLevel q R h := fullLevel_nonneg (by unfold q; positivity) depth
  have total : volume q R (fullLevel q R h) = R^2*h :=
    full_volume (ω := ω) gravity radius depth
  constructor
  · rintro ⟨level,below,remaining,loss⟩
    have bound : L ≤ fullLevel q R h := by
      by_contra! high
      exact (not_lt_of_ge remaining) (total.symm.trans_lt (volume_strict q radius positive high))
    apply le_antisymm (le_min below bound)
    rcases loss with all | atRim
    · have equal : L = fullLevel q R h := by
        refine bound.eq_or_lt.resolve_right fun lower => ?_
        exact (volume_strict q radius level lower).ne (all.trans total.symm)
      exact (min_le_right _ _).trans equal.ge
    exact (min_le_left _ _).trans atRim.ge
  intro chosen
  rw [chosen]
  rcases lt_or_ge rim (fullLevel q R h) with overflow | fits
  · rw [min_eq_left overflow.le]
    have remaining := (volume_strict q radius (depth.trans initial) overflow).trans_eq total
    exact ⟨depth.trans initial,le_rfl,remaining.le,Or.inr rfl⟩
  rw [min_eq_right fits]
  exact ⟨positive,fits,total.le,Or.inl total⟩

-- The surface is bounded by the wall height on the whole disk.
lemma below_wall (speed : 0 ≤ q) (level : 0 ≤ L) {r : ℝ} (radial : r ∈ Icc 0 R) :
    height q R L r ≤ L :=
  max_le level (sub_le_self _ (mul_nonneg speed
    (sub_nonneg.mpr (pow_le_pow_left₀ radial.1 radial.2 2))))

end RotatingGlass
open RotatingGlass

-- PDF 470:27–30. For the same R = h = 1, g = ω = 2, the
-- deeper glass retains all the liquid and the shorter one spills.
theorem exercise_8_3_4_f_obstruction :
    Steady 1 1 1 2 (3/2) ∧ Steady 1 1 1 1 1 ∧
      volume 1 1 1 < volume 1 1 (3/2) ∧ height 1 1 1 1 ≠ height 1 1 (3/2) 1 := by
  have levels := fun rim (initial : (1 : ℝ) ≤ rim) L =>
    steady_iff (L := L) (ω := 2) (g := 2) (R := 1) (by norm_num) (by norm_num)
      (by norm_num) initial
  norm_num [fullLevel] at levels
  refine ⟨(levels 2 (by norm_num) _).mpr ?_,(levels 1 le_rfl _).mpr ?_,
    volume_strict _ (by norm_num) (by norm_num) (by norm_num),?_⟩
  · norm_num
  · norm_num
  norm_num [height]

-- Supplied answer with a specified rim and no transient loss.
-- In the no-spill case the minimum reduces to fullLevel.
theorem exercise_8_3_4_f_corrected {R g ω h rim : ℝ}
    (gravity : 0 < g) (radius : 0 < R) (depth : 0 ≤ h) (initial : h ≤ rim) :
    let q := ω^2/(2*g)
    let L := min rim (fullLevel q R h)
    Steady q R h rim L ∧
      (∀ r ∈ Icc 0 R, height q R L r ≤ rim) ∧
      (∀ r, 0 < height q R L r → HasDerivAt (height q R L) (ω^2/g*r) r) ∧
      ∀ (U : ℝ → ℝ) (A ρ : ℝ), 0 < ρ → A ∈ Icc 0 R → 0 ≤ U A →
        (A = 0 ∨ U A = 0) → (∀ r ∈ Ico 0 A, U r = 0) →
        ContinuousOn U (Icc A R) →
        (∀ r ∈ Ioo A R, ∃ v, HasDerivAt U v r ∧ ρ*ω^2*r - ρ*g*v = 0) →
        U R ≤ rim →
        (∫ r in (0 : ℝ)..R, 2*r * U r) ≤ R^2*h →
        ((∫ r in (0 : ℝ)..R, 2*r * U r) = R^2*h ∨ U R = rim) →
        ∀ x y : ℝ, x^2+y^2 ≤ R^2 →
          U (√(x^2+y^2)) = max 0 (L - q * (R^2 - (x^2+y^2))) := by
  intro q L
  have solution : Steady q R h rim L :=
    (steady_iff (ω := ω) gravity radius depth initial).mpr rfl
  refine ⟨solution,fun r radial => ?_,fun _ wet => slope gravity wet,?_⟩
  · have speed : 0 ≤ q := by unfold q; positivity
    exact (below_wall speed solution.1 radial).trans solution.2.1
  intro U A ρ density inner bottom edge dry continuous balance below remaining loss x y disk
  have shape := profile density gravity inner bottom edge dry continuous balance
  have level : 0 ≤ U R := by
    have wall := shape (right_mem_Icc.mpr radius.le)
    exact (le_max_left _ _).trans wall.ge
  have total : (∫ r in (0 : ℝ)..R, 2*r * U r) = volume q R (U R) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le radius.le]
    exact fun r radial => congrArg (fun z => 2*r*z) (shape radial)
  rw [total] at remaining loss
  have equilibrium : Steady q R h rim (U R) := ⟨level,below,remaining,loss⟩
  have unique : U R = L := (steady_iff (ω := ω) gravity radius depth initial).mp equilibrium
  have radial : √(x^2+y^2) ∈ Icc (0 : ℝ) R :=
    ⟨Real.sqrt_nonneg _, Real.sqrt_le_iff.mpr ⟨radius.le,disk⟩⟩
  rw [shape radial,unique,height,Real.sq_sqrt (by positivity : 0 ≤ x^2+y^2)]

abbrev TwoRimsDifferentSurfaces := @exercise_8_3_4_f_obstruction
abbrev RotatingSurfaceWithRim := @exercise_8_3_4_f_corrected
end
end Zorich.MathematicalAnalysis1.Chapter08
