import Wilansky.TopologyForAnalysis.Chapter05.ConvexDomains
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Order.IntermediateValue

/-! The Hilbert cube is homogeneous. A homeomorphism of the square carries a
corner to an interior point of an edge. Applying it to each pair of
neighboring coordinates in turn pushes the boundary condition to infinity. -/

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter06
open Set Function Topology unitInterval

namespace HilbertCube

/-- Height of the slanted segment that starts at `a` on the lower edge. -/
def height (a : ℝ) : ℝ := min 1 (3 / 2 - a)
/-- Horizontal displacement of the same segment. -/
def drift (a : ℝ) : ℝ := min a (1 - a)

theorem height_low {a : ℝ} (h : a ≤ 1 / 2) : height a = 1 := min_eq_left (by linarith)
theorem height_high {a : ℝ} (h : 1 / 2 ≤ a) : height a = 3 / 2 - a := min_eq_right (by linarith)
theorem drift_low {a : ℝ} (h : a ≤ 1 / 2) : drift a = a := min_eq_left (by linarith)
theorem drift_high {a : ℝ} (h : 1 / 2 ≤ a) : drift a = 1 - a := min_eq_right (by linarith)

theorem slant_mem (p : I × I) :
    (p.1 : ℝ) + p.2 * drift p.1 ∈ I ∧ (p.2 : ℝ) * height p.1 ∈ I := by
  obtain ⟨⟨a, a0, a1⟩, ⟨s, s0, s1⟩⟩ := p
  simp only [mem_Icc]
  rcases le_total a (1 / 2) with h | h
  · rw [height_low h, drift_low h]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith
  · rw [height_high h, drift_high h]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith

/-- Send each vertical segment of the square to a slanted one. -/
def slant (p : I × I) : I × I := (⟨_, (slant_mem p).1⟩, ⟨_, (slant_mem p).2⟩)

theorem continuous_slant : Continuous slant := by
  unfold slant height drift
  fun_prop

theorem slant_lt {a b s t : ℝ} (a0 : 0 ≤ a) (b1 : b ≤ 1) (less : a < b)
    (s0 : 0 ≤ s) (s1 : s ≤ 1) (_ : 0 ≤ t) (t1 : t ≤ 1)
    (level : s * height a = t * height b) : a + s * drift a < b + t * drift b := by
  rcases le_total b (1 / 2) with hb | hb
  · have ha : a ≤ 1 / 2 := by linarith
    rw [height_low ha, height_low hb] at level
    rw [drift_low ha, drift_low hb]
    nlinarith
  rcases le_total a (1 / 2) with ha | ha
  · rw [height_low ha, height_high hb] at level
    rw [drift_low ha, drift_high hb]
    have : a + s * a ≤ 1 / 2 + s / 2 := by nlinarith
    have : 1 / 2 + s / 2 ≤ b + t * (1 - b) := by nlinarith
    rcases ha.lt_or_eq with h | h
    · nlinarith
    · subst h
      nlinarith
  · rw [height_high ha, height_high hb] at level
    rw [drift_high ha, drift_high hb]
    have st : s ≤ t := by nlinarith
    nlinarith

theorem slant_injective : Injective slant := by
  rintro ⟨a, s⟩ ⟨b, t⟩ same
  have first : (a : ℝ) + s * drift a = b + t * drift b := congrArg (fun p : I × I => (p.1 : ℝ)) same
  have second : (s : ℝ) * height a = t * height b := congrArg (fun p : I × I => (p.2 : ℝ)) same
  have ab : (a : ℝ) = b := by
    rcases lt_trichotomy (a : ℝ) b with h | h | h
    · exact absurd first (slant_lt a.2.1 b.2.2 h s.2.1 s.2.2 t.2.1 t.2.2 second).ne
    · exact h
    · exact absurd first.symm (slant_lt b.2.1 a.2.2 h t.2.1 t.2.2 s.2.1 s.2.2 second.symm).ne
  rw [ab] at second
  have positive : 0 < height b := lt_min one_pos (by linarith [b.2.2])
  exact Prod.ext (Subtype.ext ab) (Subtype.ext (mul_right_cancel₀ positive.ne' second))

theorem slant_surjective : Surjective slant := by
  rintro ⟨x, y⟩
  let last : ℝ := min 1 (3 / 2 - y)
  have y1 := y.2.2
  have y0 := y.2.1
  have last0 : 0 ≤ last := le_min zero_le_one (by linarith)
  have positive {a : ℝ} (h : a ≤ 1) : 0 < height a := lt_min one_pos (by linarith)
  have room {a : ℝ} (h : a ≤ last) : (y : ℝ) ≤ height a :=
    le_min y1 (by linarith [h.trans (min_le_right _ _)])
  have continuous : ContinuousOn (fun a : ℝ => a + y / height a * drift a) (Icc 0 last) := by
    have h : ContinuousOn height (Icc 0 last) := by unfold height; fun_prop
    have d : ContinuousOn drift (Icc 0 last) := by unfold drift; fun_prop
    exact continuousOn_id.add ((continuousOn_const.div h fun a ha =>
      (positive (ha.2.trans (min_le_left _ _))).ne').mul d)
  have start : (0 : ℝ) + y / height 0 * drift 0 = 0 := by
    rw [drift_low (by norm_num)]; ring
  have finish : last + y / height last * drift last = 1 := by
    rcases le_total (y : ℝ) (1 / 2) with h | h
    · rw [show last = 1 from min_eq_left (by linarith), drift_high (by norm_num)]; ring
    · have e : last = 3 / 2 - y := min_eq_right (by linarith)
      have half : 1 / 2 ≤ last := by rw [e]; linarith
      have nonzero : (y : ℝ) ≠ 0 := by linarith
      rw [height_high half, drift_high half, e, show 3 / 2 - (3 / 2 - (y : ℝ)) = y by ring,
        div_self nonzero]
      ring
  have target : (x : ℝ) ∈ Icc ((0 : ℝ) + y / height 0 * drift 0)
      (last + y / height last * drift last) := by rw [start, finish]; exact x.2
  obtain ⟨a, ha, value⟩ := intermediate_value_Icc last0 continuous target
  have a1 : a ≤ 1 := ha.2.trans (min_le_left _ _)
  refine ⟨(⟨a, ha.1, a1⟩, ⟨y / height a, div_nonneg y0 (positive a1).le,
    (div_le_one (positive a1)).mpr (room ha.2)⟩), Prod.ext (Subtype.ext value) (Subtype.ext ?_)⟩
  exact div_mul_cancel₀ _ (positive a1).ne'

def slantHomeo : I × I ≃ₜ I × I :=
  continuous_slant.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective slant ⟨slant_injective, slant_surjective⟩)

theorem slant_contracts (a s t : I) :
    |((slant (a, s)).1 : ℝ) - (slant (a, t)).1| ≤ |(s : ℝ) - t| / 2 := by
  change |((a : ℝ) + s * drift a) - (a + t * drift a)| ≤ _
  rw [show ((a : ℝ) + s * drift a) - (a + t * drift a) = (s - t) * drift a by ring, abs_mul]
  have nonneg : 0 ≤ drift a := le_min a.2.1 (by linarith [a.2.2])
  have small : drift a ≤ 1 / 2 := by
    rcases le_total (a : ℝ) (1 / 2) with h | h
    · rwa [drift_low h]
    · rw [drift_high h]; linarith
  rw [abs_of_nonneg nonneg]
  nlinarith [abs_nonneg ((s : ℝ) - t)]

def half : I := ⟨1 / 2, by norm_num, by norm_num⟩

theorem slant_half : slant (half, 1) = (1, 1) := by
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
  · change (1 / 2 : ℝ) + 1 * drift (1 / 2) = 1
    rw [drift_low le_rfl]; norm_num
  · change (1 : ℝ) * height (1 / 2) = 1
    rw [height_low le_rfl]; norm_num

/-- Process the first two coordinates and keep the second output. -/
def step (y : ℕ → I) : ℕ → I
  | 0 => (slantHomeo.symm (y 0, y 1)).2
  | j + 1 => y (j + 2)

/-- Coordinates still to be processed after `n` steps. -/
def rest (x : ℕ → I) : ℕ → ℕ → I
  | 0 => x
  | n + 1 => step (rest x n)

/-- Carry the boundary coordinate along the whole sequence. -/
def sweep (x : ℕ → I) (n : ℕ) : I := (slantHomeo.symm (rest x n 0, rest x n 1)).1

theorem continuous_rest (n : ℕ) : Continuous fun x => rest x n := by
  induction n with
  | zero => exact continuous_id
  | succ n ih =>
    refine continuous_pi fun k => ?_
    have coordinate (j : ℕ) : Continuous fun x => rest x n j := (continuous_apply j).comp ih
    cases k with
    | zero => exact continuous_snd.comp (slantHomeo.symm.continuous.comp
        ((coordinate 0).prodMk (coordinate 1)))
    | succ j => exact coordinate (j + 2)

theorem continuous_sweep : Continuous sweep :=
  continuous_pi fun n => continuous_fst.comp (slantHomeo.symm.continuous.comp
    (((continuous_apply 0).comp (continuous_rest n)).prodMk
      ((continuous_apply 1).comp (continuous_rest n))))

theorem rest_recover (x : ℕ → I) (n : ℕ) :
    slant (sweep x n, rest x (n + 1) 0) = (rest x n 0, rest x n 1) :=
  slantHomeo.apply_symm_apply (rest x n 0, rest x n 1)

theorem rest_tail (x : ℕ → I) (n k : ℕ) : rest x n (k + 1) = x (n + k + 1) := by
  induction n generalizing k with
  | zero => simp [rest]
  | succ n ih =>
    change rest x n (k + 1 + 1) = _
    rw [ih]; congr 1; omega

theorem sweep_injective : Injective sweep := by
  intro x y same
  have close (k n : ℕ) : |((rest x n 0 : I) : ℝ) - rest y n 0| ≤ (1 / 2) ^ k := by
    induction k generalizing n with
    | zero =>
      rw [pow_zero, abs_le]
      constructor <;> linarith [(rest x n 0).2.1, (rest x n 0).2.2, (rest y n 0).2.1,
        (rest y n 0).2.2]
    | succ k ih =>
      have step := slant_contracts (sweep x n) (rest x (n + 1) 0) (rest y (n + 1) 0)
      have hx := congrArg Prod.fst (rest_recover x n)
      have hy := congrArg Prod.fst (rest_recover y n)
      rw [← congrFun same n] at hy
      rw [hx, hy] at step
      rw [pow_succ]
      linarith [ih (n + 1)]
  have carried (n : ℕ) : rest x n 0 = rest y n 0 := by
    have zero := ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)) fun k => close k n
    exact Subtype.ext (sub_eq_zero.mp (abs_nonpos_iff.mp zero))
  funext n
  cases n with
  | zero => exact carried 0
  | succ n =>
    have hx := congrArg Prod.snd (rest_recover x n)
    have hy := congrArg Prod.snd (rest_recover y n)
    rw [← congrFun same n, ← carried (n + 1)] at hy
    have := hx.symm.trans hy
    simpa [rest_tail] using this

theorem rest_shift (x : ℕ → I) (n : ℕ) : rest x (n + 1) = rest (rest x 1) n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg step ih

theorem sweep_approximates (N : ℕ) (a : ℕ → I) : ∃ x, ∀ n < N, sweep x n = a n := by
  induction N generalizing a with
  | zero => exact ⟨fun _ => 0, by simp⟩
  | succ N ih =>
    obtain ⟨y, agree⟩ := ih fun n => a (n + 1)
    let pair := slant (a 0, y 0)
    let x : ℕ → I := fun k => Nat.casesOn k pair.1 fun j => Nat.casesOn j pair.2 fun i => y (i + 1)
    have undo : slantHomeo.symm (x 0, x 1) = (a 0, y 0) := slantHomeo.symm_apply_apply (a 0, y 0)
    have next : rest x 1 = y := by
      funext k
      cases k with
      | zero => exact congrArg Prod.snd undo
      | succ k => rfl
    refine ⟨x, fun n hn => ?_⟩
    cases n with
    | zero => exact congrArg Prod.fst undo
    | succ n =>
      rw [← agree n (by omega)]
      unfold sweep
      rw [rest_shift, next]

theorem sweep_surjective : Surjective sweep := by
  intro a
  have closed : IsClosed (range sweep) := (isCompact_range continuous_sweep).isClosed
  choose x agree using fun N => sweep_approximates N a
  have limit : Filter.Tendsto (fun N => sweep (x N)) Filter.atTop (𝓝 a) :=
    tendsto_pi_nhds.mpr fun n => tendsto_const_nhds.congr'
      ((Filter.eventually_gt_atTop n).mono fun N hN => (agree N n hN).symm)
  exact closed.mem_of_tendsto limit (Filter.Eventually.of_forall fun N => mem_range_self _)

def sweepHomeo : (ℕ → I) ≃ₜ (ℕ → I) :=
  continuous_sweep.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective sweep ⟨sweep_injective, sweep_surjective⟩)

theorem sweep_ones : sweepHomeo (fun _ => 1) = fun _ => half := by
  have back : slantHomeo.symm (1, 1) = (half, 1) :=
    slantHomeo.symm_apply_eq.mpr slant_half.symm
  have constant (n : ℕ) : rest (fun _ => 1) n = fun _ => 1 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      funext k
      cases k with
      | zero => change (slantHomeo.symm (rest _ n 0, rest _ n 1)).2 = 1; rw [ih, back]
      | succ k => change rest _ n (k + 2) = 1; rw [ih]
  funext n
  change (slantHomeo.symm (rest _ n 0, rest _ n 1)).1 = half
  rw [constant, back]

/-- Two points are related when a symmetry of the cube carries one to the other. -/
def Related (x y : ℕ → I) := ∃ e : (ℕ → I) ≃ₜ (ℕ → I), e x = y

theorem Related.symm {x y : ℕ → I} : Related x y → Related y x :=
  fun ⟨e, h⟩ => ⟨e.symm, by rw [← h, e.symm_apply_apply]⟩

theorem Related.trans {x y z : ℕ → I} : Related x y → Related y z → Related x z :=
  fun ⟨e, h⟩ ⟨f, k⟩ => ⟨e.trans f, by rw [← k, ← h]; rfl⟩

/-- On an infinite set of coordinates, ones can be replaced by halves. -/
theorem replace_on {J : Set ℕ} (infinite : J.Infinite) (x y : ℕ → I)
    (ones : ∀ i ∈ J, x i = 1) (halves : ∀ i ∈ J, y i = half) (outside : ∀ i ∉ J, x i = y i) :
    Related x y := by
  classical
  haveI := infinite.to_subtype
  let code : ↥J ≃ ℕ := Classical.choice (nonempty_equiv_of_countable)
  let onJ : (↥J → I) ≃ₜ (↥J → I) :=
    (Homeomorph.piCongrLeft (Y := fun _ : ℕ => I) code).trans
      (sweepHomeo.trans (Homeomorph.piCongrLeft (Y := fun _ : ℕ => I) code).symm)
  have sent : onJ (fun _ => 1) = fun _ => half := by
    have push : Homeomorph.piCongrLeft (Y := fun _ : ℕ => I) code (fun _ => 1) = fun _ => 1 := by
      funext n
      obtain ⟨j, rfl⟩ := code.surjective n
      exact Equiv.piCongrLeft_apply_apply (fun _ : ℕ => I) code (fun _ => 1) j
    change (Homeomorph.piCongrLeft (Y := fun _ : ℕ => I) code).symm
      (sweepHomeo (Homeomorph.piCongrLeft (Y := fun _ : ℕ => I) code fun _ => 1)) = _
    rw [push, sweep_ones]
    rfl
  let split := Homeomorph.piEquivPiSubtypeProd (· ∈ J) (fun _ : ℕ => I)
  refine ⟨split.trans ((onJ.prodCongr (.refl _)).trans split.symm), ?_⟩
  change split.symm (onJ (split x).1, (split x).2) = y
  rw [Homeomorph.symm_apply_eq]
  have left : (split x).1 = fun _ => 1 := funext fun i => ones i i.2
  rw [left, sent]
  exact Prod.ext (funext fun i => (halves i i.2).symm) (funext fun i => outside i i.2)

/-- Each coordinate can be moved to an endpoint or to the middle. -/
theorem normalize (x : I) : ∃ e : I ≃ₜ I, e x = 1 ∨ e x = half := by
  by_cases one : x = 1
  · exact ⟨.refl _, .inl one⟩
  by_cases zero : x = 0
  · exact ⟨unitInterval.symmHomeomorph, .inl (by rw [zero]; exact unitInterval.symm_zero)⟩
  have x0 : 0 < (x : ℝ) := unitInterval.pos_iff_ne_zero.mpr zero
  have x1 : (x : ℝ) < 1 := unitInterval.lt_one_iff_ne_one.mpr one
  -- A quotient of linear forms fixes both endpoints and moves `x` to the middle.
  have den (t : I) : 0 < (1 - x : ℝ) * t + x * (1 - t) := by
    rcases t.2.1.eq_or_lt with h | h
    · rw [← h]; linarith
    · nlinarith [t.2.2, mul_pos (sub_pos.mpr x1) h, mul_nonneg x0.le (sub_nonneg.mpr t.2.2)]
  let f (t : I) : I := ⟨(1 - x) * t / ((1 - x) * t + x * (1 - t)),
    div_nonneg (mul_nonneg (by linarith) t.2.1) (den t).le,
    (div_le_one (den t)).mpr (by nlinarith [t.2.2, mul_nonneg x0.le (sub_nonneg.mpr t.2.2)])⟩
  have continuous : Continuous f := by
    refine Continuous.subtype_mk (Continuous.div (by fun_prop) (by fun_prop) fun t => (den t).ne') _
  have increasing : StrictMono f := by
    intro s t less
    change (1 - x : ℝ) * s / _ < (1 - x) * t / _
    rw [div_lt_div_iff₀ (den s) (den t)]
    have : (s : ℝ) < t := less
    nlinarith [mul_pos (mul_pos x0 (sub_pos.mpr x1)) (sub_pos.mpr this)]
  have onto : Surjective f := by
    have low : f 0 = 0 := Subtype.ext (by simp [f])
    have high : f 1 = 1 := Subtype.ext (by
      change (1 - x : ℝ) * 1 / ((1 - x) * 1 + x * (1 - 1)) = 1
      rw [show (1 - x : ℝ) * 1 + x * (1 - 1) = (1 - x) * 1 by ring]
      exact div_self (by linarith))
    intro t
    exact mem_range_of_exists_le_of_exists_ge continuous ⟨0, by rw [low]; exact t.2.1⟩
      ⟨1, by rw [high]; exact t.2.2⟩
  refine ⟨continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective f ⟨increasing.injective, onto⟩), .inr (Subtype.ext ?_)⟩
  change (1 - x : ℝ) * x / ((1 - x) * x + x * (1 - x)) = 1 / 2
  have : (x : ℝ) * (1 - x) ≠ 0 := (mul_pos x0 (sub_pos.mpr x1)).ne'
  rw [div_eq_div_iff (by nlinarith [mul_pos x0 (sub_pos.mpr x1)]) two_ne_zero]
  ring

theorem related_half (x : ℕ → I) : Related x fun _ => half := by
  classical
  choose e value using fun n => normalize (x n)
  let y : ℕ → I := fun n => e n (x n)
  have first : Related x y := ⟨Homeomorph.piCongrRight e, rfl⟩
  refine first.trans ?_
  let J : Set ℕ := {n | y n = 1}
  have other : ∀ n ∉ J, y n = half := fun n hn => (value n).resolve_left hn
  by_cases finite : J.Finite
  · have ones : Related (fun _ => 1) y :=
      replace_on finite.infinite_compl _ y (fun _ _ => rfl) (fun n hn => other n hn)
        fun n hn => (not_not.mp hn : n ∈ J).symm
    exact ones.symm.trans (replace_on infinite_univ _ _ (fun _ _ => rfl) (fun _ _ => rfl)
      fun n hn => absurd (mem_univ n) hn)
  · exact replace_on finite y _ (fun _ h => h) (fun _ _ => rfl) other

end HilbertCube

-- Supplied proof of §6.4 Problem 204 (printed p. 102, PDF 122:23).
theorem problem_6_4_204 : Chapter05.Homogeneous (ℕ → unitInterval) := fun x y =>
  (HilbertCube.related_half x).trans (HilbertCube.related_half y).symm
abbrev HilbertCubeHomogeneous := problem_6_4_204

end Wilansky.TopologyForAnalysis.Chapter06
