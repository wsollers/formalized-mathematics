import Bruckner.ElementaryRealAnalysis.Chapter03.ChallengeComparisonRates
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! Exercise 3.12.5(f,g). At depth two the lower endpoint in the display
already violates positivity. We work on any ray where all log arguments
and the final logarithm are positive. The first two levels can start at two. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter03

open Filter Finset Real
open scoped Topology
noncomputable section

namespace ChallengeLog

abbrev L (d : ℕ) (x : ℝ) := log^[d] x
abbrev W (d : ℕ) (x : ℝ) := ∏ i ∈ range d, L i x
abbrev Good (d : ℕ) (x : ℝ) := ∀ i ≤ d, 0 < L i x
abbrev X (N k : ℕ) := (N : ℝ) + k

/-- In (f) only the last logarithm occurs; in (g) all preceding factors remain. -/
abbrev thin (N d k : ℕ) := 1 / (X N k * L d (X N k))
abbrev tier (p : ℝ) (d : ℕ) (x : ℝ) := 1 / (W d x * L d x ^ p)

lemma step (d : ℕ) (x : ℝ) : L (d + 1) x = log (L d x) := by
  exact Function.iterate_succ_apply' log d x

lemma productStep (d : ℕ) (x : ℝ) : W (d + 1) x = W d x * L d x := by
  exact prod_range_succ _ _

lemma top (d : ℕ) : Tendsto (L d) atTop atTop := by
  induction d with
  | zero => exact tendsto_id
  | succ d ih =>
    exact (tendsto_log_atTop.comp ih).congr fun x => (step d x).symm

lemma shiftedTop (N : ℕ) : Tendsto (X N) atTop atTop := by
  exact tendsto_atTop_mono (fun k => le_add_of_nonneg_left (Nat.cast_nonneg N))
    tendsto_natCast_atTop_atTop

lemma nextPosition (N k : ℕ) : X N (k + 1) = X N k + 1 := by
  simp only [X, Nat.cast_add, Nat.cast_one, add_assoc]

lemma lower {N : ℕ} (hN : 2 ≤ N) (k : ℕ) : 1 < X N k := by
  have hn : (2 : ℝ) ≤ N := by exact_mod_cast hN
  unfold X
  linarith [Nat.cast_nonneg (α := ℝ) k]

lemma mono {d : ℕ} {x y : ℝ} (hx : Good d x) (h : x ≤ y) : L d x ≤ L d y := by
  induction d with
  | zero => exact h
  | succ d ih =>
    rw [step, step]
    exact log_le_log (hx d d.le_succ) (ih (fun i hi => hx i (hi.trans d.le_succ)))

lemma extend {d : ℕ} {x y : ℝ} (hx : Good d x) (h : x ≤ y) : Good d y := by
  exact fun i hi => (hx i hi).trans_le
    (mono (d := i) (fun j hj => hx j (hj.trans hi)) h)

lemma goodAt {d N : ℕ} (h : Good d N) (k : ℕ) : Good d (X N k) := by
  exact extend h (le_add_of_nonneg_right (Nat.cast_nonneg k))

lemma productPos {d : ℕ} {x : ℝ} (hx : Good d x) : 0 < W d x := by
  exact prod_pos fun i hi => hx i (mem_range.mp hi).le

lemma derivLayer {d : ℕ} {x : ℝ} (hx : Good d x) :
    HasDerivAt (L d) (1 / W d x) x := by
  induction d with
  | zero =>
    change HasDerivAt id (1 / ∏ i ∈ range 0, L i x) x
    simpa using hasDerivAt_id x
  | succ d ih =>
    have h := (ih (fun i hi => hx i (hi.trans d.le_succ))).log (hx d d.le_succ).ne'
    rw [div_div] at h
    rw [show L (d + 1) = fun y => log (L d y) from funext (step d), productStep]
    exact h

lemma unitStep {F g : ℝ → ℝ} {x : ℝ} (h : ∀ y ≥ x, HasDerivAt F (g y) y) :
    ∃ y ∈ Set.Ioo x (x + 1), g y = F (x + 1) - F x := by
  obtain ⟨y, hy, he⟩ := exists_hasDerivAt_eq_slope F g (lt_add_of_pos_right x one_pos)
    (fun z hz => (h z hz.1).continuousAt.continuousWithinAt)
    (fun z hz => h z hz.1.le)
  exact ⟨y, hy, by simpa only [add_sub_cancel_left, div_one] using he⟩

lemma firstDiverges {N : ℕ} (hN : 2 ≤ N) :
    Tendsto (fun n => ∑ k ∈ range n, thin N 1 k) atTop atTop := by
  let F := fun x : ℝ => log (log x)
  have hd (x : ℝ) (hx : 1 < x) : HasDerivAt F (1 / (x * log x)) x := by
    have h := (hasDerivAt_log (zero_lt_one.trans hx).ne').log (log_pos hx).ne'
    rw [one_div, mul_inv]
    simpa only [F, div_eq_mul_inv] using h
  have hstep (k : ℕ) : F (X N (k + 1)) - F (X N k) ≤ thin N 1 k := by
    have hk := lower hN k
    obtain ⟨y, hy, he⟩ := unitStep (g := fun y => 1 / (y * log y))
      (x := X N k) (fun y h => hd y (hk.trans_le h))
    rw [nextPosition, ← he]
    have hp := zero_lt_one.trans hk
    exact one_div_le_one_div_of_le (mul_pos hp (log_pos hk))
      (mul_le_mul hy.1.le (log_le_log hp hy.1.le) (log_pos hk).le (hp.trans hy.1).le)
  have ht : Tendsto (fun n => F (X N n)) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_log_atTop.comp (shiftedTop N))
  have ht' : Tendsto (fun n => F (X N n) - F (X N 0)) atTop atTop :=
    tendsto_atTop.mpr fun b => (ht.eventually_ge_atTop (b + F (X N 0))).mono
      fun _ h => le_sub_iff_add_le.mpr h
  refine tendsto_atTop_mono ?_ ht'
  intro n
  rw [← sum_range_sub (fun k => F (X N k)) n]
  exact sum_le_sum fun k _ => hstep k

lemma thinDiverges {N d : ℕ} (hN : 2 ≤ N) (h : Good (d + 1) N) :
    Tendsto (fun n => ∑ k ∈ range n, thin N (d + 1) k) atTop atTop := by
  refine tendsto_atTop_mono (fun n => sum_le_sum fun k _ => ?_) (firstDiverges hN)
  have hk := goodAt h k
  have hx := zero_lt_one.trans (lower hN k)
  have hlt (i : ℕ) (hi : i ≤ d) : L (i + 1) (X N k) ≤ L 1 (X N k) := by
    induction i with
    | zero => exact le_rfl
    | succ i ih =>
      rw [step (i + 1)]
      exact (log_le_self (hk (i + 1) (hi.trans d.le_succ)).le).trans (ih (by omega))
  exact one_div_le_one_div_of_le (mul_pos hx (hk _ le_rfl))
    (mul_le_mul_of_nonneg_left (hlt d le_rfl) hx.le)

lemma tierPos {d : ℕ} {x : ℝ} (p : ℝ) (h : Good d x) : 0 < tier p d x := by
  exact one_div_pos.mpr (mul_pos (productPos h) (rpow_pos_of_pos (h d le_rfl) _))

lemma tierDecreases {d : ℕ} {p x y : ℝ} (hp : 1 < p) (hx : Good d x) (h : x ≤ y) :
    tier p d y ≤ tier p d x := by
  have hw : W d x ≤ W d y := by
    refine prod_le_prod (fun i hi => (hx i (mem_range.mp hi).le).le) fun i hi => ?_
    exact mono (fun j hj => hx j (hj.trans (mem_range.mp hi).le)) h
  have hr := rpow_le_rpow (hx d le_rfl).le (mono hx h) (zero_lt_one.trans hp).le
  have hp' := rpow_pos_of_pos (hx d le_rfl) p
  exact one_div_le_one_div_of_le (mul_pos (productPos hx) hp')
    (mul_le_mul hw hr hp'.le (productPos (extend hx h)).le)

lemma tierConverges {N d : ℕ} {p : ℝ} (hp : 1 < p) (h : Good d N) :
    ∃ s, OrderedSum (fun k => tier p d (X N k)) s := by
  let F := fun x : ℝ => L d x ^ (1 - p) / (1 - p)
  have hd (x : ℝ) (hx : Good d x) : HasDerivAt F (tier p d x) x := by
    have hp' := (hx d le_rfl)
    have hD := ((derivLayer hx).rpow_const (p := 1 - p) (Or.inl hp'.ne')).div_const (1 - p)
    rw [show 1 - p - 1 = -p by ring, rpow_neg hp'.le, mul_right_comm _ (1 - p),
      mul_div_cancel_right₀ _ (sub_ne_zero.mpr hp.ne), ← div_eq_mul_inv, div_div] at hD
    exact hD
  have hstep (k : ℕ) : tier p d (X N (k + 1)) ≤ F (X N (k + 1)) - F (X N k) := by
    have hk := goodAt h k
    obtain ⟨y, hy, he⟩ := unitStep (F := F) (g := tier p d) (x := X N k)
      (fun y hxy => hd y (extend hk hxy))
    rw [nextPosition, ← he]
    exact tierDecreases hp (extend hk hy.1.le) hy.2.le
  have hs : Summable (fun k => tier p d (X N (k + 1))) := by
    refine summable_of_sum_range_le (c := -F (X N 0))
      (fun k => (tierPos p (goodAt h (k + 1))).le) fun n => ?_
    refine (sum_le_sum (fun k (_ : k ∈ range n) => hstep k)).trans ?_
    rw [sum_range_sub (fun k => F (X N k)) n]
    have hn : F (X N n) ≤ 0 := div_nonpos_of_nonneg_of_nonpos
      (rpow_pos_of_pos (goodAt h n d le_rfl) _).le (sub_nonpos.mpr hp.le)
    linarith
  exact ⟨_, ((summable_nat_add_iff (f := fun k => tier p d (X N k)) 1).mp hs).hasSum.tendsto_sum_nat⟩

end ChallengeLog

open ChallengeLog

theorem p230_l46 (d : ℕ) : (∃ N : ℕ, 2 ≤ N ∧ Good d N) ∧ Good 1 2 := by
  have he (m : ℕ) : ∀ᶠ n : ℕ in atTop, Good m n := by
    induction m with
    | zero =>
      filter_upwards [eventually_gt_atTop 0] with n hn
      intro i hi
      obtain rfl : i = 0 := by omega
      exact Nat.cast_pos.mpr hn
    | succ m ih =>
      filter_upwards [ih, ((top (m + 1)).comp tendsto_natCast_atTop_atTop).eventually
        (eventually_gt_atTop 0)] with n hn hn'
      intro i hi
      rcases hi.eq_or_lt with rfl | hlt
      · exact hn'
      · exact hn i (Nat.le_of_lt_succ hlt)
  refine ⟨((eventually_ge_atTop 2).and (he d)).exists, ?_⟩
  intro i hi
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · exact zero_lt_two
  · exact log_pos one_lt_two

abbrev AdmissibleStartsForLogarithmicTails := p230_l46

theorem exercise_3_12_5_f_obstruction :
    log (log 2) < 0 ∧ 1 / (2 * log (log 2)) < 0 ∧ ¬ ∃ y, exp y = log (log 2) := by
  have h : log (log 2) < 0 := log_neg (log_pos one_lt_two) (by
    linarith [log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num)])
  refine ⟨h, div_neg_of_pos_of_neg one_pos (mul_neg_of_pos_of_neg zero_lt_two h), ?_⟩
  rintro ⟨y, hy⟩
  exact (exp_pos y).not_ge (hy.trans_le h.le)

abbrev NestedLogarithmFailsAtTwo := exercise_3_12_5_f_obstruction

theorem exercise_3_12_5_g_obstruction :
    1 / (2 * log 2 * log (log 2) ^ 3) < 0 := by
  have h := exercise_3_12_5_f_obstruction.1
  apply div_neg_of_pos_of_neg one_pos
  apply mul_neg_of_pos_of_neg (mul_pos zero_lt_two (log_pos one_lt_two))
  rw [pow_succ]
  exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero h.ne) h

abbrev CubicLogarithmicPowerFailsAtTwo := exercise_3_12_5_g_obstruction

theorem exercise_3_12_5_f_corrected {d N : ℕ} (hN : 2 ≤ N) (h : Good (d + 1) N) :
    (∀ k, 0 < thin N (d + 1) k) ∧
    (¬ ∃ s, OrderedSum (thin N (d + 1)) s) ∧
    (¬ ∃ s, OrderedSum (fun k => 1 / X N k) s) ∧
    VanishingTermRatio (thin N (d + 1)) (fun k => 1 / X N k) ∧
    (Good (d + 2) N → VanishingTermRatio (thin N (d + 1)) (thin N (d + 2))) := by
  have hx (k : ℕ) := zero_lt_one.trans (lower hN k)
  have ht := (top (d + 1)).comp (shiftedTop N)
  refine ⟨fun k => one_div_pos.mpr (mul_pos (hx k) (goodAt h k _ le_rfl)),
    fun ⟨s, hs⟩ => not_tendsto_nhds_of_tendsto_atTop (thinDiverges hN h) s hs, ?_, ?_, ?_⟩
  · intro hs
    apply Real.not_summable_one_div_natCast
    apply (summable_nat_add_iff N).mp
    have hs' := (ChallengeComparison.nonneg (fun k => (one_div_pos.mpr (hx k)).le)).mp hs
    refine hs'.congr fun k => ?_
    rw [Nat.cast_add, add_comm]
  · refine (ht.const_div_atTop 1).congr fun k => ?_
    change 1 / L (d + 1) (X N k) = thin N (d + 1) k / (1 / X N k)
    unfold thin
    rw [div_div_div_cancel_left' _ _ one_ne_zero]
    have hk := hx k
    have hl := goodAt h k (d + 1) le_rfl
    field_simp <;> ring
  · intro h'
    refine (isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp ht).congr fun k => ?_
    change log (L (d + 1) (X N k)) / L (d + 1) (X N k) =
      thin N (d + 1) k / thin N (d + 2) k
    unfold thin
    rw [div_div_div_cancel_left' _ _ one_ne_zero, ← step]
    have hk := hx k
    have hl := goodAt h k (d + 1) le_rfl
    have hl' := goodAt h' k (d + 2) le_rfl
    field_simp <;> ring

abbrev NestedLogDenominatorsDivergeInIncreasingOrder := @exercise_3_12_5_f_corrected

theorem exercise_3_12_5_g_corrected {p : ℝ} (hp : 1 < p) {d N : ℕ} (h : Good d N) :
    (∀ k, 0 < tier p d (X N k)) ∧ (∃ s, OrderedSum (fun k => tier p d (X N k)) s) ∧
    (Good (d + 1) N → VanishingTermRatio (fun k => tier p d (X N k))
      (fun k => tier p (d + 1) (X N k))) := by
  refine ⟨fun k => tierPos p (goodAt h k), tierConverges hp h, fun h' => ?_⟩
  have ht := (top d).comp (shiftedTop N)
  refine ((isLittleO_log_rpow_rpow_atTop p (sub_pos.mpr hp)).tendsto_div_nhds_zero.comp
    ht).congr fun k => ?_
  change log (L d (X N k)) ^ p / L d (X N k) ^ (p - 1) =
    tier p d (X N k) / tier p (d + 1) (X N k)
  have hl := goodAt h k d le_rfl
  have hw := productPos (goodAt h k)
  have hl' := goodAt h' k (d + 1) le_rfl
  unfold tier
  rw [div_div_div_cancel_left' _ _ one_ne_zero, productStep, ← step, rpow_sub_one hl.ne']
  field_simp <;> ring

abbrev SuccessiveLogPowerTiersConvergeMoreSlowly := @exercise_3_12_5_g_corrected

end
end Bruckner.ElementaryRealAnalysis.Chapter03
