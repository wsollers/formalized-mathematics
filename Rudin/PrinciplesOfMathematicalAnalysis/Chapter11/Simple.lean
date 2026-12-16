import Rudin.PrinciplesOfMathematicalAnalysis.Chapter11.Thresholds
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Function.SimpleFunc

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter11
open Filter Topology Set
noncomputable section

open MeasureTheory Set
open scoped ENNReal Function
variable {X : Type*}

def definition_11_19 (f : X → ℝ) := (range f).Finite
noncomputable abbrev SimpleReal := @definition_11_19

def definition_11_19_indicator (E : Set X) := E.indicator (fun _ => (1:ℝ))
noncomputable abbrev CharacteristicFunction := @definition_11_19_indicator

theorem definition_11_19_levels [MeasurableSpace X] {f : X → ℝ} (h : definition_11_19 f) :
    (∀ x, f x = ∑ a ∈ (show (range f).Finite from h).toFinset,
      a * definition_11_19_indicator {y | f y = a} x) ∧
    (Measurable f ↔ ∀ a, MeasurableSet {x | f x = a}) ∧
    Pairwise (Disjoint on fun a => {x | f x = a}) := by
  classical
  refine ⟨fun x => ?_,⟨fun m a => m (measurableSet_singleton a),
    fun t => (show SimpleFunc X ℝ from ⟨f,t,h⟩).measurable⟩,?_⟩
  · rw [Finset.sum_eq_single_of_mem (f x) (by simp)]
    · simp [definition_11_19_indicator]
    · intro b _ ne
      simp [definition_11_19_indicator,Ne.symm ne]
  · exact fun _ _ ne => disjoint_left.mpr fun _ ha hb => ne (Eq.trans (Eq.symm ha) hb)
noncomputable abbrev SimpleLevels := @definition_11_19_levels

def helper_dyadic (n : ℕ) (x : ℝ) :=
  (⌊min x n * (2:ℝ)^n⌋₊ : ℝ) / 2^n
noncomputable abbrev DyadicTruncation := @helper_dyadic

theorem helper_dyadic_finite (n : ℕ) (f : X → ℝ) : definition_11_19 (helper_dyadic n ∘ f) := by
  apply ((finite_Iic ⌊(n:ℝ)*2^n⌋₊).image (fun k : ℕ => (k:ℝ)/2^n)).subset
  rintro _ ⟨x,rfl⟩
  exact ⟨_,Nat.floor_mono (mul_le_mul_of_nonneg_right (min_le_right (f x) n) (by positivity)),rfl⟩
noncomputable abbrev FiniteDyadics := @helper_dyadic_finite

theorem helper_dyadic_zero (n : ℕ) {x : ℝ} (h : x ≤ 0) : helper_dyadic n x = 0 := by
  have t : min x (n:ℝ) * 2^n ≤ 0 := mul_nonpos_of_nonpos_of_nonneg
    ((min_le_left _ _).trans h) (by positivity)
  simp [helper_dyadic,Nat.floor_of_nonpos t]
noncomputable abbrev ZeroDyadic := @helper_dyadic_zero

theorem helper_dyadic_mono {x : ℝ} (h : 0 ≤ x) : Monotone fun n => helper_dyadic n x := by
  apply monotone_nat_of_le_succ
  intro n
  unfold helper_dyadic
  rw [pow_succ,div_le_div_iff₀ (by positivity) (by positivity),mul_comm ((2:ℝ)^n),
    ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [← Nat.cast_ofNat (R := ℝ) (n := 2),← Nat.cast_mul,Nat.cast_le]
  apply Nat.le_floor
  push_cast
  rw [mul_comm 2,← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((Nat.floor_le (by positivity)).trans
    (mul_le_mul_of_nonneg_right (min_le_min_left _ (by simp)) (by positivity))) (by norm_num)
noncomputable abbrev IncreasingDyadics := @helper_dyadic_mono

theorem helper_dyadic_error {x : ℝ} {n : ℕ} (h : x ≤ n) (z : 0 ≤ x) :
    dist (helper_dyadic n x) x < ((2:ℝ)^n)⁻¹ := by
  rw [Real.dist_eq,helper_dyadic,min_eq_left h,abs_of_nonpos (sub_nonpos.mpr
    ((div_le_iff₀ (by positivity)).mpr (Nat.floor_le (by positivity))))]
  rw [neg_sub,sub_lt_comm,← one_div,sub_div' (by positivity)]
  exact (div_lt_div_iff_of_pos_right (by positivity)).mpr (by linarith [Nat.lt_floor_add_one (x*2^n)])
noncomputable abbrev DyadicError := @helper_dyadic_error

def theorem_11_20_sequence (f : X → ℝ) (n : ℕ) (x : X) :=
  helper_dyadic n (f x) - helper_dyadic n (-f x)
noncomputable abbrev SignedDyadics := @theorem_11_20_sequence

theorem helper_signed_error {f : X → ℝ} {n : ℕ} {x : X} (l : |f x| ≤ n) :
    dist (f x) (theorem_11_20_sequence f n x) < ((2:ℝ)^n)⁻¹ := by
  unfold theorem_11_20_sequence
  rcases le_total 0 (f x) with z|z
  · rw [helper_dyadic_zero n (neg_nonpos.mpr z),sub_zero,dist_comm]
    exact helper_dyadic_error ((le_abs_self _).trans l) z
  · rw [helper_dyadic_zero n z,zero_sub,← dist_neg_neg,neg_neg,dist_comm]
    exact helper_dyadic_error ((neg_le_abs _).trans l) (neg_nonneg.mpr z)
noncomputable abbrev SignedDyadicError := @helper_signed_error

theorem theorem_11_20_uniform (f : X → ℝ) (b : ∃ M, ∀ x, |f x| ≤ M) :
    TendstoUniformly (theorem_11_20_sequence f) f atTop := by
  obtain ⟨M,m⟩ := b
  apply Metric.tendstoUniformly_iff.mpr
  intro ε e
  have t : Tendsto (fun n : ℕ => ((2:ℝ)^n)⁻¹) atTop (𝓝 0) := by
    simp_rw [← inv_pow]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  filter_upwards [t.eventually (gt_mem_nhds e),tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop M)] with n h l x
  exact (helper_signed_error ((m x).trans l)).trans h
noncomputable abbrev UniformSimpleApproximation := @theorem_11_20_uniform

theorem theorem_11_20 [MeasurableSpace X] (f : X → ℝ) :
    (∀ n, definition_11_19 (theorem_11_20_sequence f n)) ∧
    (∀ x, Tendsto (fun n => theorem_11_20_sequence f n x) atTop (𝓝 (f x))) ∧
    (Measurable f → ∀ n, Measurable (theorem_11_20_sequence f n)) ∧
    ((∀ x, 0 ≤ f x) → Monotone (theorem_11_20_sequence f)) := by
  refine ⟨fun n => ?_,fun x => ?_,fun h n => ?_,fun p i j e x => ?_⟩
  · have a : (range (helper_dyadic n ∘ f)).Finite := helper_dyadic_finite n f
    have b : (range (helper_dyadic n ∘ (-f))).Finite := helper_dyadic_finite n (-f)
    apply ((a.prod b).image (fun t => t.1 - t.2)).subset
    rintro _ ⟨x,rfl⟩
    exact ⟨(helper_dyadic n (f x),helper_dyadic n (-f x)),⟨mem_range_self (f := helper_dyadic n ∘ f) x,mem_range_self
      (f := helper_dyadic n ∘ (-f)) x⟩,rfl⟩
  · exact (theorem_11_20_uniform (fun _ : Unit => f x) ⟨|f x|,fun _ => le_rfl⟩).tendsto_at ()
  · unfold theorem_11_20_sequence helper_dyadic
    fun_prop
  · simp only [theorem_11_20_sequence,helper_dyadic_zero _ (neg_nonpos.mpr (p x)),sub_zero]
    exact helper_dyadic_mono (p x) e
noncomputable abbrev SimpleApproximation := @theorem_11_20

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter11
