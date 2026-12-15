import Zorich.MathematicalAnalysis1.AppendixD.Applications
import Mathlib.Topology.Algebra.Order.Floor

namespace Zorich.MathematicalAnalysis1.AppendixD
noncomputable section
open Set Finset MeasureTheory intervalIntegral
open scoped Topology

def p596_l84 (g : ℝ → ℝ) (a n : ℤ) :=
  g a / 2 + (∑ j ∈ Finset.Ioo a n, g j) + g n / 2
abbrev TrapezoidalSum := @p596_l84

theorem problem_d_7_7_a_obstruction :
    (0 : ℤ) < 1 ∧ (∀ x : ℝ, HasDerivAt (fun _ => (1 : ℝ)) 0 x) ∧
      TrapezoidalSum (fun _ => 1) 0 1 ≠ (∫ _ in (0 : ℝ)..2, (1 : ℝ)) := by
  have z : Finset.Ioo (0 : ℤ) 1 = ∅ := by ext i; simp; omega
  exact ⟨by decide, fun x => hasDerivAt_const x _, by norm_num [TrapezoidalSum,p596_l84,z]⟩
abbrev UnmatchedQuadratureEndpoints := @problem_d_7_7_a_obstruction

variable {a n : ℤ} {f : Jet} {m : ℕ}

lemma trap_left (g : ℝ → ℝ) (h : a < n) :
    TrapezoidalSum g a n = (∑ j ∈ Finset.Ico a n, g j) + (g n - g a)/2 := by
  rw [show Finset.Ico a n = insert a (Finset.Ioo a n) by
    ext j; simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_Ioo]; omega,
    sum_insert (by simp), TrapezoidalSum, p596_l84]
  ring

theorem problem_d_7_7_a_picture (g : ℝ → ℝ) (h : a < n) :
    TrapezoidalSum g a n = ∑ j ∈ Finset.Ico a n,
      (1/2 : ℝ) * ∫ t in (-1 : ℝ)..1, g j*(1-t)/2 + g (j+1)*(1+t)/2 := by
  have panelArea (j : ℤ) :
      (1/2 : ℝ) * (∫ t in (-1 : ℝ)..1, g j*(1-t)/2 + g (j+1)*(1+t)/2) =
      (g j + g (j+1))/2 := by
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
      Chapter06.exercise_6_3_9_a_2 (a := 0) (b := 1) (g j) (g (j+1))
  have e : (∑ j ∈ Finset.Ico a n, (g (j+1) - g j)) = g n - g a := by
    let N := (n-a).toNat
    have z : a+(N : ℤ) = n := by dsimp [N]; omega
    have c : (a : ℝ)+N = n := by exact_mod_cast z
    have eq := sum_cells a N (fun x => g (x+1)-g x)
    rw [z] at eq
    rw [← eq, ← c]
    simpa only [Nat.cast_succ, ← add_assoc, Nat.cast_zero, add_zero] using
      sum_range_sub (fun i : ℕ => g ((a : ℝ)+i)) N
  simp_rw [panelArea]
  rw [trap_left g h, ← e, sum_div, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring
abbrev ChordAreasGiveHalfWeights := @problem_d_7_7_a_picture

theorem p597_l39 (x : ℝ) :
    PeriodicWeight 1 x = x - ⌊x⌋ - 1/2 ∧ PeriodicWeight 1 x = Int.fract x - 1/2 := by
  simp only [PeriodicWeight,p595_l53,W,bernoulliFun_one,Nat.factorial_one,Nat.cast_one,div_one,Int.fract] <;> norm_num
abbrev SawtoothWeight := @p597_l39

theorem problem_d_7_7_b_graph (x y : ℝ) :
    y = PeriodicWeight 1 x ↔
      ∃ j : ℤ, (j : ℝ) ≤ x ∧ x < j+1 ∧ y = x-j-1/2 := by
  rw [(p597_l39 x).1]
  constructor
  · intro e; exact ⟨⌊x⌋,Int.floor_le x,Int.lt_floor_add_one x,e⟩
  rintro ⟨j,l,r,e⟩
  rwa [Int.floor_eq_iff.mpr ⟨l,r⟩]
abbrev HalfOpenSawtoothGraph := @problem_d_7_7_b_graph

theorem problem_d_7_7_b (j : ℤ) (h : Ladder f 1 j (j+1)) :
    (∫ x in (j : ℝ)..j+1, f 0 x) =
      (j+1-(j : ℝ)-1/2)*f 0 (j+1) - ((j : ℝ)-j-1/2)*f 0 j -
        (∫ x in (j : ℝ)..j+1, (x-j-1/2)*f 1 x) ∧
    (f 0 j + f 0 (j+1))/2 = (∫ x in (j : ℝ)..j+1, f 0 x) +
      ∫ x in (j : ℝ)..j+1, PeriodicWeight 1 x * f 1 x := by
  have e := translated j (by decide : 0 < 1) h
  norm_num [residue,correction,B] at e
  have eq : (∫ x in (j : ℝ)..j+1, (x-j-1/2)*f 1 x) =
      ∫ x in (j : ℝ)..j+1, PeriodicWeight 1 x * f 1 x := by
    apply integral_congr_Ioo_of_le (by linarith)
    intro x hx
    dsimp only; rw [(p597_l39 x).1, Int.floor_eq_iff.mpr ⟨hx.1.le,hx.2⟩]
  rw [eq]
  constructor <;> linarith
abbrev OneStepTrapezoidParts := @problem_d_7_7_b

theorem p597_l43 (h : a < n) (d : Ladder f 1 a n) :
    TrapezoidalSum (f 0) a n = (∫ x in (a : ℝ)..n, f 0 x) +
      ∫ x in (a : ℝ)..n, PeriodicWeight 1 x * f 1 x := by
  rw [trap_left _ h, problem_d_5_5 h.le (by decide : 0 < 1) d]
  norm_num [correction, B, residue]; ring
abbrev CompositeSawtoothError := @p597_l43

theorem problem_d_7_7_a_corrected (h : a < n) (d : Ladder f 1 a n) {ε : ℝ}
    (slow : ∀ x ∈ Set.Icc (a : ℝ) n, |f 1 x| ≤ ε) :
    |TrapezoidalSum (f 0) a n - ∫ x in (a : ℝ)..n, f 0 x| ≤ ε/2 * (n-a : ℝ) := by
  have l : (a : ℝ) ≤ n := by exact_mod_cast h.le
  rw [p597_l43 h d, add_sub_cancel_left, ← Real.norm_eq_abs,
    ← abs_of_nonneg (sub_nonneg.mpr l)]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  rw [uIoc_of_le l]
  intro x hx
  have e : |PeriodicWeight 1 x| ≤ 1/2 := by
    rw [(p597_l39 x).2, abs_le]
    constructor <;> linarith [Int.fract_nonneg x,Int.fract_lt_one x]
  rw [Real.norm_eq_abs, abs_mul, div_eq_mul_one_div, mul_comm ε]
  exact mul_le_mul e (slow x ⟨hx.1.le,hx.2⟩) (abs_nonneg _) (by norm_num)
abbrev SlowVariationTrapezoidBound := @problem_d_7_7_a_corrected

theorem p597_l59 (j : ℤ) :
    (∫ x in (j : ℝ)..j+1, PeriodicWeight 1 x) =
      (∫ x in (0 : ℝ)..1, x-1/2) ∧ (∫ x in (0 : ℝ)..1, x-1/2) = 0 := by
  constructor
  · have e := integral_comp_add_left (a := 0) (b := 1) (PeriodicWeight 1) (j : ℝ)
    rw [add_zero] at e
    rw [← e]
    apply integral_congr_Ioo_of_le zero_le_one
    intro x hx
    dsimp only; rw [(p597_l39 _).2, Int.fract_intCast_add, Int.fract_eq_self.mpr ⟨hx.1.le,hx.2⟩]
  simpa using integral_bernoulliFun_eq_zero (by decide : 1 ≠ 0)
abbrev UnitSawtoothHasZeroMean := @p597_l59

lemma weight_cont {k : ℕ} (hk : k ≠ 1) : Continuous (PeriodicWeight k) :=
  (w_cont k).continuousOn.comp_fract'' ((w_zero k).trans (w_one k hk).symm)

theorem problem_d_7_7_c_primitive (j : ℤ) {x : ℝ}
    (hx : x ∈ Set.Icc (j : ℝ) (j+1)) :
    Continuous (PeriodicWeight 2) ∧ PeriodicWeight 2 x =
      1/12 + ∫ t in (j : ℝ)..x, PeriodicWeight 1 t := by
  refine ⟨weight_cont (by decide), ?_⟩
  rcases hx.2.eq_or_lt with rfl|lt
  · rw [(p597_l59 j).1, (p597_l59 j).2]
    norm_num [PeriodicWeight,p595_l53,W,Int.fract_add_one,Nat.factorial]
  rw [cell_weight j 2 ⟨hx.1,lt⟩]
  have e : (∫ t in (j : ℝ)..x, PeriodicWeight 1 t) = W 2 (x-j) - W 2 (j-j : ℝ) := by
    have c : Continuous (fun t : ℝ => W 1 (t-j)) := (w_cont 1).comp (by fun_prop)
    calc
      _ = ∫ t in (j : ℝ)..x, W 1 (t-j) := by
        apply integral_congr_Ioo_of_le hx.1
        intro t ht; exact cell_weight j 1 ⟨ht.1.le,ht.2.trans lt⟩
      _ = _ := by
        apply integral_eq_sub_of_hasDerivAt (f := fun t : ℝ => W 2 (t-j)) _
          (c.intervalIntegrable _ _)
        intro t _
        simpa [Function.comp_def] using (w_deriv 1 (t-j)).comp t ((hasDerivAt_id' t).sub_const (j : ℝ))
  rw [e, sub_self, w_zero]; norm_num [B, Nat.factorial] <;> ring
abbrev ContinuousSecondPeriodicPrimitive := @problem_d_7_7_c_primitive

theorem problem_d_7_7_c (j : ℤ) (h : Ladder f 2 j (j+1)) :
    (∫ x in (j : ℝ)..j+1, PeriodicWeight 1 x * f 1 x) =
      (f 1 (j+1)-f 1 j)/12 - ∫ x in (j : ℝ)..j+1, PeriodicWeight 2 x * f 2 x := by
  have e := translated j (by decide : 0 < 2) h
  have u := (problem_d_7_7_b j (f := f) fun i hi => h i (by omega)).2
  norm_num [correction,B,residue,sum_range_succ,Nat.factorial] at e
  linarith
abbrev IntegrateSawtoothByParts := @problem_d_7_7_c

theorem p597_l66 (h : a < n) (d : Ladder f 2 a n) :
    TrapezoidalSum (f 0) a n = (∫ x in (a : ℝ)..n, f 0 x) +
      (f 1 n - f 1 a)/12 - ∫ x in (a : ℝ)..n, PeriodicWeight 2 x * f 2 x := by
  rw [trap_left _ h, problem_d_5_5 h.le (by decide : 0 < 2) d]
  norm_num [correction, B, residue, sum_range_succ, Nat.factorial]; ring
abbrev CompositeSecondOrderCorrection := @p597_l66

lemma weight_period (k : ℕ) : Function.Periodic (PeriodicWeight k) 1 := by
  intro y
  simp [PeriodicWeight,p595_l53,Int.fract_add_one]

lemma weight_mean {k : ℕ} (hk : 0 < k) :
    (∫ t in (0 : ℝ)..1, PeriodicWeight k t) = 0 := by
  calc
    _ = ∫ t in (0 : ℝ)..1, W k t := by
      apply integral_congr_Ioo_of_le zero_le_one
      intro t ht
      rw [PeriodicWeight,p595_l53,Int.fract_eq_self.mpr ⟨ht.1.le,ht.2⟩]
    _ = 0 := by
      simp only [W, intervalIntegral.integral_div, integral_bernoulliFun_eq_zero hk.ne',
        zero_div]

lemma weight_deriv (k : ℕ) (j : ℤ) (t : ℝ) (ht : t ∈ Set.Ioo (j : ℝ) (j+1)) :
    HasDerivAt (PeriodicWeight (k+1)) (PeriodicWeight k t) t := by
  have e : PeriodicWeight (k+1) =ᶠ[𝓝 t] fun x => W (k+1) (x-j) :=
    Filter.eventuallyEq_of_mem (Ioo_mem_nhds ht.1 ht.2)
      fun _ hx => cell_weight j (k+1) ⟨hx.1.le,hx.2⟩
  rw [cell_weight j k ⟨ht.1.le,ht.2⟩]
  apply HasDerivAt.congr_of_eventuallyEq _ e
  simpa [Function.comp_def] using (w_deriv k (t-j)).comp t ((hasDerivAt_id' t).sub_const (j : ℝ))

theorem problem_d_7_7_e {k : ℕ} (hk : 0 < k) (x : ℝ) :
    PeriodicWeight k x = 1 / (k.factorial : ℝ) * bernoulliFun k (Int.fract x) ∧
    Function.Periodic (PeriodicWeight k) 1 ∧
    (∫ t in (0 : ℝ)..1, PeriodicWeight k t) = 0 ∧
    (∀ j : ℤ, ∀ t ∈ Set.Ioo (j : ℝ) (j+1),
      HasDerivAt (PeriodicWeight (k+1)) (PeriodicWeight k t) t) ∧
    ∀ U : ℝ → ℝ, Continuous U → Function.Periodic U 1 → (∫ t in (0 : ℝ)..1, U t) = 0 →
      (∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt U (PeriodicWeight k t) t) →
      U = PeriodicWeight (k+1) := by
  refine ⟨by rw [PeriodicWeight, p595_l53, W]; ring, weight_period k, weight_mean hk,
    weight_deriv k, ?_⟩
  intro U cu pu mu du
  have cw := weight_cont (show k+1 ≠ 1 by omega)
  let g := fun t => U t - PeriodicWeight (k+1) t
  have c : Continuous g := cu.sub cw
  have eq (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : g t = g 0 := by
    have d (y : ℝ) (hy : y ∈ Set.Ioo (0 : ℝ) t) : HasDerivAt g 0 y := by
      have r : y ∈ Set.Ioo (0 : ℝ) 1 := ⟨hy.1,hy.2.trans_le ht.2⟩
      simpa [g,Pi.sub_def] using (du y r).sub (weight_deriv k 0 y (by simpa using r))
    have e := integral_eq_sub_of_hasDerivAt_of_le (f' := fun _ => (0 : ℝ)) ht.1
      c.continuousOn d (continuous_const.intervalIntegrable _ _)
    rw [intervalIntegral.integral_zero] at e
    exact sub_eq_zero.mp e.symm
  have z : g 0 = 0 := by
    calc
      _ = ∫ _ in (0 : ℝ)..1, g 0 := by simp
      _ = ∫ t in (0 : ℝ)..1, g t := by
        apply integral_congr_Ioo_of_le zero_le_one
        exact fun t ht => (eq t ⟨ht.1.le,ht.2.le⟩).symm
      _ = 0 := by
        unfold g
        rw [integral_sub (cu.intervalIntegrable _ _) (cw.intervalIntegrable _ _), mu,
          weight_mean (Nat.succ_pos k), sub_zero]
  funext y
  have e := sub_eq_zero.mp ((eq (Int.fract y)
    ⟨Int.fract_nonneg y, (Int.fract_lt_one y).le⟩).trans z)
  rwa [show Int.fract y = y - ⌊y⌋ • (1 : ℝ) by rw [Int.fract,zsmul_eq_mul,mul_one],
    pu.sub_zsmul_eq, (weight_period (k+1)).sub_zsmul_eq] at e
abbrev NormalizedPeriodicPrimitives := @problem_d_7_7_e

theorem p597_l82 (f : Jet) (hm : 0 < m) (a n : ℝ) :
    correction f m a n + (f 0 n-f 0 a)/2 =
      ∑ i ∈ range (m-1), (-1 : ℝ)^(i+2)*PeriodicWeight (i+2) 0 *
        (f (i+1) n-f (i+1) a) := by
  obtain _|m := m
  · omega
  rw [Nat.add_sub_cancel, correction, sum_range_succ']
  have e : B 1 = -1/2 := by norm_num [B]
  rw [zero_add,e,add_assoc,show -1/2*(f 0 n-f 0 a)+(f 0 n-f 0 a)/2 = 0 by ring, add_zero]
  refine sum_congr rfl fun i _ => ?_
  rw [PeriodicWeight,p595_l53,Int.fract_zero,w_zero,signB (by omega : 1 < i+2)]
abbrev MatchPeriodicAndBernoulliCorrections := @p597_l82

theorem problem_d_7_7_d (h : a < n) (hm : 0 < m) (d : Ladder f m a n) :
    TrapezoidalSum (f 0) a n = (∫ x in (a : ℝ)..n, f 0 x) +
      (∑ i ∈ range (m-1), (-1 : ℝ)^(i+2)*PeriodicWeight (i+2) 0 *
        (f (i+1) n-f (i+1) a)) + residue f m a n := by
  rw [← p597_l82 f hm, trap_left _ h, problem_d_5_5 h.le hm d]; ring
abbrev PeriodicTrapezoidExpansion := @problem_d_7_7_d

end
end Zorich.MathematicalAnalysis1.AppendixD
