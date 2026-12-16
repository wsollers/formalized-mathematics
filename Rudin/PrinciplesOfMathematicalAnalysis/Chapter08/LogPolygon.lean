import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter08
open Filter Topology Set
noncomputable section
open Real MeasureTheory

def exercise_8_20_chord (x : ℝ) :=
  let m : ℝ := ⌊x⌋₊
  (m+1-x)*log m+(x-m)*log (m+1)
noncomputable abbrev LogChord := @exercise_8_20_chord

def exercise_8_20_tangent (x : ℝ) :=
  let m : ℝ := ⌊x+1/2⌋₊
  x/m-1+log m
noncomputable abbrev LogTangent := @exercise_8_20_tangent

theorem exercise_8_20_bounds {x : ℝ} (h : 1 ≤ x) :
    LogChord x ≤ log x ∧ log x ≤ LogTangent x := by
  have X : 0 < x := zero_lt_one.trans_le h
  constructor
  · let m : ℝ := ⌊x⌋₊
    have M : 0 < m := by unfold m; apply Nat.cast_pos.mpr; exact (Nat.one_le_floor_iff x).mpr h
    have A : 0 ≤ m+1-x := sub_nonneg.mpr (Nat.lt_floor_add_one x).le
    have B : 0 ≤ x-m := sub_nonneg.mpr (Nat.floor_le X.le)
    have C := strictConcaveOn_log_Ioi.concaveOn.2 (show m ∈ Ioi 0 from M)
      (show m+1 ∈ Ioi 0 from by exact add_pos M one_pos) A B (by ring)
    simp only [smul_eq_mul,show (m+1-x)*m+(x-m)*(m+1) = x by ring] at C
    exact C
  · let m : ℝ := ⌊x+1/2⌋₊
    have M : 0 < m := by unfold m; apply Nat.cast_pos.mpr; exact (Nat.one_le_floor_iff (x+1/2)).mpr (by linarith)
    have C := log_le_sub_one_of_pos (div_pos X M)
    rw [log_div X.ne' M.ne'] at C
    exact sub_le_iff_le_add.mp C
noncomputable abbrev LogPolygonBounds := @exercise_8_20_bounds

theorem helper_affine_cell {f : ℝ → ℝ} {a b u v : ℝ} (h : a ≤ b)
    (H : ∀ x ∈ Ioo a b, f x = u*x+v) :
    IntervalIntegrable f volume a b ∧
      (∫ x in a..b, f x) = u*((b^2-a^2)/2)+(b-a)*v := by
  have C : Continuous (fun x => u*x) := by fun_prop
  constructor
  · apply (show Continuous (fun x => u*x+v) by fun_prop).intervalIntegrable a b |>.congr_uIoo
    rw [uIoo_of_le h]
    exact fun x hx => (H x hx).symm
  · rw [intervalIntegral.integral_congr_Ioo_of_le h (g := fun x => u*x+v) (fun x hx => H x hx),
      intervalIntegral.integral_add (C.intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_const_mul,integral_id,intervalIntegral.integral_const,smul_eq_mul]
noncomputable abbrev AffineCellIntegral := @helper_affine_cell

theorem helper_log_cells (n : ℕ) (h : 1 ≤ n) :
    IntervalIntegrable LogChord volume n (n+1) ∧
    (∫ x in (n:ℝ)..n+1, LogChord x) = (log n+log (n+1))/2 ∧
    IntervalIntegrable LogTangent volume n (n+1) ∧
    (∫ x in (n:ℝ)..n+1, LogTangent x) =
      (log n+log (n+1))/2 + 1/(8*n) - 1/(8*(n+1)) := by
  have N : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have F := helper_affine_cell (f := LogChord)
    (u := log (n+1)-log n) (v := (n+1)*log n-n*log (n+1))
    (show (n:ℝ) ≤ n+1 by linarith) (by
      intro x hx
      have E := (Nat.floor_eq_iff (N.trans hx.1).le).mpr ⟨hx.1.le,hx.2⟩
      simp only [LogChord,exercise_8_20_chord,E]
      ring)
  have A := helper_affine_cell (f := LogTangent) (u := (n:ℝ)⁻¹) (v := log n-1)
    (show (n:ℝ) ≤ n+1/2 by linarith) (by
      intro x hx
      have E : ⌊x+1/2⌋₊ = n := (Nat.floor_eq_iff (by linarith [hx.1])).mpr
        ⟨by linarith [hx.1],by linarith [hx.2]⟩
      simp only [LogTangent,exercise_8_20_tangent,E]
      ring)
  have B := helper_affine_cell (f := LogTangent) (u := ((n:ℝ)+1)⁻¹) (v := log (n+1)-1)
    (show (n:ℝ)+1/2 ≤ n+1 by linarith) (by
      intro x hx
      have E : ⌊x+1/2⌋₊ = n+1 := (Nat.floor_eq_iff (by linarith [hx.1])).mpr
        ⟨by push_cast;linarith [hx.1],by push_cast;linarith [hx.2]⟩
      simp only [LogTangent,exercise_8_20_tangent,E,Nat.cast_succ]
      ring)
  refine ⟨F.1, F.2.trans (by ring), A.1.trans B.1, ?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals A.1 B.1,A.2,B.2]
  field_simp
  ring
noncomputable abbrev UnitLogIntegrals := @helper_log_cells

theorem exercise_8_20_integrals {n : ℕ} (h : 1 ≤ n) :
    IntervalIntegrable LogChord volume 1 n ∧
    (∫ x in (1:ℝ)..n, LogChord x) = log n.factorial - log n / 2 ∧
    IntervalIntegrable LogTangent volume 1 n ∧
    (∫ x in (1:ℝ)..n, LogTangent x) =
      log n.factorial - log n / 2 + 1/8 - 1/(8*n) := by
  induction n,h using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    obtain ⟨A,U,B,V⟩ := ih
    obtain ⟨E,J,F,K⟩ := helper_log_cells n hn
    rw [Nat.cast_succ,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,
      log_mul (by positivity) (by positivity)]
    exact ⟨A.trans E,by rw [← intervalIntegral.integral_add_adjacent_intervals A E,U,J]; ring,
      B.trans F,by rw [← intervalIntegral.integral_add_adjacent_intervals B F,V,K];ring⟩
noncomputable abbrev LogPolygonIntegrals := @exercise_8_20_integrals

theorem exercise_8_20_log {n : ℕ} (h : 2 ≤ n) :
    7/8 < log n.factorial - (n+1/2)*log n + (n:ℝ) ∧
    log n.factorial - (n+1/2)*log n + (n:ℝ) < 1 := by
  have N : (2:ℝ) ≤ n := by exact_mod_cast h
  have P : (1:ℝ) ≤ n := by linarith
  obtain ⟨A,U,B,V⟩ := exercise_8_20_integrals (show 1 ≤ n by omega)
  have I : IntervalIntegrable log volume 1 (n:ℝ) :=
    (continuousOn_log.mono (by
      rw [uIcc_of_le P]
      intro x hx; exact ne_of_gt (zero_lt_one.trans_le hx.1))).intervalIntegrable
  constructor
  · have H := intervalIntegral.integral_mono_on P I B (fun x hx => (exercise_8_20_bounds hx.1).2)
    rw [integral_log,V,log_one] at H
    linarith [show 0 < 1/(8*(n:ℝ)) by positivity]
  · obtain ⟨C,W,_,_⟩ := exercise_8_20_integrals (show 1 ≤ 2 by decide)
    norm_num [Nat.factorial] at C W
    have J : IntervalIntegrable log volume 1 2 :=
      (continuousOn_log.mono (by
        rw [uIcc_of_le (by norm_num : (1:ℝ) ≤ 2)]
        intro x hx;exact ne_of_gt (zero_lt_one.trans_le hx.1))).intervalIntegrable
    have H := intervalIntegral.integral_mono_on N (C.symm.trans A) (J.symm.trans I)
      (fun x hx => (exercise_8_20_bounds (by linarith [hx.1])).1)
    have E := intervalIntegral.integral_add_adjacent_intervals C (C.symm.trans A)
    rw [U,W] at E
    rw [integral_log] at H
    linarith [log_two_gt_d9]
noncomputable abbrev ElementaryStirlingLog := @exercise_8_20_log

theorem exercise_8_20 {n : ℕ} (h : 2 ≤ n) :
    exp (7/8) < (n.factorial:ℝ)/((n/exp 1)^n * √n) ∧
    (n.factorial:ℝ)/((n/exp 1)^n * √n) < exp 1 := by
  have N : 0 < n := by omega
  have E : log ((n.factorial:ℝ)/((n/exp 1)^n * √n)) =
      log n.factorial - (n+1/2)*log n + (n:ℝ) := by
    rw [log_div (by positivity) (by positivity),log_mul (by positivity) (by positivity),
      log_sqrt (by positivity),Real.log_pow,log_div (by positivity) (by positivity),log_exp]
    ring
  rw [← log_lt_log_iff (exp_pos _) (by positivity),← log_lt_log_iff (by positivity) (exp_pos _),
    log_exp,log_exp,E]
  exact exercise_8_20_log h
noncomputable abbrev ElementaryStirling := @exercise_8_20

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter08
