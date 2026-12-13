import Abbott.UnderstandingAnalysis.Chapter05.Derivative
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Topology.MetricSpace.HausdorffDistance

namespace Abbott.UnderstandingAnalysis.Chapter05
open Set Filter Metric
open scoped Topology

noncomputable def tent (x : ℝ) := infDist x (range fun k : ℤ => 2*(k:ℝ))
theorem tentCell (k : ℤ) {x : ℝ} (hx : |x-2*k| ≤ 1) : tent x = |x-2*k| := by
  unfold tent
  rw [← Real.dist_eq]
  apply le_antisymm (infDist_le_dist_of_mem (mem_range_self k))
  refine (le_infDist (range_nonempty _)).mpr ?_
  rintro _ ⟨j,rfl⟩
  rw [Real.dist_eq,Real.dist_eq]
  rcases lt_trichotomy j k with e|rfl|e
  · have h : (j:ℝ)+1 ≤ k := by exact_mod_cast e
    linarith [(abs_le.mp hx).1,le_abs_self (x-2*j)]
  · exact le_rfl
  · have h : (k:ℝ)+1 ≤ j := by exact_mod_cast e
    linarith [(abs_le.mp hx).2,neg_le_abs (x-2*j)]
theorem tentIndex (x : ℝ) : ∃ k : ℤ, |x-2*k| ≤ 1 := by
  refine ⟨⌊(x+1)/2⌋,?_⟩
  rw [abs_le]; constructor <;> linarith [Int.floor_le ((x+1)/2),Int.lt_floor_add_one ((x+1)/2)]

theorem theorem_P174L034 : Continuous tent ∧ (∀ x : ℝ, |x| ≤ 1 → tent x = |x|) ∧
    ∀ (x : ℝ) (k : ℤ), tent (x+2*k) = tent x := by
  refine ⟨continuous_infDist_pt _,fun x hx => by simpa using tentCell 0 (x := x) (by simpa),?_⟩
  intro x k
  obtain ⟨j,hj⟩ := tentIndex x
  have e : x+2*k-2*((↑(j+k) : ℤ) : ℝ) = x-2*j := by push_cast; ring
  rw [tentCell (j+k) (by rw [e]; exact hj),e,tentCell j hj]
abbrev PeriodicTent := @theorem_P174L034

theorem tentBounds (x : ℝ) : 0 ≤ tent x ∧ tent x ≤ 1 := by
  obtain ⟨k,h⟩ := tentIndex x
  rw [tentCell k h]; exact ⟨abs_nonneg _,h⟩
theorem tentRamp {x : ℝ} (hx : 0 ≤ x) (hy : x ≤ 1) : tent x = x := by
  rw [theorem_P174L034.2.1 _ (by rwa [abs_of_nonneg hx]),abs_of_nonneg hx]
theorem tentFall {x : ℝ} (hx : 1 ≤ x) (hy : x ≤ 2) : tent x = 2-x := by
  rw [tentCell 1 (by rw [abs_le]; push_cast; constructor <;> linarith)]
  push_cast; rw [abs_of_nonpos (by linarith)]; ring
theorem intCases (k : ℤ) : ∃ j : ℤ, k = 2*j ∨ k = 2*j+1 := ⟨k/2,by omega⟩
theorem tentLine (k : ℤ) : ∃ u v : ℝ, ∀ x ∈ Icc (k:ℝ) (k+1), tent x = u*x+v := by
  obtain ⟨j,rfl|rfl⟩ := intCases k
  · refine ⟨1,-2*j,fun x hx => ?_⟩
    push_cast at hx
    rw [tentCell j (by rw [abs_le]; constructor <;> linarith [hx.1,hx.2]),
      abs_of_nonneg (by linarith [hx.1])]; ring
  · refine ⟨-1,2*(j+1),fun x hx => ?_⟩
    push_cast at hx
    rw [tentCell (j+1) (by rw [abs_le]; push_cast; constructor <;> linarith [hx.1,hx.2])]
    push_cast; rw [abs_of_nonpos (by linarith [hx.2])]; ring
noncomputable def wave (b r x : ℝ) := ∑' n : ℕ, r^n * tent (b^n*x)
noncomputable def takagi := wave 2 (1/2)
variable {b r : ℝ}
theorem waveBound (b x : ℝ) (hr : 0 ≤ r) (n : ℕ) : ‖r^n * tent (b^n*x)‖ ≤ r^n := by
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (by positivity) (tentBounds _).1)]
  exact mul_le_of_le_one_right (by positivity) (tentBounds _).2
theorem waveSum (b x : ℝ) (hr : 0 ≤ r) (hs : r < 1) :
    Summable (fun n : ℕ => r^n * tent (b^n*x)) :=
  .of_norm_bounded (summable_geometric_of_lt_one hr hs) (waveBound b x hr)
theorem waveStep (b x : ℝ) (hr : 0 ≤ r) (hs : r < 1) :
    wave b r x = tent x + r * wave b r (b*x) := by
  unfold wave
  rw [(waveSum b x hr hs).tsum_eq_zero_add,← tsum_mul_left]
  simp only [pow_zero,one_mul,pow_succ,mul_assoc]
  congr 1
  apply tsum_congr; intro n; ring
theorem waveContinuous (b : ℝ) (hr : 0 ≤ r) (hs : r < 1) : Continuous (wave b r) :=
  continuous_tsum (f := fun n x => r^n * tent (b^n*x))
    (fun _ => continuous_const.mul (theorem_P174L034.1.comp (continuous_const.mul continuous_id)))
    (summable_geometric_of_lt_one hr hs) (fun n x => waveBound b x hr n)
theorem wavePeriod (b : ℕ) (r x : ℝ) (j : ℤ) : wave b r (x+2*j) = wave b r x := by
  apply tsum_congr
  intro n
  rw [show (b:ℝ)^n*(x+2*j) = (b:ℝ)^n*x + 2*((((b:ℤ)^n*j):ℤ):ℝ) by push_cast; ring,
    theorem_P174L034.2.2]
theorem waveZero (b r : ℝ) : wave b r 0 = 0 := by
  simp [wave,tentRamp le_rfl zero_le_one]

theorem exercise_5_4_1 (n : ℕ) (x : ℝ) : (1/2:ℝ)^n * tent (2^n*x) ∈ Icc 0 ((1/2:ℝ)^n) ∧
    tent (2^n*(x+2/2^n)) = tent (2^n*x) ∧ tent (2^n*(1/2^n)) = 1 := by
  refine ⟨⟨mul_nonneg (by positivity) (tentBounds _).1,
    mul_le_of_le_one_right (by positivity) (tentBounds _).2⟩,?_,?_⟩
  · rw [show (2:ℝ)^n*(x+2/2^n) = 2^n*x+2 by field_simp]
    simpa using theorem_P174L034.2.2 (2^n*x) 1
  · rw [mul_one_div_cancel (by positivity),tentRamp zero_le_one le_rfl]
abbrev ShrinkingTeeth := @exercise_5_4_1

theorem exercise_5_4_2 (x : ℝ) : Summable (fun n : ℕ => (1/2:ℝ)^n * tent (2^n*x)) :=
  waveSum _ _ (by norm_num) (by norm_num)
abbrev SawtoothConvergence := @exercise_5_4_2

theorem exercise_5_4_3 (m : ℕ) : Continuous (fun x => ∑ n ∈ Finset.range (m+1), (1/2:ℝ)^n * tent (2^n*x)) :=
  continuous_finsetSum _ fun _ _ =>
    continuous_const.mul (theorem_P174L034.1.comp (continuous_const.mul continuous_id))
abbrev PartialContinuity := @exercise_5_4_3

theorem theorem_P174L064 : Continuous takagi := waveContinuous _ (by norm_num) (by norm_num)
abbrev ContinuousSawtoothSeries := @theorem_P174L064

end Abbott.UnderstandingAnalysis.Chapter05
