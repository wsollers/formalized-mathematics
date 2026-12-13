import Abbott.UnderstandingAnalysis.Chapter07.Properties
import Mathlib.Data.Nat.Pairing

namespace Abbott.UnderstandingAnalysis.Chapter07
open Set Filter MeasureTheory
open scoped Topology
open Bruckner.ElementaryRealAnalysis.Chapter04 Bruckner.ElementaryRealAnalysis.Chapter08

variable {a b c d x y ε M : ℝ} {f g F G : ℝ → ℝ} {n m : ℕ} {p q t : ℕ → ℝ}

theorem boxRI {s : Set ℝ} (h : (frontier s).Countable) (w : ℝ) :
    RiemannIntegrable (s.indicator (fun _ => w)) 0 1 := by
  apply corollary_8_19 zero_lt_one
  · refine ⟨|w|,fun z _ => ?_⟩
    by_cases hz : z ∈ s <;> simp [hz]
  · apply h.mono
    intro z hz
    by_contra k
    exact hz.2 ((continuous_const.continuousOn.continuousAt_indicator k).continuousWithinAt)
theorem boxArea {s : Set ℝ} (h : MeasurableSet s) (k : s ⊆ Ioc (0:ℝ) 1) (w : ℝ) :
    (∫ z in (0:ℝ)..1, s.indicator (fun _ => w) z) = volume.real s * w := by
  rw [intervalIntegral.integral_of_le zero_le_one,setIntegral_indicator h,inter_eq_self_of_subset_right k,
    setIntegral_const,smul_eq_mul]
noncomputable def width (n : ℕ) : ℝ := 1/((n:ℝ)+1)
theorem widthLimits : Tendsto width atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
theorem widthBounds (i : ℕ) : width i ∈ Ioc (0:ℝ) 1 :=
  ⟨by unfold width; positivity, by unfold width; exact div_le_self zero_le_one (by simp)⟩
noncomputable def pulse (w : ℕ → ℝ) (i : ℕ) :=
  (Ioo (0:ℝ) (width i)).indicator (fun _ => w i)
theorem pulses (w : ℕ → ℝ) :
    (∀ i, HasRiemannIntegral (pulse w i) 0 1 (width i * w i)) ∧
    ∀ z, Tendsto (fun i => pulse w i z) atTop (𝓝 0) := by
  constructor
  · intro i
    have h := widthBounds i
    apply (riemannIntegral_iff (boxRI (s := Ioo 0 (width i))
      (by rw [frontier_Ioo h.1]; simp) _)).mpr
    rw [boxArea measurableSet_Ioo (fun z hz => ⟨hz.1,hz.2.le.trans h.2⟩),Real.volume_real_Ioo,
      sub_zero,max_eq_left h.1.le]
  · intro z
    apply tendsto_const_nhds.congr'
    by_cases hz : 0 < z
    · filter_upwards [widthLimits.eventually (gt_mem_nhds hz)] with i hi
      exact (indicator_of_notMem (fun h : z ∈ Ioo 0 (width i) => hi.not_gt h.2) _).symm
    · filter_upwards with i
      exact (indicator_of_notMem (fun h : z ∈ Ioo 0 (width i) => hz h.1) _).symm

theorem theorem_P240L044 : (∀ i, HasRiemannIntegral (pulse (fun n => n+1) i) 0 1 1) ∧
    ∀ z, Tendsto (fun i => pulse (fun n => n+1) i z) atTop (𝓝 0) := by
  refine ⟨fun i => ?_,(pulses _).2⟩
  convert (pulses (fun n => n+1)).1 i using 1
  unfold width; field_simp
abbrev UnitAreaPulses := @theorem_P240L044

theorem exercise_7_4_7_a : ∃ u : ℕ → ℝ → ℝ, (∀ i, RiemannIntegrable (u i) 0 1) ∧
    (∀ z, Tendsto (fun i => u i z) atTop (𝓝 0)) ∧
    Tendsto (fun i => ∫ z in (0:ℝ)..1, u i z) atTop atTop := by
  let w : ℕ → ℝ := fun n => ((n:ℝ)+1)^2
  refine ⟨pulse w,fun i => ⟨_,(pulses w).1 i⟩,(pulses w).2,?_⟩
  have u : Tendsto (fun i : ℕ => (i:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun i => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  apply u.congr
  intro i
  rw [← (theorem_8_17_value ((pulses w).1 i)).2]
  unfold w width; field_simp
abbrev DivergingPulseAreas := @exercise_7_4_7_a

noncomputable def tile (n k : ℕ) := Icc ((k:ℝ)/((n:ℝ)+1)) (((k:ℝ)+1)/((n:ℝ)+1))
noncomputable def sweep (i : ℕ) : ℝ → ℝ :=
  let (n,k) := Nat.unpair i
  if k ≤ n then (tile n k).indicator (fun _ => 1) else fun _ => 0
theorem tileFacts (n k : ℕ) :
    RiemannIntegrable (sweep (Nat.pair n k)) 0 1 ∧
    ∀ z, 0 ≤ sweep (Nat.pair n k) z := by
  simp only [sweep,Nat.unpair_pair]
  split
  · refine ⟨boxRI ?_ _,fun z => indicator_nonneg (fun _ _ => zero_le_one) _⟩
    unfold tile
    rw [frontier_Icc (div_le_div_of_nonneg_right (by linarith) (by positivity))]
    simp
  · exact ⟨theorem_7_2_9 zero_lt_one continuousOn_const,fun _ => le_rfl⟩

theorem exercise_7_4_7_b : (∀ i, RiemannIntegrable (sweep i) 0 1 ∧ ∀ z, 0 ≤ sweep i z) ∧
    Tendsto (fun i => ∫ z in (0:ℝ)..1, sweep i z) atTop (𝓝 0) ∧
    ∀ z ∈ Icc (0:ℝ) 1, ¬ Tendsto (fun i => sweep i z) atTop (𝓝 0) := by
  have h (i : ℕ) := tileFacts (Nat.unpair i).1 (Nat.unpair i).2
  simp only [Nat.pair_unpair] at h
  refine ⟨h,?_,?_⟩
  · refine tendsto_order.mpr ⟨fun r hr => Eventually.of_forall fun i =>
      hr.trans_le (intervalIntegral.integral_nonneg zero_le_one fun z _ => (h i).2 z),?_⟩
    intro r hr
    obtain ⟨N,hN⟩ := eventually_atTop.1 (widthLimits.eventually (gt_mem_nhds hr))
    filter_upwards [eventually_ge_atTop ((N+1)^2)] with i hi
    obtain ⟨⟨n,k⟩,rfl⟩ := Nat.pairEquiv.surjective i
    change (N+1)^2 ≤ Nat.pair n k at hi
    change (∫ z in (0:ℝ)..1, sweep (Nat.pair n k) z) < r
    simp only [sweep,Nat.unpair_pair]
    split
    · rename_i hk
      have hn := hi.trans_lt (Nat.pair_lt_max_add_one_sq n k)
      rw [max_eq_left hk] at hn
      have hn' : N ≤ n := by nlinarith
      unfold tile
      rw [intervalIntegral.integral_of_le zero_le_one,setIntegral_indicator measurableSet_Icc,
        setIntegral_const,smul_eq_mul,mul_one]
      apply lt_of_le_of_lt (measureReal_mono inter_subset_right (measure_Icc_lt_top.ne))
      rw [Real.volume_real_Icc,max_eq_left (sub_nonneg.mpr (div_le_div_of_nonneg_right (by linarith) (by positivity)))]
      convert hN n hn' using 1
      unfold width; ring
    · simpa using hr
  · intro z hz t
    obtain ⟨N,hN⟩ := eventually_atTop.1 (t.eventually (gt_mem_nhds zero_lt_one))
    let k := min ⌊z*(N+1 : ℝ)⌋₊ N
    have hk : k ≤ N := min_le_right _ _
    have hz' : z ∈ tile N k := by
      have l := Nat.floor_le (show 0 ≤ z*(N+1 : ℝ) by exact mul_nonneg hz.1 (by positivity))
      have u := Nat.lt_floor_add_one (z*(N+1 : ℝ))
      unfold tile k
      rw [mem_Icc,div_le_iff₀ (by positivity),le_div_iff₀ (by positivity),Nat.cast_min]
      refine ⟨(min_le_left _ _).trans l,?_⟩
      rw [← min_add_add_right]
      exact le_min u.le (by simpa using mul_le_mul_of_nonneg_right hz.2 (show 0 ≤ (N+1:ℝ) by positivity))
    have w := hN _ (Nat.left_le_pair N k)
    simp [sweep,hk,hz'] at w
abbrev SweepingIntervals := @exercise_7_4_7_b

end Abbott.UnderstandingAnalysis.Chapter07
