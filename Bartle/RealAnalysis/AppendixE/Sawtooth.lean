import Bartle.RealAnalysis.Chapter09.FunctionSeries
import Mathlib.Algebra.Order.Round
import Mathlib.Topology.MetricSpace.HausdorffDistance

namespace Bartle.RealAnalysis.AppendixE
noncomputable section
open Set Chapter09

abbrev p366_l20 (x : ℝ) := Metric.infDist x (range ((↑) : ℤ → ℝ))

theorem p366_l20_inf (x : ℝ) :
    p366_l20 x = sInf (range fun j : ℤ => |x - j|) ∧
    p366_l20 x = |x - round x| := by
  have I : IsGLB (range fun j : ℤ => |x - j|) (p366_l20 x) := by
    simpa only [← range_comp', Real.dist_eq, p366_l20] using
      Metric.isGLB_infDist (x := x) (range_nonempty ((↑) : ℤ → ℝ))
  have L : IsLeast (range fun j : ℤ => |x - j|) |x - round x| := by
    refine ⟨⟨round x, rfl⟩, ?_⟩
    rintro _ ⟨j, rfl⟩
    exact round_le x j
  exact ⟨(I.csInf_eq (range_nonempty _)).symm, I.unique L.isGLB⟩

theorem nearInteger (j : ℤ) {x : ℝ} (l : (j : ℝ) - 1/2 ≤ x) (u : x ≤ j + 1/2) :
    p366_l20 x = |x - j| := by
  rw [(p366_l20_inf x).2]
  rcases u.eq_or_lt with e | e
  · have h : round x = j + 1 := round_eq_iff.mpr (by
      rw [mem_Ico, Int.cast_add, Int.cast_one]
      constructor <;> linarith)
    rw [h, Int.cast_add, Int.cast_one, abs_of_neg (by linarith), abs_of_pos (by linarith)]
    linarith
  rw [round_eq_iff.mpr (show x ∈ Ico ((j : ℝ) - 1/2) (j + 1/2) from ⟨l, e⟩)]

abbrev halfCell (k : ℤ) := Icc ((k : ℝ)/2) ((k+1 : ℝ)/2)

theorem p366_l21 : Continuous p366_l20 ∧ ∀ k : ℤ, ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
    ∀ u ∈ halfCell k, ∀ v ∈ halfCell k, p366_l20 v - p366_l20 u = s * (v-u) := by
  refine ⟨Metric.continuous_infDist_pt _, fun k => ?_⟩
  obtain ⟨j, h⟩ : ∃ j : ℤ, k = 2*j ∨ k = 2*j + 1 := ⟨k/2, by omega⟩
  rcases h with rfl | rfl
  · have up (x : ℝ) (i : x ∈ halfCell (2*j)) : p366_l20 x = x - j := by
      rw [halfCell, mem_Icc] at i
      push_cast at i
      rw [nearInteger j (x := x) (by linarith [i.1]) (by linarith [i.2]),
        abs_of_nonneg (by linarith [i.1])]
    refine ⟨1, Or.inl rfl, fun u hu v hv => ?_⟩
    rw [up u hu, up v hv]; ring
  · have down (x : ℝ) (i : x ∈ halfCell (2*j+1)) : p366_l20 x = (j : ℝ) + 1 - x := by
      rw [halfCell, mem_Icc] at i
      push_cast at i
      rw [nearInteger (j+1) (x := x) (by push_cast; linarith [i.1]) (by push_cast; linarith [i.2]),
        Int.cast_add, Int.cast_one, abs_of_nonpos (by linarith [i.2])]
      ring
    refine ⟨-1, Or.inr rfl, fun u hu v hv => ?_⟩
    rw [down u hu, down v hv]; ring

def p366_l22 (m : ℕ) (x : ℝ) := p366_l20 (4^m * x) / 4^m

abbrev toothCell (m : ℕ) (k : ℤ) := (fun x : ℝ => 4^m * x) ⁻¹' halfCell k

theorem p366_l23 (m : ℕ) : Continuous (p366_l22 m) ∧
    (∀ k : ℤ, ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ u ∈ toothCell m k, ∀ v ∈ toothCell m k,
      p366_l22 m v - p366_l22 m u = s * (v-u)) ∧
    ∀ x, p366_l22 m x ∈ Icc (0 : ℝ) (1 / (2 * 4^m)) := by
  have C : Continuous (fun x : ℝ => 4^m * x) := continuous_const.mul continuous_id
  refine ⟨(p366_l21.1.comp C).div_const (4^m), ?_, ?_⟩
  · intro k
    obtain ⟨s, hs, h⟩ := p366_l21.2 k
    refine ⟨s, hs, fun u hu v hv => ?_⟩
    unfold p366_l22
    rw [← sub_div, h (4^m*u) hu (4^m*v) hv]
    field_simp <;> ring
  intro x
  unfold p366_l22
  rw [(p366_l20_inf _).2, ← div_div]
  exact ⟨by positivity, div_le_div_of_nonneg_right (abs_sub_round _) (by positivity)⟩

theorem toothProfile (m : ℕ) (j : ℤ) (t : ℝ) (i : t ∈ Icc (0 : ℝ) 1) :
    p366_l22 m ((j + t) / 4^m) = min t (1-t) / 4^m := by
  obtain ⟨l, u⟩ := i
  rw [p366_l22, mul_div_cancel₀ _ (by positivity)]
  rcases le_total t (1/2) with e | e
  · rw [nearInteger j (x := j+t) (by linarith) (by linarith), min_eq_left (by linarith),
      abs_of_nonneg (by linarith)]
    ring
  · rw [nearInteger (j+1) (x := j+t) (by push_cast; linarith) (by push_cast; linarith),
      Int.cast_add, Int.cast_one, min_eq_right (by linarith), abs_of_nonpos (by linarith)]
    ring

theorem figure_e_1 : p366_l22 0 = p366_l20 ∧ ∀ j : ℤ, ∀ t ∈ Icc (0 : ℝ) 1,
    p366_l22 0 (j+t) = min t (1-t) ∧
    p366_l22 1 ((j+t)/4) = min t (1-t)/4 ∧
    p366_l22 2 ((j+t)/16) = min t (1-t)/16 := by
  refine ⟨by ext; simp [p366_l22], fun j t i => ?_⟩
  exact ⟨by simpa using toothProfile 0 j t i, by simpa using toothProfile 1 j t i,
    by simpa only [show (4 : ℝ)^2 = 16 by norm_num] using toothProfile 2 j t i⟩

def p366_l46 (x : ℝ) := ∑' m, p366_l22 m x

-- Shift both sequences, not just the functions, when applying the one-based test.
theorem majorized {F : ℕ → ℝ → ℝ} {M : ℕ → ℝ} (s : Summable M)
    (c : ∀ n, Continuous (F n)) (b : ∀ n x, F n x ∈ Icc (0 : ℝ) (M n)) :
    (∀ x, Summable fun n => F n x) ∧
      USum (zeroFamily F) (fun x => ∑' n, F n x) univ ∧ Continuous (fun x => ∑' n, F n x) := by
  have S (x : ℝ) : Summable fun n => F n x :=
    Summable.of_nonneg_of_le (fun n => (b n x).1) (fun n => (b n x).2) s
  have P : Chapter03.ordered (pad M) := theorem_9_1_2
    (absTerms.mpr (by rw [terms_pad]; exact s))
  obtain ⟨f, u⟩ := theorem_9_4_6 (F := zeroFamily F) (D := univ) (M := pad M)
    (fun n _ x _ => by
      change |F (n-1) x| ≤ M (n-1)
      rw [abs_of_nonneg (b _ _).1]
      exact (b _ _).2) P
  have e : f = fun x => ∑' n, F n x := by
    funext x
    have h := TendstoUniformlyOn.tendsto_at u (mem_univ x)
    simp only [zeroPref] at h
    exact tendsto_nhds_unique h (S x).hasSum.tendsto_sum_nat
  rw [e] at u
  exact ⟨S, u, continuousOn_univ.mp (theorem_9_4_2 (F := zeroFamily F)
    (fun n _ => (c (n-1)).continuousOn) u)⟩

theorem p366_l47 : (∀ x, Summable fun m => p366_l22 m x) ∧
    USum (zeroFamily p366_l22) p366_l46 univ ∧ Continuous p366_l46 := by
  have s : Summable fun m : ℕ => 1 / (2 * (4 : ℝ)^m) := by
    simp only [one_div, mul_inv, ← inv_pow]
    exact (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 4⁻¹) (by norm_num)).mul_left _
  exact majorized (F := p366_l22) s (fun m => (p366_l23 m).1) (fun m => (p366_l23 m).2.2)

abbrev DistanceToIntegerLattice := @p366_l20
abbrev NearestIntegerRealizesInfimum := @p366_l20_inf
abbrev HalfCellSawtoothSlopes := @p366_l21
abbrev QuarterScaleTooth := @p366_l22
abbrev ScaledToothSlopesAndEnvelope := @p366_l23
abbrev FirstThreeTentGraphs := @figure_e_1
abbrev VanDerWaerdenSum := @p366_l46
abbrev UniformSawtoothSeries := @p366_l47

end
end Bartle.RealAnalysis.AppendixE
