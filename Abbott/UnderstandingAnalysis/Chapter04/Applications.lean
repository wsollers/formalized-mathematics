import Abbott.UnderstandingAnalysis.Chapter04.Dirichlet
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Algebra.Module.Rat

namespace Abbott.UnderstandingAnalysis.Chapter04
open Set Filter Metric
open scoped Topology

open scoped NNReal
variable {K : ℝ≥0} {f : ℝ → ℝ}

theorem theorem_P139L010 (a b : ℝ) : max a b = (a+b+|a-b|)/2 := by
  rcases le_total a b with h|h
  · rw [max_eq_right h,abs_of_nonpos (sub_nonpos.mpr h)]; ring
  · rw [max_eq_left h,abs_of_nonneg (sub_nonneg.mpr h)]; ring
abbrev MaximumFormula := @theorem_P139L010

theorem exercise_4_3_10_a {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (g : ι → ℝ → ℝ)
    (h : ∀ i ∈ s, Continuous (g i)) : Continuous (fun x => s.sup' hs fun i => g i x) :=
  Continuous.finset_sup'_apply hs h
abbrev FiniteMaximum := @exercise_4_3_10_a

noncomputable def ramp (n : ℕ) (x : ℝ) := min 1 (((n:ℝ)+1)*|x|)

theorem exercise_4_3_10_b : (∀ n, Continuous (ramp n)) ∧
    (fun x => ⨆ n, ramp n x) = (fun x => 1 - spike 0 x) ∧
    ¬ ContinuousAt (fun x => ⨆ n, ramp n x) 0 := by
  have eq : (fun x => ⨆ n, ramp n x) = (fun x => 1 - spike 0 x) := by
    funext x
    by_cases hx : x = 0
    · simp [hx,ramp,spike]
    simp only [spike,if_neg hx,sub_zero]
    obtain ⟨n,hn⟩ := exists_nat_gt (1/|x|)
    have h := (div_lt_iff₀ (abs_pos.mpr hx)).mp hn
    have hb : ∀ i, ramp i x ≤ 1 := fun i => min_le_left _ _
    apply le_antisymm (ciSup_le hb)
    exact le_ciSup_of_le (show BddAbove (range fun i => ramp i x) from ⟨1,forall_mem_range.mpr hb⟩)
      n (le_min le_rfl (by nlinarith [abs_nonneg x]))
  refine ⟨fun n => continuous_const.min (continuous_const.mul continuous_id.abs),eq,?_⟩
  rw [eq]
  intro h
  have ht := (tendsto_const_nhds (x := (1:ℝ))).sub (exercise_4_2_6_b 0).1
  have := tendsto_nhds_unique ht (h.tendsto.mono_left nhdsWithin_le_nhds)
  norm_num [spike] at this
abbrev InfiniteMaximum := @exercise_4_3_10_b

theorem exercise_4_3_11_a (h : ContractingWith K f) : Continuous f := h.2.continuous
abbrev ContractionContinuous := @exercise_4_3_11_a

theorem exercise_4_3_11_b (h : ContractingWith K f) (x : ℝ) : CauchySeq (fun n : ℕ => f^[n] x) :=
  (h.tendsto_iterate_fixedPoint x).cauchySeq
abbrev CauchyIterates := @exercise_4_3_11_b

theorem exercise_4_3_11_c (h : ContractingWith K f) : ∃! y, f y = y :=
  ⟨_,h.fixedPoint_isFixedPt,fun _ hy => h.fixedPoint_unique hy⟩
abbrev UniqueFixedPoint := @exercise_4_3_11_c

theorem exercise_4_3_11_d (h : ContractingWith K f) (x y : ℝ) (hy : f y = y) :
    Tendsto (fun n : ℕ => f^[n] x) atTop (𝓝 y) := by
  rw [h.fixedPoint_unique hy]; exact h.tendsto_iterate_fixedPoint x
abbrev GlobalAttraction := @exercise_4_3_11_d

theorem exercise_4_3_12 {F : Set ℝ} (h : IsClosed F) (hn : F.Nonempty) :
    Continuous (fun x => infDist x F) ∧ ∀ x, infDist x F = 0 ↔ x ∈ F :=
  ⟨continuous_infDist_pt F,fun _ => (h.mem_iff_infDist_zero hn).symm⟩
abbrev DistanceToClosed := @exercise_4_3_12

theorem exercise_4_3_13_a (f : ℝ →+ ℝ) : f 0 = 0 ∧ ∀ x, f (-x) = -f x := ⟨map_zero f,map_neg f⟩
abbrev AdditiveNegation := @exercise_4_3_13_a

theorem exercise_4_3_13_b (f : ℝ →+ ℝ) : (∀ n : ℕ, f n = f 1*n) ∧ (∀ z : ℤ, f z = f 1*z) ∧
    ∀ q : ℚ, f q = f 1*q := by
  have h : ∀ q : ℚ, f q = f 1*q := fun q => by
    simpa [smul_eq_mul,mul_comm] using map_ratCast_smul f ℝ ℝ q 1
  exact ⟨fun n => by simpa using h n,fun z => by simpa using h z,h⟩
abbrev AdditiveRationals := @exercise_4_3_13_b

theorem exercise_4_3_13_c (f : ℝ →+ ℝ) (h : ContinuousAt f 0) : Continuous f ∧ ∀ x, f x = f 1*x := by
  have hc := continuous_of_continuousAt_zero f h
  refine ⟨hc,fun x => ?_⟩
  obtain ⟨u,hu,a⟩ := Chapter03.theorem_3_2_10 x
  apply tendsto_nhds_unique (hc.continuousAt.tendsto.comp a)
  refine ((tendsto_const_nhds (x := f 1)).mul a).congr fun n => ?_
  obtain ⟨q,hq⟩ := (hu n).1
  rw [Function.comp_apply,← hq,(exercise_4_3_13_b f).2.2]
abbrev ContinuousAdditiveLinear := @exercise_4_3_13_c

def discontinuities (g : ℝ → ℝ) := {x | ¬ ContinuousAt g x}

theorem exercise_4_3_14_b {U : Set ℝ} (h : IsOpen U) : ∃ g, discontinuities g = U := by
  rcases Uᶜ.eq_empty_or_nonempty with he|hn
  · refine ⟨dirichlet,?_⟩
    rw [show U = univ by simpa using congrArg (fun S : Set ℝ => Sᶜ) he]
    exact eq_univ_of_forall theorem_P124L025
  refine ⟨mix (fun x => infDist x Uᶜ) (fun _ => 0),?_⟩
  ext x
  change ¬ ContinuousAt _ _ ↔ _
  rw [mixContinuous (continuous_infDist_pt _).continuousAt continuousAt_const,
    ← h.isClosed_compl.mem_iff_infDist_zero hn,mem_compl_iff,not_not]
abbrev OpenDiscontinuities := @exercise_4_3_14_b

end Abbott.UnderstandingAnalysis.Chapter04
