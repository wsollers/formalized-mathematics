import Tao.Analysis1.Chapter11.Oscillation
import Tao.Analysis2.Chapter03.UniformIntegration
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Chapter 7 introduction, PDF 158. Use the definitions of
Analysis I, Chapter 11. The finite rational indicators converge
pointwise to the rational indicator and have zero Lebesgue
L² distance from it. The limit fails the Darboux criterion. -/

namespace Tao.Analysis2.Chapter07

noncomputable section

open Set Filter Topology MeasureTheory Tao.Analysis1.Chapter09 Tao.Analysis1.Chapter11
open scoped Classical

theorem p158_l14 {a b : ℝ} {f : ℝ → ℝ}
    (hf : RiemannIntegrable (Icc a b) f) : ∃! t, RI (Icc a b) f t := by
  obtain ⟨t,ht⟩ := hf
  exact ⟨t,ht,fun _ h => h.unique ht⟩

abbrev UniqueIntervalIntegral := @p158_l14

theorem p158_l19_counterexample :
    PiecewiseContinuous (Icc 0 1) (fun x => x⁻¹) ∧
    ¬ RiemannIntegrable (Icc 0 1) (fun x => x⁻¹) := by
  have p := Part.two boxCC (boxPt (a := 0)) (boxOC (a := 0) (b := 1))
    (show {(0:ℝ)} ∪ Ioc 0 1 = Icc 0 1 by ext; simp) (by rw [disjoint_left]; simp)
  constructor
  · refine ⟨_,p,?_⟩
    simp only [Finset.forall_mem_insert,Finset.mem_singleton,forall_eq]
    exact ⟨continuousOn_singleton _ _,fun _ hx => (continuousAt_inv₀ hx.1.ne').continuousWithinAt⟩
  · apply remark_11_3_6
    intro h
    obtain ⟨M,hM,hb⟩ := h.pos
    have ht : (M+1)⁻¹ ∈ Icc (0:ℝ) 1 := ⟨by positivity,inv_le_one_of_one_le₀ (by linarith)⟩
    have hu := hb _ ht
    rw [inv_inv,abs_of_pos (by positivity)] at hu
    linarith

abbrev UnboundedPiecewiseReciprocal := p158_l19_counterexample

abbrev p158_l19_corrected := @proposition_11_5_6
abbrev BoundedPiecewiseIntegrable := @p158_l19_corrected

theorem p158_l20 {I : Set ℝ} {f : ℝ → ℝ} (h : PC I f) : RiemannIntegrable I f :=
  ⟨_,lemma_11_3_7 h⟩

abbrev StepFunctionsIntegrable := @p158_l20

abbrev p158_l21 := proposition_11_7_1
abbrev RationalIndicatorObstruction := p158_l21

def hit (a x : ℝ) : ℝ := if x = a then 1 else 0

theorem singleHitStep (a : ℝ) : PC (Icc 0 1) (hit a) := by
  by_cases h : a ∈ Icc (0:ℝ) 1
  · have hs := (pc_extend (pcC (boxPt (a := a)) 1) boxCC (singleton_subset_iff.mpr h) id).1
    exact hs.congr (fun x _ => by simp [indicator,hit])
  · apply (pcC boxCC 0).congr
    intro x hx
    simp [hit,show x ≠ a from fun e => h (e ▸ hx)]

def finiteHits (q : ℕ → ℚ) : ℕ → ℝ → ℝ
  | 0 => fun _ => 0
  | n+1 => fun x => max (finiteHits q n x) (hit (q n) x)

theorem finiteHitsStep (q : ℕ → ℚ) (n : ℕ) : PC (Icc 0 1) (finiteHits q n) := by
  induction n with
  | zero => exact pcC boxCC 0
  | succ n ih => exact ih.op (singleHitStep (q n)) max

theorem finiteHitsValue (q : ℕ → ℚ) (n : ℕ) (x : ℝ) :
    finiteHits q n x = if ∃ k < n, x = q k then 1 else 0 := by
  induction n with
  | zero => simp [finiteHits]
  | succ n ih =>
    simp only [finiteHits,ih,hit]
    have he : (∃ k < n+1, x = q k) ↔ (∃ k < n, x = q k) ∨ x = q n := by
      constructor
      · rintro ⟨k,hk,h⟩
        rcases lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hlt|rfl
        · exact .inl ⟨k,hlt,h⟩
        · exact .inr h
      · rintro (⟨k,hk,h⟩|h)
        · exact ⟨k,by omega,h⟩
        · exact ⟨n,by omega,h⟩
    by_cases h₁ : ∃ k < n, x = q k
    · rw [if_pos h₁,if_pos (he.mpr (.inl h₁))]
      split <;> norm_num
    rw [if_neg h₁]
    by_cases h₂ : x = q n
    · rw [if_pos h₂,if_pos (he.mpr (.inr h₂))]
      norm_num
    · rw [if_neg h₂,if_neg (he.not.mpr (not_or.mpr ⟨h₁,h₂⟩))]
      exact max_self _

theorem p158_l24 (q : ℕ → ℚ) (hq : Function.Surjective q) (x : ℝ) :
    Tendsto (fun n => finiteHits q n x) atTop (𝓝 (RationalIndicator x)) := by
  apply tendsto_const_nhds.congr'
  by_cases h : x ∈ Qset
  · obtain ⟨a,rfl⟩ := h
    obtain ⟨k,rfl⟩ := hq a
    filter_upwards [eventually_gt_atTop k] with n hn
    rw [finiteHitsValue,if_pos (by exact ⟨k,hn,rfl⟩)]
    simp [RationalIndicator,p235_l08,show (q k : ℝ) ∈ Qset from ⟨q k,rfl⟩]
  · exact .of_forall fun n => by
      have hu : ¬ ∃ k < n, x = q k := fun ⟨k,_,he⟩ => h ⟨q k,he.symm⟩
      simp [RationalIndicator,p235_l08,h,finiteHitsValue,hu]

abbrev PointwiseRationalLimit := p158_l24

theorem p158_l26 (q : ℕ → ℚ) (n : ℕ) :
    eLpNorm (finiteHits q n - RationalIndicator) 2 (volume.restrict (Icc 0 1)) = 0 := by
  rw [← eLpNorm_zero (ε := ℝ) (p := 2) (μ := volume.restrict (Icc (0:ℝ) 1))]
  apply eLpNorm_congr_ae
  have hs : Qset.Countable := countable_range _
  filter_upwards [hs.ae_notMem (volume.restrict (Icc 0 1))] with x hx
  have hu : ¬ ∃ k < n, x = q k := fun ⟨k,_,he⟩ => hx ⟨q k,he.symm⟩
  simp [finiteHitsValue,hu,RationalIndicator,p235_l08,hx]

abbrev ZeroMeanSquareDistance := p158_l26

theorem p158_l25 :
    ∃ (F : ℕ → ℝ → ℝ) (f : ℝ → ℝ),
      (∀ n, RiemannIntegrable (Icc 0 1) (F n)) ∧
      (∀ x, Tendsto (fun n => F n x) atTop (𝓝 (f x))) ∧
      Tendsto (fun n => eLpNorm (F n - f) 2 (volume.restrict (Icc 0 1))) atTop (𝓝 0) ∧
      ¬ RiemannIntegrable (Icc 0 1) f := by
  obtain ⟨q,hq⟩ := exists_surjective_nat ℚ
  refine ⟨finiteHits q,RationalIndicator,fun n => p158_l20 (finiteHitsStep q n),p158_l24 q hq,
    ?_,proposition_11_7_1.2.2.2⟩
  simp_rw [p158_l26]
  exact tendsto_const_nhds

abbrev PointwiseAndMeanSquareFailure := p158_l25

abbrev p158_l27 := @Chapter03.theorem_3_6_1
abbrev UniformRiemannLimit := @p158_l27

end

end Tao.Analysis2.Chapter07
