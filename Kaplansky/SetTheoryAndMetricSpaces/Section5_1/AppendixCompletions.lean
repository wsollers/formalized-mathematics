import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Topology.MetricSpace.Snowflaking
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Tactic.Linarith
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Topology.ContinuousMap.Polynomial
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Logic.Denumerable

noncomputable section
open MeasureTheory Set TopologicalSpace Metric
open scoped unitInterval ENNReal
namespace Kaplansky.SetTheoryAndMetricSpaces.Section5_1

/-- The completion examples, retaining the audited base-2 normalization. -/
theorem appendixCompletionExamples :
    (∀ (p : ℕ) [Fact p.Prime],
      ∃ (α : ℝ) (hα : 0 < α) (hα' : α ≤ 1),
      CompleteSpace (Snowflaking ℤ_[p] α hα hα') ∧
      DenseRange (fun a : ℤ => (Snowflaking.toSnowflaking (a : ℤ_[p]) : Snowflaking ℤ_[p] α hα hα')) ∧
      ∀ a b : ℤ,
        dist (Snowflaking.toSnowflaking (a : ℤ_[p]) : Snowflaking ℤ_[p] α hα hα')
          (Snowflaking.toSnowflaking (b : ℤ_[p])) =
          if a = b then 0 else (2 : ℝ)^(-(padicValInt p (a-b) : ℤ))) ∧
    (∀ (p : ℝ≥0∞) [Fact (1 ≤ p)] (_hp : p ≠ ∞),
      let A : AddCommGroup C(I,ℝ) := inferInstance
    let T : C(I,ℝ) → Lp ℝ p (volume : Measure I) := ContinuousMap.toLp p volume ℝ
    CompleteSpace (Lp ℝ p (volume : Measure I)) ∧ DenseRange T ∧
    ∃ m : NormedAddCommGroup C(I,ℝ), m.toAddCommGroup = A ∧
      (@Isometry _ _ m.toMetricSpace.toEMetricSpace.toPseudoEMetricSpace inferInstance T ∧
      ¬ @CompleteSpace C(I,ℝ) m.toUniformSpace)) ∧
    Nonempty (Lp ℝ 2 (volume : Measure I) ≃ₗᵢ[ℝ] lp (fun _ : ℕ => ℝ) 2) := by
  refine ⟨?_,?_,?_⟩
  · intro p inst
    have hp : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
    have hp1 : (1 : ℝ) < p := lt_of_lt_of_le (by norm_num) hp
    have hlp : 0 < Real.log p := Real.log_pos hp1
    let α := Real.log 2 / Real.log p
    have hα : 0 < α := div_pos (Real.log_pos (by norm_num)) hlp
    have hα' : α ≤ 1 := (div_le_one hlp).mpr (Real.log_le_log (by norm_num) hp)
    refine ⟨α,hα,hα',?_,?_,?_⟩
    · exact (Snowflaking.uniformEquiv.completeSpace_iff).mpr inferInstance
    · exact Snowflaking.homeomorph.symm.surjective.denseRange.comp
        PadicInt.denseRange_intCast Snowflaking.homeomorph.symm.continuous
    · intro a b
      rw [Snowflaking.dist_toSnowflaking_toSnowflaking,dist_eq_norm,← Int.cast_sub,
        PadicInt.norm_intCast_eq_padic_norm]
      by_cases hab : a = b
      · simp [hab,Real.zero_rpow hα.ne']
      have hsub : a-b ≠ 0 := sub_ne_zero.mpr hab
      have hnorm : ‖((a-b : ℤ) : ℚ_[p])‖ = (p : ℝ)^(-(padicValInt p (a-b) : ℤ)) := by
        rw [show ((a-b : ℤ) : ℚ_[p]) = (((a-b : ℤ) : ℚ) : ℚ_[p]) by norm_cast,
          Padic.eq_padicNorm]
        simp only [padicNorm,if_neg (by exact_mod_cast hsub : ((a-b : ℤ) : ℚ) ≠ 0),padicValRat.of_int]
        simp only [Rat.cast_zpow,Rat.cast_natCast]
      rw [hnorm,if_neg hab,← Real.rpow_zpow_comm (le_of_lt (lt_trans (by norm_num) hp1))]
      congr 1
      rw [Real.rpow_def_of_pos (lt_trans (by norm_num) hp1)]
      dsimp [α]
      rw [mul_div_cancel₀ _ hlp.ne',Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  · intro p inst hp
    classical
    letI : (volume : Measure I).IsOpenPosMeasure := by
      constructor
      intro U hU hne
      rcases isOpen_induced_iff.mp hU with ⟨V,hV,rfl⟩
      rcases hne with ⟨x,hx⟩
      have hxcl : (x : ℝ) ∈ closure (Ioo (0 : ℝ) 1) := by
        rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
        exact x.property
      have hneV : (V ∩ Ioo (0 : ℝ) 1).Nonempty := by
        rcases mem_closure_iff.mp hxcl V hV hx with ⟨y,hyV,hyI⟩
        exact ⟨y,hyV,hyI⟩
      apply ne_of_gt
      apply lt_of_lt_of_le ((hV.inter isOpen_Ioo).measure_pos volume hneV)
      rw [unitInterval.volume_apply]
      apply measure_mono
      intro y hy
      exact ⟨⟨y,le_of_lt hy.2.1,le_of_lt hy.2.2⟩,hy.1,rfl⟩
    let T : C(I,ℝ) → Lp ℝ p (volume : Measure I) := ContinuousMap.toLp p volume ℝ
    have hd : DenseRange T := ContinuousMap.toLp_denseRange ℝ volume ℝ hp
    have hnc : ¬ IsComplete (range T) := by
      intro hc
      have hr : range T = univ := hc.isClosed.closure_eq ▸ hd.closure_eq
      let c : I := ⟨1/2,by constructor <;> norm_num⟩
      let f : I → ℝ := (Ioi c).indicator (fun _ => 1)
      have hf : MemLp f p volume := (memLp_const (1 : ℝ)).indicator measurableSet_Ioi
      obtain ⟨g,hg⟩ := (show hf.toLp f ∈ range T by rw [hr]; trivial)
      have he : (g : I → ℝ) =ᵐ[volume] f := by
        have hT := ContinuousMap.coeFn_toLp (p := p) (𝕜 := ℝ) (μ := volume) g
        apply hT.symm.trans
        change (T g : I → ℝ) =ᵐ[volume] f
        rw [hg]
        exact hf.coeFn_toLp
      have hleft : EqOn g (fun _ => (0 : ℝ)) (Ioo (0 : I) c) := by
        refine Measure.eqOn_open_of_ae_eq (μ := volume) ?_ isOpen_Ioo g.continuous.continuousOn continuous_const.continuousOn
        filter_upwards [ae_restrict_of_ae he,ae_restrict_mem (μ := (volume : Measure I)) measurableSet_Ioo] with t ht hmem
        rw [ht]
        simp [f,show t ∉ Ioi c from not_lt.mpr hmem.2.le]
      have hright : EqOn g (fun _ => (1 : ℝ)) (Ioo c (1 : I)) := by
        refine Measure.eqOn_open_of_ae_eq (μ := volume) ?_ isOpen_Ioo g.continuous.continuousOn continuous_const.continuousOn
        filter_upwards [ae_restrict_of_ae he,ae_restrict_mem (μ := (volume : Measure I)) measurableSet_Ioo] with t ht hmem
        rw [ht]
        simp [f,hmem.1]
      have hzero : g c = 0 := by
        apply closure_minimal hleft (isClosed_eq g.continuous continuous_const)
        rw [closure_Ioo (show (0 : I) ≠ c by intro h; have := congrArg Subtype.val h; norm_num [c] at this)]
        exact ⟨by change (0 : ℝ) ≤ 1/2; norm_num,le_rfl⟩
      have hone : g c = 1 := by
        apply closure_minimal hright (isClosed_eq g.continuous continuous_const)
        rw [closure_Ioo (show c ≠ (1 : I) by intro h; have := congrArg Subtype.val h; norm_num [c] at this)]
        exact ⟨le_rfl,by change (1/2 : ℝ) ≤ 1; norm_num⟩
      linarith
    let L := ContinuousMap.toLp (E := ℝ) p (volume : Measure I) ℝ
    let m := NormedAddCommGroup.induced C(I,ℝ) (Lp ℝ p (volume : Measure I))
      L.toLinearMap.toAddMonoidHom (ContinuousMap.toLp_injective volume)
    have hi : @Isometry _ _ m.toMetricSpace.toEMetricSpace.toPseudoEMetricSpace inferInstance T := by
      exact @Isometry.of_dist_eq _ _ m.toPseudoMetricSpace inferInstance T (fun _ _ => rfl)
    refine ⟨inferInstance,hd,m,rfl,hi,?_⟩
    intro hc
    letI : UniformSpace C(I,ℝ) := m.toUniformSpace
    have hu := @Isometry.isUniformInducing _ _ m.toMetricSpace.toEMetricSpace.toPseudoEMetricSpace inferInstance T hi
    exact hnc ((completeSpace_iff_isComplete_range hu).mp hc)
  · classical
    letI : (volume : Measure I).IsOpenPosMeasure := by
      constructor
      intro U hU hne
      rcases isOpen_induced_iff.mp hU with ⟨V,hV,rfl⟩
      rcases hne with ⟨x,hx⟩
      have hxcl : (x : ℝ) ∈ closure (Ioo (0 : ℝ) 1) := by
        rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
        exact x.property
      have hneV : (V ∩ Ioo (0 : ℝ) 1).Nonempty := by
        rcases mem_closure_iff.mp hxcl V hV hx with ⟨y,hyV,hyI⟩
        exact ⟨y,hyV,hyI⟩
      apply ne_of_gt
      apply lt_of_lt_of_le ((hV.inter isOpen_Ioo).measure_pos volume hneV)
      rw [unitInterval.volume_apply]
      apply measure_mono
      intro y hy
      exact ⟨⟨y,le_of_lt hy.2.1,le_of_lt hy.2.2⟩,hy.1,rfl⟩
    letI : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by simp⟩
    let E := Lp ℝ 2 (volume : Measure I)
    have hpoly : Function.Injective (Polynomial.toContinuousMapOnAlgHom (Icc (0 : ℝ) 1)) := by
      intro f g hfg
      apply Polynomial.eq_of_infinite_eval_eq
      apply (Set.Icc_infinite (by norm_num : (0 : ℝ) < 1)).mono
      intro x hx
      exact congrArg (fun f : C(I,ℝ) => f ⟨x,hx⟩) hfg
    have hInf : ¬ FiniteDimensional ℝ E := by
      intro h
      letI := h
      let T := (ContinuousMap.toLp (E := ℝ) 2 (volume : Measure I) ℝ).toLinearMap.comp
        (Polynomial.toContinuousMapOnAlgHom (Icc (0 : ℝ) 1)).toLinearMap
      have hT : Function.Injective T := (ContinuousMap.toLp_injective volume).comp hpoly
      letI := FiniteDimensional.of_injective T hT
      have hf : Finite ℕ := (Polynomial.basisMonomials ℝ).linearIndependent.finite
      letI := hf
      exact not_finite ℕ
    obtain ⟨w,b,hb⟩ := exists_hilbertBasis ℝ E
    have hnear : ∀ i : w, ∃ n : ℕ, dist (denseSeq E n) (b i) < (1/3 : ℝ) := by
      intro i
      simpa only [dist_comm] using (denseRange_denseSeq E).exists_dist_lt (b i) (by norm_num : (0 : ℝ) < 1/3)
    choose n hn using hnear
    have hninj : Function.Injective n := by
      intro i j hij
      by_contra hne
      have hd : dist (b i) (b j) < (2/3 : ℝ) := by
        have hi := hn i
        have hj := hn j
        rw [← hij] at hj
        have hh := dist_triangle_left (b i) (b j) (denseSeq E (n i))
        linarith
      have hs := norm_sub_sq_real (b i) (b j)
      rw [b.orthonormal.norm_eq_one,b.orthonormal.norm_eq_one,b.orthonormal.inner_eq_zero hne] at hs
      rw [dist_eq_norm] at hd
      nlinarith [norm_nonneg (b i-b j)]
    letI : Countable w := Function.Injective.countable hninj
    letI : Infinite w := not_finite_iff_infinite.mp (by
      intro hw
      letI := hw
      letI := Fintype.ofFinite w
      exact hInf b.toOrthonormalBasis.toBasis.finiteDimensional_of_finite)
    let e : ℕ ≃ w := Classical.choice inferInstance
    have hr : range (fun n => b (e n)) = range b := e.surjective.range_comp b
    let c : HilbertBasis ℕ ℝ E := HilbertBasis.mk (b.orthonormal.comp e e.injective) (by
      change ⊤ ≤ (Submodule.span ℝ (range (fun n => b (e n)))).topologicalClosure
      rw [hr,b.dense_span])
    exact ⟨c.repr⟩
abbrev AppendixCompletionExamples := appendixCompletionExamples
end Kaplansky.SetTheoryAndMetricSpaces.Section5_1
