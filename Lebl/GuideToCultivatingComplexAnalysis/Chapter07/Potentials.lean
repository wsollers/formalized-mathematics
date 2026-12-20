import Lebl.GuideToCultivatingComplexAnalysis.Chapter07.Rado
import Mathlib.Topology.Order.WithTop
import Mathlib.Analysis.SpecificLimits.Normed

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter07
open Set Filter Metric Complex
open scoped Topology

def logTerm (p : ℕ → ℂ) (z : ℂ) (n : ℕ) : ℝ :=
  (1/2 : ℝ)^(n+1) * Real.log ‖z-p n‖

def p192_l50 (p : ℕ → ℂ) (z : ℂ) : Value := by
  classical
  exact if (∀ n, z ≠ p n) ∧ Summable (logTerm p z) then ↑(∑' n, logTerm p z n) else ⊥
abbrev LogPotential := p192_l50

lemma atAtom (p : ℕ → ℂ) (n : ℕ) : LogPotential p (p n) = ⊥ :=
  if_neg (fun h => h.1 n rfl)

lemma atomContinuity (p : ℕ → ℂ) (h : ∀ n, p n ∈ ball (0:ℂ) 1) :
    ContinuousWithinAt (LogPotential p) (ball 0 1) (p 0) := by
  classical
  apply tendsto_order.mpr
  rw [atAtom]
  refine ⟨fun x hx => False.elim (not_lt_bot hx),fun x hx => ?_⟩
  cases x using WithBot.recBotCoe with
  | bot => exact False.elim (lt_irrefl _ hx)
  | coe a =>
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (ball_mem_nhds (p 0) (Real.exp_pos (2*(a-1))))] with z hz t
    unfold LogPotential p192_l50
    split
    · rename_i q
      rw [WithBot.coe_lt_coe]
      have j : Real.log ‖z-p 0‖ < 2*(a-1) :=
        (Real.log_lt_iff_lt_exp (norm_pos_iff.mpr (sub_ne_zero.mpr (q.1 0)))).mpr
          (by simpa [mem_ball,dist_eq_norm] using t)
      have H := (summable_nat_add_iff 1).mpr q.2
      have l : ∑' n, logTerm p z (n+1) ≤ 1 := by
        refine (H.tsum_le_tsum ?_ (summable_geometric_two' 1)).trans_eq (tsum_geometric_two' 1)
        intro n
        have s : ‖z-p (n+1)‖ < 2 := (norm_sub_le _ _).trans_lt (by
          linarith [mem_ball_zero_iff.mp hz,mem_ball_zero_iff.mp (h (n+1))])
        have y := Real.log_le_sub_one_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (q.1 (n+1))))
        rw [logTerm,pow_succ,pow_succ,one_div,inv_pow]
        have d : 0 < (2:ℝ)^n := by positivity
        field_simp
        linarith
      rw [q.2.tsum_eq_zero_add]
      simp only [logTerm,Nat.zero_add,pow_one] at l ⊢
      linarith
    exact WithBot.bot_lt_coe _

theorem exercise_7_4_13_b :
    let p := fun n : ℕ => (((n:ℝ)+2 : ℝ)⁻¹ : ℂ)
    LogPotential p 0 ≠ ⊥ ∧ ¬ContinuousWithinAt (LogPotential p) (ball 0 1) 0 := by
  classical
  intro p
  have n (i) : (0:ℂ) ≠ p i := by unfold p; exact (inv_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity))).symm
  have s : Summable (logTerm p 0) := by
    have b := summable_pow_mul_geometric_of_norm_lt_one 1
      (show ‖(1/2:ℝ)‖ < 1 by norm_num)
    apply Summable.of_norm_bounded (b.add (summable_geometric_two.mul_left 2))
    intro i
    have h : 0 < (i:ℝ)+2 := by positivity
    have l := Real.log_nonneg (show (1:ℝ) ≤ i+2 by linarith)
    have j := Real.log_le_sub_one_of_pos h
    simp [logTerm,p,-Complex.ofReal_add,norm_mul,abs_of_pos h,Real.log_inv,abs_of_nonneg l,pow_succ]
    norm_num
    nlinarith [mul_le_mul_of_nonneg_right j (show (0:ℝ) ≤ (2^i)⁻¹ by positivity),
      mul_nonneg l (show (0:ℝ) ≤ (2^i)⁻¹ by positivity)]
  have e : LogPotential p 0 ≠ ⊥ := by simp [LogPotential,p192_l50,n,s]
  refine ⟨e,fun c => e ?_⟩
  have t : Tendsto p atTop (𝓝[ball 0 1] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa [p,Function.comp_def] using (continuous_ofReal.tendsto 0).comp
        (tendsto_inv_atTop_zero.comp
          (tendsto_atTop_add_const_right atTop 2 (tendsto_natCast_atTop_atTop (R := ℝ))))
    exact Eventually.of_forall fun i => by
      simpa [p,-Complex.ofReal_add,mem_ball,abs_of_pos (show (0:ℝ) < i+2 by positivity)] using
        inv_lt_one_of_one_lt₀ (show (1:ℝ) < i+2 by linarith)
  exact tendsto_nhds_unique (c.tendsto.comp t)
    (tendsto_const_nhds.congr' (Eventually.of_forall fun i => (atAtom p i).symm))
abbrev AccumulatingLogPoles := exercise_7_4_13_b

theorem exercise_7_4_13_c_counterexample :
    ∃ p : ℕ → ℂ, (∀ n, p n ∈ ball (0:ℂ) 1) ∧ ball 0 1 ⊆ closure (range p) ∧
      ContinuousWithinAt (LogPotential p) (ball 0 1) (p 0) := by
  let D := ball (0:ℂ) 1
  letI : Nonempty D := ⟨⟨0,mem_ball_self one_pos⟩⟩
  obtain ⟨q,h⟩ := TopologicalSpace.exists_dense_seq D
  let p := fun n => (q n : ℂ)
  refine ⟨p,fun n => (q n).property,fun z hz => ?_,atomContinuity p (fun n => (q n).property)⟩
  apply mem_closure_iff_nhds.mpr
  intro W k
  obtain ⟨_,v,n,rfl⟩ := mem_closure_iff_nhds.mp (h (⟨z,hz⟩ : D))
    (Subtype.val ⁻¹' W) (continuous_subtype_val.continuousAt.preimage_mem_nhds k)
  exact ⟨_,v,mem_range_self n⟩
abbrev DenseAtomsContinuousAtFirstPole := exercise_7_4_13_c_counterexample

theorem exercise_7_4_13_c_corrected {U : Set ℂ} {v : ℂ → Value}
    (h : UpperSemicontinuousOn v U) (d : U ⊆ closure (U ∩ {z | v z = ⊥}))
    (z : ℂ) (hz : z ∈ U) : ContinuousWithinAt v U z ↔ v z = ⊥ := by
  constructor
  · intro c
    by_contra n
    have t := (tendsto_order.mp c.tendsto).1 ⊥ (bot_lt_iff_ne_bot.mpr n)
    obtain ⟨W,b,k⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp t
    obtain ⟨x,l,m,e⟩ := mem_closure_iff_nhds.mp (d hz) W b
    exact (k (show x ∈ W ∩ U from ⟨l,m⟩)).ne e.symm
  intro e
  apply continuousWithinAt_iff_lower_upperSemicontinuousWithinAt.mpr
  exact ⟨fun y l => False.elim (not_lt_bot (show y < ⊥ from l.trans_eq e)),h z hz⟩
abbrev ContinuityAtBottomPrecisely := @exercise_7_4_13_c_corrected

end Lebl.GuideToCultivatingComplexAnalysis.Chapter07
