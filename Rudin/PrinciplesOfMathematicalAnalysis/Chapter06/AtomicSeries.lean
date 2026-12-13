import Rudin.PrinciplesOfMathematicalAnalysis.Chapter06.UnitStep
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Analysis.Normed.Group.Lemmas
import Mathlib.Analysis.Normed.Group.Real

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter06
open Filter Topology Set
noncomputable section
variable {a b c x y z m M ε : ℝ} {f g α β : ℝ → ℝ}
  {P Q : List ℝ} {W V : ℝ → ℝ → ℝ}

variable {w s : ℕ → ℝ}

def theorem_6_16_mass (w s : ℕ → ℝ) (t : ℝ) := ∑' i, w i * UnitStep (t-s i)
noncomputable abbrev AtomicMass := @theorem_6_16_mass

theorem helper_mass_summable (p : ∀ i, 0 ≤ w i) (S : Summable w) (s : ℕ → ℝ) (t : ℝ) :
    Summable (fun i => w i * UnitStep (t-s i)) := by
  apply Summable.of_nonneg_of_le _ _ S
  · intro i; unfold UnitStep definition_6_14; split <;> simp [p]
  intro i; unfold UnitStep definition_6_14; split <;> simp [p]
noncomputable abbrev SummableWeightedSteps := @helper_mass_summable

theorem theorem_6_16_tail (p : ∀ i, 0 ≤ w i) (S : Summable w) (s : ℕ → ℝ)
    (N : Finset ℕ) :
    Monotone (fun t => AtomicMass w s t - ∑ i ∈ N, w i * UnitStep (t-s i)) := by
  intro x y h
  dsimp only [AtomicMass,theorem_6_16_mass]
  have T := (helper_mass_summable p S s y).sub (helper_mass_summable p S s x)
  have L := T.sum_le_tsum N (fun i _ => sub_nonneg.mpr
    (mul_le_mul_of_nonneg_left (definition_6_14_mono (s i) h) (p i)))
  rw [Finset.sum_sub_distrib,(helper_mass_summable p S s y).tsum_sub
    (helper_mass_summable p S s x)] at L
  linarith
noncomputable abbrev AtomicTailMonotonicity := @theorem_6_16_tail

theorem theorem_6_16_finite (hab : a ≤ b) (p : ∀ i, 0 ≤ w i)
    (h : ∀ i, s i ∈ Ioo a b) (C : ContinuousOn f (Icc a b)) (N : Finset ℕ) :
    RSIntegrable f (fun t => ∑ i ∈ N, w i * UnitStep (t-s i)) a b ∧
    RSIntegral f (fun t => ∑ i ∈ N, w i * UnitStep (t-s i)) a b = ∑ i ∈ N, w i * f (s i) := by
  induction N using Finset.induction_on with
  | empty =>
    have A := theorem_6_12_positive (theorem_6_8 hab (monotone_id.monotoneOn _) C) le_rfl
    simpa using A
  | @insert i N hi ih =>
    have E := theorem_6_15 (h i).1 (h i).2 (helper_compact_bound C)
      (C (s i) (Ioo_subset_Icc_self (h i)))
    have J := theorem_6_12_positive E.1 (p i)
    have T := theorem_6_12_e J.1 ih.1
    rw [J.2,E.2,ih.2] at T
    simpa only [Finset.sum_insert hi] using T
noncomputable abbrev FiniteAtomicIntegration := @theorem_6_16_finite

theorem theorem_6_16 (hab : a ≤ b) (p : ∀ i, 0 ≤ w i) (S : Summable w)
    (h : ∀ i, s i ∈ Ioo a b) (C : ContinuousOn f (Icc a b)) :
    Monotone (AtomicMass w s) ∧ AtomicMass w s a = 0 ∧ AtomicMass w s b = ∑' i, w i ∧
    RSIntegrable f (AtomicMass w s) a b ∧
    HasSum (fun i => w i*f (s i)) (RSIntegral f (AtomicMass w s) a b) := by
  have A : Monotone (AtomicMass w s) := by simpa using theorem_6_16_tail p S s ∅
  have L (i : ℕ) : UnitStep (a-s i) = 0 := if_pos (sub_nonpos.mpr (h i).1.le)
  have U (i : ℕ) : UnitStep (b-s i) = 1 := if_neg (not_le.mpr (sub_pos.mpr (h i).2))
  have X : AtomicMass w s a = 0 := by simp [AtomicMass,theorem_6_16_mass,L]
  have Y : AtomicMass w s b = ∑' i, w i := by simp [AtomicMass,theorem_6_16_mass,U]
  have H := theorem_6_8 hab (A.monotoneOn _) C
  refine ⟨A,X,Y,H,?_⟩
  obtain ⟨K,B⟩ := helper_compact_bound C
  have D : Tendsto (fun N : Finset ℕ => ∑ i ∈ N, w i) atTop (𝓝 (∑' i, w i)) := S.hasSum
  have T := (D.const_sub (∑' i, w i)).const_mul K
  rw [sub_self,mul_zero] at T
  change Tendsto _ atTop _
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero (fun _ => norm_nonneg _) _ T
  intro N
  have F := theorem_6_16_finite hab p h C N
  have R := theorem_6_8 hab ((theorem_6_16_tail p S s N).monotoneOn _) C
  have E := (theorem_6_12_e F.1 R).2
  simp only [add_sub_cancel,F.2] at E
  have J := theorem_6_12_d R B
  simp only [X,Y,L,U,mul_one,mul_zero,Finset.sum_const_zero,sub_zero] at J
  rw [Real.norm_eq_abs,E,abs_sub_comm,add_sub_cancel_left]
  exact J
noncomputable abbrev IntegralAsWeightedSeries := @theorem_6_16

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter06
