import Tao.Analysis2.Chapter04.ComplexMetric
import Tao.Analysis1.Chapter06.Laws

/-! Lemma 4.6.14 and Exercise 4.6.10 (PDF 99–101).
Split every sequence into real components and use the Volume I limit laws. -/

namespace Tao.Analysis2.Chapter04

noncomputable section

open Complex Filter Topology Tao.Analysis1.Chapter06
open scoped ComplexConjugate

variable {u v : ℕ → ℂ} {z w : ℂ}

theorem complexProductLimit (hu : Tendsto u atTop (𝓝 z)) (hv : Tendsto v atTop (𝓝 w)) :
    Tendsto (fun n => u n * v n) atTop (𝓝 (z*w)) := by
  obtain ⟨r,i⟩ := (complexLimitByParts _ _).mp hu
  obtain ⟨s,j⟩ := (complexLimitByParts _ _).mp hv
  rw [complexLimitByParts]
  exact ⟨theorem_6_1_19_d (theorem_6_1_19_b r s) (theorem_6_1_19_b i j),
    theorem_6_1_19_a (theorem_6_1_19_b r j) (theorem_6_1_19_b i s)⟩

theorem complexReciprocalLimit (hv : Tendsto v atTop (𝓝 w))
    (hn : ∀ n, v n ≠ 0) (hw : w ≠ 0) :
    Tendsto (fun n => (v n)⁻¹) atTop (𝓝 w⁻¹) := by
  obtain ⟨s,j⟩ := (complexLimitByParts _ _).mp hv
  have h : Tendsto (fun n => normSq (v n)) atTop (𝓝 (normSq w)) := by
    simp only [normSq_apply]
    exact theorem_6_1_19_a (theorem_6_1_19_b s s) (theorem_6_1_19_b j j)
  have h₁ := (normSq_pos.mpr hw).ne'
  have h₂ := fun n => (normSq_pos.mpr (hn n)).ne'
  rw [complexLimitByParts]
  simp only [inv_re,inv_im]
  exact ⟨theorem_6_1_19_f s h h₁ h₂,theorem_6_1_19_f j.neg h h₁ h₂⟩

theorem lemma_4_6_14 (hu : Tendsto u atTop (𝓝 z)) (hv : Tendsto v atTop (𝓝 w)) (c : ℂ) :
    Tendsto (fun n => u n + v n) atTop (𝓝 (z+w)) ∧
    Tendsto (fun n => u n - v n) atTop (𝓝 (z-w)) ∧
    Tendsto (fun n => c * u n) atTop (𝓝 (c*z)) ∧
    Tendsto (fun n => u n * v n) atTop (𝓝 (z*w)) ∧
    Tendsto (fun n => conj (u n)) atTop (𝓝 (conj z)) ∧
    ((∀ n, v n ≠ 0) → w ≠ 0 → Tendsto (fun n => u n / v n) atTop (𝓝 (z/w))) := by
  obtain ⟨r,i⟩ := (complexLimitByParts _ _).mp hu
  obtain ⟨s,j⟩ := (complexLimitByParts _ _).mp hv
  refine ⟨?_,?_,complexProductLimit tendsto_const_nhds hu,complexProductLimit hu hv,?_,?_⟩
  · rw [complexLimitByParts]
    exact ⟨theorem_6_1_19_a r s,theorem_6_1_19_a i j⟩
  · rw [complexLimitByParts]
    simp only [sub_re,sub_im]
    exact ⟨theorem_6_1_19_d r s,theorem_6_1_19_d i j⟩
  · rw [complexLimitByParts]
    simp only [conj_re,conj_im]
    exact ⟨r,i.neg⟩
  · intro hn hw
    simp only [div_eq_mul_inv]
    exact complexProductLimit hu (complexReciprocalLimit hv hn hw)

abbrev ComplexLimitLaws := @lemma_4_6_14
abbrev exercise_4_6_10 := @lemma_4_6_14
abbrev VerifyComplexLimitLaws := @exercise_4_6_10

end

end Tao.Analysis2.Chapter04
