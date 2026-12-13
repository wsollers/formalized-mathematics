import Rudin.PrinciplesOfMathematicalAnalysis.Chapter07.Uniform
import Rudin.PrinciplesOfMathematicalAnalysis.Chapter06.ComplexHolder

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter07
open Filter Topology Set
noncomputable section
variable {X Y : Type*} {s : Set X} {a b x : ℝ}

open Chapter06
variable {α : ℝ → ℝ}

theorem theorem_7_16_real {u : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    (H : ∀ n, RSIntegrable (u n) α a b) (T : TendstoUniformlyOn u f atTop (Icc a b)) :
    RSIntegrable f α a b ∧
    Tendsto (fun n => RSIntegral (u n) α a b) atTop (𝓝 (RSIntegral f α a b)) := by
  have h := (H 0).1
  have A := (H 0).2.1
  have B : BoundedOnInterval f a b := by
    obtain ⟨n,L⟩ := (Metric.tendstoUniformlyOn_iff.mp T 1 zero_lt_one).exists
    obtain ⟨M,R⟩ := (H n).2.2.1
    refine ⟨1+M,fun x hx => ?_⟩
    simpa only [Real.dist_eq,sub_zero] using
      (dist_triangle (f x) (u n x) 0).trans (add_le_add (L x hx).le
        (show dist (u n x) 0 ≤ M by simpa [Real.dist_eq] using R x hx))
  have K : RSIntegrable f α a b := by
    apply (theorem_6_6 h A B).mpr
    intro ε he
    obtain ⟨δ,p,D⟩ := helper_budget (2*(α b-α a)) (half_pos he)
    obtain ⟨n,N⟩ := (Metric.tendstoUniformlyOn_iff.mp T δ p).exists
    obtain ⟨P,Q⟩ := (theorem_6_6 h A (H n).2.2.1).mp (H n) _ (half_pos he)
    refine ⟨P,?_⟩
    rw [helper_gap] at Q ⊢
    apply lt_of_le_of_lt _ (show _ + 2*δ*(α b-α a) < ε from
      (add_lt_add Q (show 2*δ*(α b-α a) < ε/2 by linarith)).trans_eq (add_halves ε))
    rw [← helper_telescoping P α (2*δ),← helper_add_sum]
    apply helper_compare P h
    intro x y hx l hy
    have R (t) (ht : t ∈ Icc x y) :
        CellInf (u n) x y - δ ≤ f t ∧ f t ≤ CellSup (u n) x y + δ := by
      have L := N t (Icc_subset_Icc hx hy ht)
      rw [Real.dist_eq,abs_lt] at L
      obtain ⟨i,j⟩ := helper_extrema (H n).2.2.1 hx hy ht
      constructor <;> linarith
    obtain ⟨i,_,j⟩ := helper_cell_bounds l (fun t ht => (R t ht).1) (fun t ht => (R t ht).2)
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (by linarith)
      (sub_nonneg.mpr (A ⟨hx,l.trans hy⟩ ⟨hx.trans l,hy⟩ l))
  refine ⟨K,Metric.tendsto_nhds.mpr fun ε he => ?_⟩
  obtain ⟨δ,p,D⟩ := helper_budget (α b-α a) he
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp T δ p] with n hn
  have J := helper_sub_integral K (H n)
  rw [dist_comm,Real.dist_eq,← J.2]
  exact (theorem_6_12_d J.1 (fun x hx => by simpa [Real.dist_eq] using (hn x hx).le)).trans_lt D
noncomputable abbrev UniformRealStieltjesLimit := @theorem_7_16_real

theorem theorem_7_16 {u : ℕ → ℝ → ℂ} {f : ℝ → ℂ}
    (H : ∀ n, ComplexIntegrable (u n) α a b) (T : TendstoUniformlyOn u f atTop (Icc a b)) :
    ComplexIntegrable f α a b ∧
    Tendsto (fun n => ComplexIntegral (u n) α a b) atTop (𝓝 (ComplexIntegral f α a b)) := by
  have L := theorem_7_16_real (f := fun t => (f t).re) (fun n => (H n).1)
    (Metric.tendstoUniformlyOn_iff.mpr (by
      intro ε he
      filter_upwards [Metric.tendstoUniformlyOn_iff.mp T ε he] with n hn t ht
      rw [Real.dist_eq,← Complex.sub_re]
      exact (Complex.abs_re_le_norm _).trans_lt (by simpa only [dist_eq_norm] using hn t ht)))
  have R := theorem_7_16_real (f := fun t => (f t).im) (fun n => (H n).2)
    (Metric.tendstoUniformlyOn_iff.mpr (by
      intro ε he
      filter_upwards [Metric.tendstoUniformlyOn_iff.mp T ε he] with n hn t ht
      rw [Real.dist_eq,← Complex.sub_im]
      exact (Complex.abs_im_le_norm _).trans_lt (by simpa only [dist_eq_norm] using hn t ht)))
  refine ⟨⟨L.1,R.1⟩,?_⟩
  have P := (Complex.continuous_ofReal.continuousAt.tendsto.comp L.2).add
    ((Complex.continuous_ofReal.continuousAt.tendsto.comp R.2).mul_const Complex.I)
  have e (x y : ℝ) : (x:ℂ)+y*Complex.I = Complex.mk x y := by
    apply Complex.ext <;> simp
  simpa only [Function.comp_def,e] using! P
noncomputable abbrev UniformStieltjesLimit := @theorem_7_16

theorem integral_series {u : ℕ → ℝ → ℂ} {f : ℝ → ℂ}
    (H : ∀ n, ComplexIntegrable (u n) α a b) (T : UniformSeries u f (Icc a b)) :
    ComplexIntegrable f α a b ∧ Tendsto
      (fun n => ∑ i ∈ Finset.range n, ComplexIntegral (u i) α a b) atTop
      (𝓝 (ComplexIntegral f α a b)) := by
  have P (n : ℕ) := helper_finite_sum (Finset.range n) (fun i t => (u i t).re)
    (H 0).1.1 (H 0).1.2.1 (fun i => (H i).1)
  have Q (n : ℕ) := helper_finite_sum (Finset.range n) (fun i t => (u i t).im)
    (H 0).1.1 (H 0).1.2.1 (fun i => (H i).2)
  have K (n : ℕ) : ComplexIntegrable (fun t => ∑ i ∈ Finset.range n, u i t) α a b := by
    constructor
    · simpa only [Complex.re_sum] using (P n).1
    simpa only [Complex.im_sum] using (Q n).1
  obtain ⟨B,V⟩ := theorem_7_16 K T
  refine ⟨B,V.congr' (Eventually.of_forall fun n => ?_)⟩
  apply Complex.ext
  · simp only [ComplexIntegral,exercise_6_10_integral,Complex.re_sum,(P n).2]
  simp only [ComplexIntegral,exercise_6_10_integral,Complex.im_sum,(Q n).2]
noncomputable abbrev IntegrateUniformSeries := @integral_series

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter07
