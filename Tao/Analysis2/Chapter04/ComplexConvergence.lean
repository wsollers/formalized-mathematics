import Tao.Analysis2.Chapter04.ComplexLimits
import Tao.Analysis2.Chapter04.ExponentialSeries

/-! PDF 100. Pointwise and uniform convergence of complex-valued
functions, and ordered series, reduce to the real and imaginary parts. -/

namespace Tao.Analysis2.Chapter04

noncomputable section

open Chapter01 Chapter03 Complex Filter Topology Tao.Analysis1.Chapter07

variable {X : Type*} {u : ℕ → ℂ} {z : ℂ}

theorem p100_l49 (f : X → ℂ) : f = fun x => (f x).re + I*(f x).im :=
  funext fun x => (p098_l21 (f x)).2.2

abbrev ComplexFunctionComponents := @p100_l49

theorem p100_l52_pointwise (F : ℕ → X → ℂ) (f : X → ℂ) :
    PointwiseIn complexDistance F f ↔
    PointwiseIn RealDistance (fun n x => (F n x).re) (fun x => (f x).re) ∧
    PointwiseIn RealDistance (fun n x => (F n x).im) (fun x => (f x).im) := by
  simp only [PointwiseIn,definition_3_2_1,lemma_4_6_13,remark_1_1_15,forall_and]

abbrev PointwiseByComplexComponents := @p100_l52_pointwise

theorem p100_l52_uniform (F : ℕ → X → ℂ) (f : X → ℂ) :
    UniformLimitIn complexDistance F f ↔
    UniformLimitIn RealDistance (fun n x => (F n x).re) (fun x => (f x).re) ∧
    UniformLimitIn RealDistance (fun n x => (F n x).im) (fun x => (f x).im) := by
  constructor
  · intro h
    constructor
    · intro ε hε
      obtain ⟨N,hN,hb⟩ := h ε hε
      refine ⟨N,hN,fun n hn x => ?_⟩
      exact (abs_le.mpr (lemma_4_6_11_parts (F n x - f x)).1).trans_lt (hb n hn x)
    · intro ε hε
      obtain ⟨N,hN,hb⟩ := h ε hε
      refine ⟨N,hN,fun n hn x => ?_⟩
      exact (abs_le.mpr (lemma_4_6_11_parts (F n x - f x)).2.1).trans_lt (hb n hn x)
  · rintro ⟨hr,hi⟩ ε hε
    obtain ⟨N,hN,hn⟩ := hr _ (half_pos hε)
    obtain ⟨M,hM,hm⟩ := hi _ (half_pos hε)
    refine ⟨max N M,by omega,fun n h x => ?_⟩
    apply (lemma_4_6_11_parts (F n x - f x)).2.2.trans_lt
    exact (add_lt_add (hn n (by omega) x) (hm n (by omega) x)).trans_eq (add_halves ε)

abbrev UniformByComplexComponents := @p100_l52_uniform

def complexSumsTo (u : ℕ → ℂ) (z : ℂ) :=
  Tendsto (fun k => ∑ i ∈ Finset.range k, u i) atTop (𝓝 z)

theorem p100_l53 (u : ℕ → ℂ) (z : ℂ) : complexSumsTo u z ↔
    SumsTo (fun n => (u n).re) z.re ∧ SumsTo (fun n => (u n).im) z.im := by
  rw [complexSumsTo,complexLimitByParts]
  simp only [Complex.re_sum,Complex.im_sum]
  rfl

abbrev ComplexSeriesByComponents := p100_l53

theorem complexTermsNull (h : complexSumsTo u z) :
    Tendsto (fun n => ‖u n‖) atTop (𝓝 0) := by
  unfold complexSumsTo at h
  have ht := ((h.comp (tendsto_add_atTop_nat 1)).sub h).norm
  simpa only [Function.comp_def,Finset.sum_range_succ,add_sub_cancel_left,sub_self,
    norm_zero,Pi.sub_apply] using ht

end

end Tao.Analysis2.Chapter04
