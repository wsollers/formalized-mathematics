import Bruckner.ElementaryRealAnalysis.Chapter07.LocalExtremaNowhere
import Bruckner.ElementaryRealAnalysis.Chapter09.BaireContinuity
import Bruckner.ElementaryRealAnalysis.Chapter09.PompeiuInverse
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.SpecialFunctions.Sigmoid

/-! §7.5, Exercise 8, PDF 448 (printed 426). Reflect a reparametrized
Pompeiu inverse `h` so that `h'` vanishes on the reflection of a countable
dense set of positive slopes. Then `h x + h (t - x)` has positive slopes
on the original set and negative slopes on its reflection. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter07

open Set
open scoped Topology

private theorem densePullbackOnInterval {a b : ℝ} {φ : ℝ → ℝ}
    (hc : Continuous φ) (hm : StrictMono φ) (hr : ∀ x, φ x ∈ Ioo a b)
    {S : Set ℝ} (hS : closure S = Icc a b) : Dense (φ ⁻¹' S) := by
  apply (Chapter06.definition_6_1 _).mpr
  intro l r hlr
  obtain ⟨m, hlm, hmr⟩ := exists_between hlr
  have hx : φ m ∈ closure S := by
    rw [hS]
    exact Ioo_subset_Icc_self (hr m)
  obtain ⟨y, hy, hyS⟩ := mem_closure_iff.mp hx (Ioo (φ l) (φ r)) isOpen_Ioo
    ⟨hm hlm, hm hmr⟩
  rw [← hc.image_Ioo_of_strictMono hm] at hy
  obtain ⟨x, hx, rfl⟩ := hy
  exact ⟨x, hyS, hx⟩

private theorem transportPompeiu {a b : ℝ} {g : ℝ → ℝ} (hab : a < b)
    (hg : DifferentiableOn ℝ g (Icc a b))
    (hz : closure {y ∈ Icc a b | deriv g y = 0} = Icc a b)
    (hp : closure {y ∈ Icc a b | 0 < deriv g y} = Icc a b) :
    ∃ h : ℝ → ℝ, Differentiable ℝ h ∧ Dense {x | deriv h x = 0} ∧
      Dense {x | 0 < deriv h x} := by
  let φ (x : ℝ) := a + (b - a) * Real.sigmoid x
  let d (x : ℝ) := (b - a) * (Real.sigmoid x * (1 - Real.sigmoid x))
  have hd (x : ℝ) : HasDerivAt φ (d x) x :=
    ((Real.hasDerivAt_sigmoid x).const_mul (b - a)).const_add a
  have hpos (x : ℝ) : 0 < d x := mul_pos (sub_pos.mpr hab)
    (mul_pos (Real.sigmoid_pos x) (sub_pos.mpr (Real.sigmoid_lt_one x)))
  have hr (x : ℝ) : φ x ∈ Ioo a b := by
    refine ⟨lt_add_of_pos_right _ (mul_pos (sub_pos.mpr hab) (Real.sigmoid_pos x)), ?_⟩
    exact lt_sub_iff_add_lt'.mp (mul_lt_of_lt_one_right (sub_pos.mpr hab) (Real.sigmoid_lt_one x))
  have hc : Continuous φ := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  have hm : StrictMono φ := strictMono_of_hasDerivAt_pos hd hpos
  have hcomp (x : ℝ) : HasDerivAt (g ∘ φ) (deriv g (φ x) * d x) x :=
    (hg.differentiableAt (Icc_mem_nhds (hr x).1 (hr x).2)).hasDerivAt.comp x (hd x)
  refine ⟨g ∘ φ, fun x => (hcomp x).differentiableAt, ?_, ?_⟩
  · refine (densePullbackOnInterval hc hm hr hz).mono ?_
    intro x hx
    have he : deriv g (φ x) = 0 := hx.2
    change deriv (g ∘ φ) x = 0
    rw [(hcomp x).deriv, he, zero_mul]
  · refine (densePullbackOnInterval hc hm hr hp).mono ?_
    intro x hx
    change 0 < deriv (g ∘ φ) x
    rw [(hcomp x).deriv]
    exact mul_pos hx.2 (hpos x)

/-- Each continuity point of the derivative is a zero. One reflection
can send every point of a prescribed countable set to such a point. -/
private theorem flatReflection {h : ℝ → ℝ} (hh : Differentiable ℝ h)
    (hz : Dense {x | deriv h x = 0}) {S : Set ℝ} (hS : S.Countable) :
    ∃ t : ℝ, ∀ s ∈ S, deriv h (t - s) = 0 := by
  let C := {x | ContinuousAt (deriv h) x}
  obtain ⟨hc, hG, _⟩ := Chapter09.p609_l09 hh
  have hT : (⋂ s ∈ S, (fun t : ℝ => t - s) ⁻¹' C) ∈ residual ℝ := by
    refine (countable_bInter_mem hS).mpr fun s _ => ?_
    exact residual_of_dense_Gδ (hG.preimage (continuous_sub_right s))
      (hc.preimage (isOpenMap_sub_right s))
  obtain ⟨t, ht⟩ := (dense_of_mem_residual hT).nonempty
  refine ⟨t, fun s hs => ?_⟩
  have hcont : ContinuousAt (deriv h) (t - s) := mem_iInter₂.mp ht s hs
  exact hcont.continuousWithinAt.eq_const_of_mem_closure (hz (t - s)) (fun _ hx => hx)

private theorem reflectedSumSigns {h : ℝ → ℝ} (hh : Differentiable ℝ h)
    (hz : Dense {x | deriv h x = 0}) (hp : Dense {x | 0 < deriv h x}) :
    ∃ f : ℝ → ℝ, Differentiable ℝ f ∧ Dense {x | 0 < deriv f x} ∧
      Dense {x | deriv f x < 0} := by
  obtain ⟨S, hSp, hSc, hSd⟩ := hp.exists_countable_dense_subset
  obtain ⟨t, ht⟩ := flatReflection hh hz hSc
  let f (x : ℝ) := h x + h (t - x)
  have hd (x : ℝ) : HasDerivAt f (deriv h x + -deriv h (t - x)) x :=
    (hh x).hasDerivAt.add (HasDerivAt.comp_const_sub t x (hh (t - x)).hasDerivAt)
  refine ⟨f, fun x => (hd x).differentiableAt, hSd.mono ?_,
    (hSd.preimage (isOpenMap_sub_left t)).mono ?_⟩
  · intro x hx
    change 0 < deriv f x
    rw [(hd x).deriv, ht x hx, neg_zero, add_zero]
    exact hSp hx
  · intro x hx
    have hs : t - x ∈ S := hx
    have he := ht (t - x) hs
    rw [sub_sub_cancel] at he
    change deriv f x < 0
    rw [(hd x).deriv, he, zero_add]
    exact neg_lt_zero.mpr (hSp hs)

theorem p448_l23_pompeiu :
    ∃ f : ℝ → ℝ, Continuous f ∧ Differentiable ℝ f ∧ NowhereMonotonic f := by
  obtain ⟨q, hq, hd, hz, _⟩ := Chapter09.p606_l06
  obtain ⟨h, hh, hzero, hpos⟩ := transportPompeiu (Chapter09.exercise_9_7_6 hq).1
    hd hz (Chapter09.exercise_9_7_13 hq)
  obtain ⟨f, hf, hp, hn⟩ := reflectedSumSigns hh hzero hpos
  refine ⟨f, hf.continuous, hf, (p448_l24_iff f).mpr ?_⟩
  intro a b hab hm
  rcases hm with hi | ha
  · obtain ⟨x, hx, hax, hxb⟩ := hn.exists_between hab
    have hle : 0 ≤ derivWithin f (Icc a b) x := hi.derivWithin_nonneg
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds hax hxb)] at hle
    exact (show deriv f x < 0 from hx).not_ge hle
  · obtain ⟨x, hx, hax, hxb⟩ := hp.exists_between hab
    have hle : derivWithin f (Icc a b) x ≤ 0 := ha.derivWithin_nonpos
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds hax hxb)] at hle
    exact (show 0 < deriv f x from hx).not_ge hle

abbrev ExistsDifferentiableNowhereMonotonicPompeiuSum := p448_l23_pompeiu

end Bruckner.ElementaryRealAnalysis.Chapter07
