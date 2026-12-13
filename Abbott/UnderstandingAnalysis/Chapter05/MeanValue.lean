import Abbott.UnderstandingAnalysis.Chapter05.Derivative
import Mathlib.Analysis.Calculus.MeanValue

namespace Abbott.UnderstandingAnalysis.Chapter05
open Set Filter Metric
open scoped Topology

variable {f g D G : ℝ → ℝ} {a b c d e L : ℝ} {A B : Set ℝ}

open scoped NNReal
def OnInterval (f D : ℝ → ℝ) (A : Set ℝ) := ∀ x ∈ A, HasDerivWithinAt f (D x) A x
theorem intervalContinuous (h : OnInterval f D A) : ContinuousOn f A :=
  fun x hx => (h x hx).continuousWithinAt
theorem intervalInterior (h : OnInterval f D A) (hs : Icc a b ⊆ A) :
    ∀ x ∈ Ioo a b, HasDerivAt f (D x) x := fun x hx =>
  (h x (hs (Ioo_subset_Icc_self hx))).hasDerivAt (mem_of_superset (Icc_mem_nhds hx.1 hx.2) hs)

theorem theorem_5_3_2 (h : a < b) (hc : ContinuousOn f (Icc a b)) (hd : ∀ x ∈ Ioo a b, HasDerivAt f (D x) x) :
    ∃ x ∈ Ioo a b, D x = (f b-f a)/(b-a) := exists_hasDerivAt_eq_slope f D h hc hd
abbrev MeanValue := @theorem_5_3_2

theorem theorem_5_3_1 (h : a < b) (hc : ContinuousOn f (Icc a b)) (hd : ∀ x ∈ Ioo a b, HasDerivAt f (D x) x)
    (he : f a = f b) : ∃ x ∈ Ioo a b, D x = 0 := by
  simpa [he] using theorem_5_3_2 h hc hd
abbrev Rolle := @theorem_5_3_1

theorem theorem_5_3_5 (h : a < b) (hc : ContinuousOn f (Icc a b)) (hd : ∀ x ∈ Ioo a b, HasDerivAt f (D x) x)
    (kc : ContinuousOn g (Icc a b)) (kd : ∀ x ∈ Ioo a b, HasDerivAt g (G x) x) :
    ∃ x ∈ Ioo a b, (g b-g a)*D x = (f b-f a)*G x :=
  exists_ratio_hasDerivAt_eq_ratio_slope f D h hc hd g G kc kd
abbrev GeneralMeanValue := @theorem_5_3_5

theorem distinctEnds (h : a < b) (hc : ContinuousOn f (Icc a b))
    (hd : ∀ x ∈ Ioo a b, HasDerivAt f (D x) x) (hn : ∀ x ∈ Ioo a b, D x ≠ 0) : f a ≠ f b := by
  intro he
  obtain ⟨x,hx,e⟩ := theorem_5_3_1 h hc hd he
  exact hn x hx e

theorem theorem_P169L021 (h : a < b) (hc : ContinuousOn f (Icc a b)) (hd : ∀ x ∈ Ioo a b, HasDerivAt f (D x) x)
    (kc : ContinuousOn g (Icc a b)) (kd : ∀ x ∈ Ioo a b, HasDerivAt g (G x) x)
    (hn : ∀ x ∈ Ioo a b, G x ≠ 0) :
    ∃ x ∈ Ioo a b, D x/G x = (f b-f a)/(g b-g a) := by
  obtain ⟨x,hx,e⟩ := theorem_5_3_5 h hc hd kc kd
  exact ⟨x,hx,(div_eq_div_iff (hn x hx) (sub_ne_zero.mpr (distinctEnds h kc kd hn).symm)).mpr
    (by linarith)⟩
abbrev MeanValueRatio := @theorem_P169L021

theorem corollary_5_3_3 [OrdConnected A] (hf : OnInterval f (fun _ => 0) A) : ∃ k, ∀ x ∈ A, f x = k := by
  rcases A.eq_empty_or_nonempty with h|⟨x,hx⟩
  · exact ⟨0,by simp [h]⟩
  have aux : ∀ y ∈ A, ∀ z ∈ A, y < z → f y = f z := by
    intro y hy z hz h
    have hs := ordConnected_iff.mp (inferInstance : OrdConnected A) y hy z hz h.le
    obtain ⟨t,_,e⟩ := theorem_5_3_2 h ((intervalContinuous hf).mono hs) ((intervalInterior hf) hs)
    exact (sub_eq_zero.mp ((div_eq_zero_iff.mp e.symm).resolve_right (sub_ne_zero.mpr h.ne'))).symm
  refine ⟨f x,fun y hy => ?_⟩
  rcases lt_trichotomy y x with h|rfl|h
  · exact aux y hy x hx h
  · rfl
  · exact (aux x hx y hy h).symm
abbrev ZeroDerivativeConstant := @corollary_5_3_3

theorem corollary_5_3_4 [OrdConnected A] (hf : OnInterval f D A) (hg : OnInterval g D A) :
    ∃ k, ∀ x ∈ A, f x = g x+k := by
  obtain ⟨k,h⟩ := corollary_5_3_3 (A := A) (f := f-g) (fun x hx => by
    simpa using (hf x hx).sub (hg x hx))
  exact ⟨k,fun x hx => by have := h x hx; simp at this; linarith⟩
abbrev EqualDerivatives := @corollary_5_3_4

theorem exercise_5_3_1_a (h : OnInterval f D (Icc a b)) (hc : ContinuousOn D (Icc a b)) :
    ∃ K : ℝ≥0, LipschitzOnWith K f (Icc a b) := by
  obtain ⟨K,hK⟩ := (isCompact_Icc.image_of_continuousOn hc.nnnorm).bddAbove
  exact ⟨K,(convex_Icc _ _).lipschitzOnWith_of_nnnorm_hasDerivWithin_le h
    fun x hx => hK (mem_image_of_mem _ hx)⟩
abbrev CompactDerivativeBound := @exercise_5_3_1_a

theorem exercise_5_3_1_b (hab : a ≤ b) (h : OnInterval f D (Icc a b)) (hc : ContinuousOn D (Icc a b))
    (hb : ∀ x ∈ Icc a b, |D x| < 1) : ∃ K : ℝ≥0, K < 1 ∧ LipschitzOnWith K f (Icc a b) := by
  obtain ⟨x,hx,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab) hc.nnnorm
  refine ⟨‖D x‖₊,?_,(convex_Icc _ _).lipschitzOnWith_of_nnnorm_hasDerivWithin_le h
    fun y hy => hm hy⟩
  exact_mod_cast (show ‖D x‖ < 1 by simpa [Real.norm_eq_abs] using hb x hx)
abbrev CompactContraction := @exercise_5_3_1_b

theorem exercise_5_3_2 [OrdConnected A] (h : OnInterval f D A) (hn : ∀ x ∈ A, D x ≠ 0) :
    InjOn f A ∧ Function.Injective (fun x : ℝ => x^3) ∧ deriv (fun x : ℝ => x^3) 0 = 0 := by
  refine ⟨?_,(Odd.strictMono_pow (by decide : Odd 3)).injective,by
    simp⟩
  have aux : ∀ x ∈ A, ∀ y ∈ A, x < y → f x ≠ f y := by
    intro x hx y hy hxy
    have hs := ordConnected_iff.mp (inferInstance : OrdConnected A) x hx y hy hxy.le
    exact distinctEnds hxy ((intervalContinuous h).mono hs) ((intervalInterior h) hs) fun z hz => hn z (hs (Ioo_subset_Icc_self hz))
  intro x hx y hy e
  exact le_antisymm (le_of_not_gt fun k => aux y hy x hx k e.symm)
    (le_of_not_gt fun k => aux x hx y hy k e)
abbrev NonzeroDerivativeInjective := @exercise_5_3_2

theorem exercise_5_3_7 [OrdConnected A] (h : OnInterval f D A) (hn : ∀ x ∈ A, D x ≠ 1)
    (ha : a ∈ A) (hb : b ∈ A) (ea : f a = a) (eb : f b = b) : a = b := by
  have t : OnInterval (fun x => f x-x) (fun x => D x-1) A :=
    fun x hx => (h x hx).sub (hasDerivWithinAt_id _ _)
  exact (exercise_5_3_2 t (fun x hx => sub_ne_zero.mpr (hn x hx))).1 ha hb (by simp [ea,eb])
abbrev FixedPointUniqueness := @exercise_5_3_7

theorem exercise_5_3_5_a (h : a < b) (hc : ContinuousOn f (Icc a b)) (hd : ∀ x ∈ Ioo a b, HasDerivAt f (D x) x)
    (kc : ContinuousOn g (Icc a b)) (kd : ∀ x ∈ Ioo a b, HasDerivAt g (G x) x) :
    ∃ x ∈ Ioo a b, (f b-f a)*G x-(g b-g a)*D x = 0 :=
  theorem_5_3_1 (f := fun x => (f b-f a)*g x-(g b-g a)*f x) h
    ((continuousOn_const.mul kc).sub (continuousOn_const.mul hc))
    (fun x hx => ((kd x hx).const_mul _).sub ((hd x hx).const_mul _)) (by ring)
abbrev CauchyAuxiliary := @exercise_5_3_5_a

theorem exercise_5_3_5_b (h : a < b) (hf : OnInterval f D (Icc a b)) (hg : OnInterval g G (Icc a b)) :
    ∃ x ∈ Ioo a b, (f b-f a)*G x-(g b-g a)*D x = 0 :=
  exercise_5_3_5_a h (intervalContinuous hf) ((intervalInterior hf) Subset.rfl) (intervalContinuous hg) ((intervalInterior hg) Subset.rfl)
abbrev ParallelChordTangent := @exercise_5_3_5_b

theorem theorem_5_3_6 {l : Filter ℝ} (hf : ∀ᶠ x in 𝓝[≠] a, HasDerivAt f (D x) x)
    (hg : ∀ᶠ x in 𝓝[≠] a, HasDerivAt g (G x) x) (hn : ∀ᶠ x in 𝓝[≠] a, G x ≠ 0)
    (u : Tendsto f (𝓝[≠] a) (𝓝 0)) (v : Tendsto g (𝓝[≠] a) (𝓝 0))
    (w : Tendsto (fun x => D x/G x) (𝓝[≠] a) l) : Tendsto (fun x => f x/g x) (𝓝[≠] a) l :=
  HasDerivAt.lhopital_zero_nhdsNE hf hg hn u v w
abbrev ZeroOverZero := @theorem_5_3_6

theorem definition_5_3_7 : Tendsto f (𝓝[A \ {a}] a) atTop ↔ ∀ M : ℝ, ∃ δ > 0, ∀ x ∈ A \ {a},
    |x-a| < δ → M ≤ f x := by
  rw [Filter.tendsto_atTop]
  apply forall_congr'
  intro M
  constructor
  · intro h
    obtain ⟨δ,hd,ht⟩ := Metric.mem_nhdsWithin_iff.mp h
    exact ⟨δ,hd,fun x hx hδ => ht ⟨by rwa [mem_ball,Real.dist_eq],hx⟩⟩
  · rintro ⟨δ,hd,ht⟩
    exact Metric.mem_nhdsWithin_iff.mpr ⟨δ,hd,fun x hx => ht x hx.2 (by rw [← Real.dist_eq]; exact hx.1)⟩
abbrev InfiniteLimit := @definition_5_3_7

theorem exercise_5_3_11_a {l : Filter ℝ} (h : Convex ℝ A)
    (hf : OnInterval f D (A \ {a})) (hg : OnInterval g G (A \ {a}))
    (hn : ∀ x ∈ A \ {a}, G x ≠ 0) (u : Tendsto f (𝓝[A \ {a}] a) (𝓝 0))
    (v : Tendsto g (𝓝[A \ {a}] a) (𝓝 0))
    (w : Tendsto (fun x => D x/G x) (𝓝[A \ {a}] a) l) :
    Tendsto (fun x => f x/g x) (𝓝[A \ {a}] a) l :=
  HasDerivWithinAt.lhopital_zero_nhdsWithin_convex h
    (eventually_mem_nhdsWithin.mono hf) (eventually_mem_nhdsWithin.mono hg)
    (eventually_mem_nhdsWithin.mono hn) u v w
abbrev IntervalHospital := @exercise_5_3_11_a

theorem exercise_5_3_11_b (hf : ∀ᶠ x in 𝓝[≠] a, HasDerivAt f (D x) x)
    (hg : ∀ᶠ x in 𝓝[≠] a, HasDerivAt g (G x) x) (hn : ∀ᶠ x in 𝓝[≠] a, G x ≠ 0)
    (u : Tendsto f (𝓝[≠] a) (𝓝 0)) (v : Tendsto g (𝓝[≠] a) (𝓝 0))
    (w : Tendsto (fun x => D x/G x) (𝓝[≠] a) atTop) :
    Tendsto (fun x => f x/g x) (𝓝[≠] a) atTop := theorem_5_3_6 hf hg hn u v w
abbrev InfiniteDerivativeRatio := @exercise_5_3_11_b

theorem exercise_5_3_8 (h : ContinuousAt f a) (hd : ∀ᶠ x in 𝓝[≠] a, HasDerivAt f (D x) x)
    (ht : Tendsto D (𝓝[≠] a) (𝓝 L)) : HasDerivAt f L a := by
  rw [theorem_P156L012]
  apply theorem_5_3_6 (D := D) (G := fun _ => 1)
  · filter_upwards [hd] with x hx using hx.sub_const _
  · exact Eventually.of_forall fun x => (hasDerivAt_id x).sub_const _
  · exact Eventually.of_forall fun _ => one_ne_zero
  · simpa using (h.tendsto.sub_const (f a)).mono_left (nhdsWithin_le_nhds (s := {a}ᶜ))
  · simpa using ((show Tendsto (fun x : ℝ => x) (𝓝 a) (𝓝 a) from tendsto_id).sub_const a).mono_left (nhdsWithin_le_nhds (s := {a}ᶜ))
  · simpa
abbrev RemovableDerivative := @exercise_5_3_8

theorem exercise_5_2_9_c (h : HasDerivAt f d a) (hd : ∀ᶠ x in 𝓝[≠] a, HasDerivAt f (D x) x)
    (ht : Tendsto D (𝓝[≠] a) (𝓝 L)) : L = d :=
  (exercise_5_3_8 h.continuousAt hd ht).unique h
abbrev LimitOfDerivative := @exercise_5_2_9_c

theorem exercise_5_3_9 (h : HasDerivAt f d a) (k : HasDerivAt g e a) (hf : f a = 0) (hg : g a = 0) (he : e ≠ 0) :
    Tendsto (fun x => f x/g x) (𝓝[≠] a) (𝓝 (d/e)) := by
  refine ((theorem_P156L012.mp h).div (theorem_P156L012.mp k) he).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [Pi.div_apply,hf,hg,sub_zero,sub_zero,div_div_div_cancel_right₀ (sub_ne_zero.mpr (show x ≠ a from hx))]
abbrev SimpleRatio := @exercise_5_3_9

end Abbott.UnderstandingAnalysis.Chapter05
