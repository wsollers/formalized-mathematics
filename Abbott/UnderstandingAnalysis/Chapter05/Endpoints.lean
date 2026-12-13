import Abbott.UnderstandingAnalysis.Chapter05.MeanValue

namespace Abbott.UnderstandingAnalysis.Chapter05
open Set Filter Metric
open scoped Topology

variable {f g D G : ℝ → ℝ} {a b c d e L : ℝ} {A B : Set ℝ}

theorem exercise_5_2_6_a_within : HasDerivWithinAt f d A c ↔
    Tendsto (fun h => (f (c+h)-f c)/h) (𝓝[{h | c+h ∈ A ∧ h ≠ 0}] 0) (𝓝 d) := by
  rw [definition_5_2_1,Metric.tendsto_nhdsWithin_nhds,Metric.tendsto_nhdsWithin_nhds]
  constructor
  · intro h ε he
    obtain ⟨δ,hd,u⟩ := h ε he
    refine ⟨δ,hd,fun {t} ht p => ?_⟩
    have q : c+t ∈ A \ {c} := ⟨ht.1,by simpa using ht.2⟩
    simpa using u q (by simpa [Real.dist_eq] using p)
  intro h ε he
  obtain ⟨δ,hd,u⟩ := h ε he
  refine ⟨δ,hd,fun {x} hx p => ?_⟩
  have q : x-c ∈ {t | c+t ∈ A ∧ t ≠ 0} :=
    ⟨by simpa using hx.1,sub_ne_zero.mpr hx.2⟩
  simpa using u q (by simpa [Real.dist_eq] using p)
abbrev RelativeShiftedQuotient := @exercise_5_2_6_a_within

theorem exercise_5_3_8_within (h : Convex ℝ A) (hc : ContinuousWithinAt f A a)
    (hd : OnInterval f D (A \ {a})) (ht : Tendsto D (𝓝[A \ {a}] a) (𝓝 L)) :
    HasDerivWithinAt f L A a := by
  rw [definition_5_2_1]
  refine exercise_5_3_11_a (f := fun x => f x-f a) (g := fun x => x-a) (D := D)
    (G := fun _ => 1) h (fun x hx => (hd x hx).sub_const _)
    (fun x _ => ((hasDerivAt_id' x).sub_const a).hasDerivWithinAt) (fun _ _ => one_ne_zero) ?_ ?_ ?_
  · simpa using ((hc.mono (sdiff_subset (t := {a}))).tendsto.sub_const (f a))
  · simpa using (show Tendsto (fun x => x) (𝓝[A \ {a}] a) (𝓝 a) from nhdsWithin_le_nhds).sub_const a
  · simpa using ht
abbrev RelativeRemovableDerivative := @exercise_5_3_8_within

theorem exercise_5_2_9_c_within (h : Convex ℝ A) (ha : UniqueDiffWithinAt ℝ A a) (hd : OnInterval f D A)
    (hp : a ∈ A) (ht : Tendsto D (𝓝[A \ {a}] a) (𝓝 L)) : L = D a :=
  ((exercise_5_3_8_within h (hd a hp).continuousWithinAt
    (fun x hx => (hd x hx.1).mono sdiff_subset) ht).derivWithin ha).symm.trans ((hd a hp).derivWithin ha)
abbrev RelativeDerivativeLimit := @exercise_5_2_9_c_within

end Abbott.UnderstandingAnalysis.Chapter05
