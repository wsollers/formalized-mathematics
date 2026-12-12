import Rudin.PrinciplesOfMathematicalAnalysis.Chapter04.Continuity

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter04
open Filter Topology Set
variable {X Y Z : Type*} [MetricSpace X] [MetricSpace Y] [MetricSpace Z]

variable {E : Set ℝ}

theorem helper_uniform_bounded (hE : Bornology.IsBounded E) {f : E → ℝ}
    (hf : UniformContinuous f) : definition_4_13 f := by
  have hc : IsCompact (closure E) :=
    Metric.isCompact_iff_isClosed_bounded.mpr ⟨isClosed_closure, hE.closure⟩
  have ht : TotallyBounded (univ : Set E) := by
    apply (totallyBounded_image_iff isUniformEmbedding_subtype_val.isUniformInducing).mp
    simpa using (hc.totallyBounded.subset (subset_closure : E ⊆ closure E))
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp (ht.image hf).isBounded
  exact ⟨M, fun x => hM _ ⟨x, mem_univ _, rfl⟩⟩
abbrev UniformMapOnBoundedRealSetIsBounded := @helper_uniform_bounded

theorem theorem_4_20_reciprocal {a : ℝ} (ha : a ∈ closure E) (hn : a ∉ E) :
    Continuous (fun x : E => 1 / ((x : ℝ) - a)) ∧
    ¬definition_4_13 (fun x : E => 1 / ((x : ℝ) - a)) := by
  have hne : ∀ x : E, (x : ℝ) - a ≠ 0 :=
    fun x => sub_ne_zero.mpr (fun e => hn (e ▸ x.property))
  refine ⟨continuous_const.div (continuous_subtype_val.sub continuous_const) hne, ?_⟩
  rintro ⟨M, hM⟩
  obtain ⟨x, hx, hd⟩ := Metric.mem_closure_iff.mp ha (1 / (|M| + 1)) (by positivity)
  rw [dist_comm, Real.dist_eq] at hd
  have hp := abs_pos.mpr (hne ⟨x, hx⟩)
  have H := hM ⟨x, hx⟩
  change ‖1 / (x - a)‖ ≤ M at H
  rw [Real.norm_eq_abs, abs_div, abs_one] at H
  exact (not_lt.mpr (H.trans (le_abs_self M))) (lt_of_lt_of_le
    (show |M| < |M| + 1 by linarith) (le_of_lt (by
      rw [lt_div_iff₀ hp, mul_comm]
      exact (lt_div_iff₀ (by positivity : 0 < |M| + 1)).mp hd)))
abbrev ReciprocalAtMissingClosurePoint := @theorem_4_20_reciprocal

theorem theorem_4_20_normalize {f : X → ℝ} (hf : Continuous f) (hu : ¬definition_4_13 f) :
    let g := fun x => f x ^ 2 / (1 + f x ^ 2)
    Continuous g ∧ (∀ x, 0 ≤ g x ∧ g x < 1) ∧ IsLUB (range g) 1 := by
  intro g
  have h : ∀ x, 0 ≤ g x ∧ g x < 1 := by
    intro x
    dsimp [g]
    exact ⟨by positivity, (div_lt_one (by positivity)).mpr (by linarith)⟩
  refine ⟨(hf.pow 2).div (continuous_const.add (hf.pow 2)) (fun x => by positivity),
    h, fun _ ⟨x, hx⟩ => hx ▸ (h x).2.le, ?_⟩
  intro b hb
  by_contra! hlt
  apply hu
  refine ⟨Real.sqrt (1 / (1 - b)), fun x => ?_⟩
  rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  rw [le_div_iff₀ (by linarith : 0 < 1 - b)]
  have H : f x ^ 2 / (1 + f x ^ 2) ≤ b := hb (mem_range_self x)
  linarith [(div_le_iff₀ (by positivity : 0 < 1 + f x ^ 2)).mp H]
abbrev NormalizedSquareHasUnattainedSupremum := @theorem_4_20_normalize

theorem theorem_4_20 (h : ¬IsCompact E) :
    (∃ f : E → ℝ, Continuous f ∧ ¬definition_4_13 f ∧
      (Bornology.IsBounded E → ¬UniformContinuous f)) ∧
    ∃ g : E → ℝ, Continuous g ∧ definition_4_13 g ∧ ¬∃ p, ∀ x, g x ≤ g p := by
  have hu : ∃ f : E → ℝ, Continuous f ∧ ¬definition_4_13 f := by
    by_cases hb : Bornology.IsBounded E
    · have hn : ¬closure E ⊆ E :=
        fun hs => h (Metric.isCompact_iff_isClosed_bounded.mpr
          ⟨(closure_eq_iff_isClosed.mp (Subset.antisymm hs subset_closure)), hb⟩)
      obtain ⟨a, ha, hn⟩ := not_subset.mp hn
      exact ⟨_, theorem_4_20_reciprocal ha hn⟩
    refine ⟨Subtype.val, continuous_subtype_val, ?_⟩
    rintro ⟨M, hM⟩
    exact hb (isBounded_iff_forall_norm_le.mpr ⟨M, fun x hx => hM ⟨x, hx⟩⟩)
  obtain ⟨f, hf, hfu⟩ := hu
  obtain ⟨hc, hr, hl⟩ := theorem_4_20_normalize hf hfu
  refine ⟨⟨f, hf, hfu, fun hb huc => hfu (helper_uniform_bounded hb huc)⟩,
    _, hc, ⟨1, fun x => ?_⟩, ?_⟩
  · rw [Real.norm_eq_abs, abs_of_nonneg (hr x).1]
    exact (hr x).2.le
  rintro ⟨p, hp⟩
  exact (hr p).2.not_ge (hl.2 (fun _ ⟨x, hx⟩ => hx ▸ hp x))
abbrev NoncompactCounterexamples := @theorem_4_20

theorem theorem_4_20_shifted {a : ℝ} (ha : a ∈ closure E) (hn : a ∉ E) :
    let g := fun x : E => 1 / (1 + ((x : ℝ) - a) ^ 2)
    Continuous g ∧ (∀ x, 0 < g x ∧ g x < 1) ∧ IsLUB (range g) 1 := by
  let f := fun x : E => 1 / ((x : ℝ) - a)
  obtain ⟨hc, hu⟩ := theorem_4_20_reciprocal ha hn
  have he : (fun x => f x ^ 2 / (1 + f x ^ 2)) =
      (fun x : E => 1 / (1 + ((x : ℝ) - a) ^ 2)) := by
    funext x
    have h : (x : ℝ) - a ≠ 0 := sub_ne_zero.mpr (fun e => hn (e ▸ x.property))
    dsimp [f]
    field_simp
    ring
  have H := theorem_4_20_normalize hc hu
  change Continuous (fun x => f x ^ 2 / (1 + f x ^ 2)) ∧ _ at H
  dsimp only at H ⊢
  rw [← he]
  exact ⟨H.1, fun x => ⟨by positivity, by simpa only [← congrFun he x] using (H.2.1 x).2⟩, H.2.2⟩
abbrev ShiftedInverseQuadraticAtMissingPoint := @theorem_4_20_shifted

theorem integer_uniform (f : ℤ → Y) : UniformContinuous f := by
  apply Metric.uniformContinuous_iff.mpr
  intro ε hε
  refine ⟨1, one_pos, fun x y h => ?_⟩
  rw [Int.dist_eq] at h
  have h' : |x - y| < 1 := by exact_mod_cast h
  rw [abs_lt] at h'
  have : x = y := by omega
  simpa [this] using hε
abbrev IntegerDomainUniform := @integer_uniform

end Rudin.PrinciplesOfMathematicalAnalysis.Chapter04
