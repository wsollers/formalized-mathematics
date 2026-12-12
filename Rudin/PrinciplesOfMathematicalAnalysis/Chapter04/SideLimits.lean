import Rudin.PrinciplesOfMathematicalAnalysis.Chapter04.Oscillation

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter04
open Filter Topology Set
variable {X Y Z : Type*} [MetricSpace X] [MetricSpace Y] [MetricSpace Z]

open Rudin.PrinciplesOfMathematicalAnalysis.Chapter02
open Rudin.PrinciplesOfMathematicalAnalysis.Chapter03

def discontinuity (E : Set X) (f : X → Y) (p : X) : Prop :=
  p ∈ E ∧ ¬definition_4_5 E f p
abbrev DiscontinuityAtMember := @discontinuity

variable {a b x q : ℝ} {f : ℝ → ℝ}

def definition_4_25 (E : Set ℝ) (f : ℝ → ℝ) (x q : ℝ) : Prop :=
  ∀ u : ℕ → ℝ, (∀ n, u n ∈ E) → definition_3_1 u x → definition_3_1 (f ∘ u) q
abbrev SequentialSideLimit := @definition_4_25

theorem helper_side_iff {E : Set ℝ} :
    definition_4_25 E f x q ↔ Tendsto f (𝓝[E] x) (𝓝 q) := by
  simp only [definition_4_25, helper_limit_iff]
  constructor
  · intro h
    apply tendsto_iff_seq_tendsto.mpr
    intro u hu
    obtain ⟨ht, he⟩ := tendsto_nhdsWithin_iff.mp hu
    obtain ⟨N, hN⟩ := eventually_atTop.1 he
    apply (tendsto_add_atTop_iff_nat N).mp
    exact h (fun n => u (n + N)) (fun n => hN _ (Nat.le_add_left N n))
      (ht.comp (tendsto_add_atTop_nat N))
  exact fun h u hu ht => h.comp (tendsto_nhdsWithin_iff.mpr ⟨ht, Eventually.of_forall hu⟩)
abbrev SequentialSideLimitFilterCriterion := @helper_side_iff

theorem definition_4_25_right (h : x < b) :
    definition_4_25 (Ioo x b) f x q ↔ Tendsto f (𝓝[>] x) (𝓝 q) := by
  rw [helper_side_iff, nhdsWithin_Ioo_eq_nhdsGT h]
abbrev RightLimitIncludingLeftEndpoint := @definition_4_25_right

theorem definition_4_25_left (h : a < x) :
    definition_4_25 (Ioo a x) f x q ↔ Tendsto f (𝓝[<] x) (𝓝 q) := by
  rw [helper_side_iff, nhdsWithin_Ioo_eq_nhdsLT h]
abbrev LeftLimitIncludingRightEndpoint := @definition_4_25_left

theorem definition_4_25_both (hx : x ∈ Ioo a b) :
    definition_4_1 (Ioo a b) f x q ↔
      definition_4_25 (Ioo a x) f x q ∧ definition_4_25 (Ioo x b) f x q := by
  have he : Ioo a b \ {x} = Ioo a x ∪ Ioo x b := by
    ext y
    simp only [Set.mem_sdiff, mem_singleton_iff, mem_Ioo, mem_union]
    constructor
    · rintro ⟨⟨h, k⟩, ne⟩
      exact (lt_or_gt_of_ne ne).imp (fun l => ⟨h, l⟩) (fun l => ⟨l, k⟩)
    rintro (⟨h,k⟩ | ⟨h,k⟩)
    · exact ⟨⟨h, k.trans hx.2⟩, k.ne⟩
    exact ⟨⟨hx.1.trans h, k⟩, h.ne'⟩
  rw [helper_punctured_iff, helper_limit_point_iff, accPt_principal_iff_nhdsWithin,
    he, nhdsWithin_union, helper_side_iff, helper_side_iff,
    nhdsWithin_Ioo_eq_nhdsLT hx.1, nhdsWithin_Ioo_eq_nhdsGT hx.2, nhdsLT_sup_nhdsGT]
  rw [and_iff_right (inferInstance : (𝓝[≠] x).NeBot), ← nhdsLT_sup_nhdsGT, tendsto_sup]
abbrev TwoSidedLimitExactlyMatchingSideLimits := @definition_4_25_both

def definition_4_26 (f : ℝ → ℝ) (x : ℝ) : Prop :=
  ¬ContinuousAt f x ∧ (∃ l, Tendsto f (𝓝[<] x) (𝓝 l)) ∧
    (∃ r, Tendsto f (𝓝[>] x) (𝓝 r))
abbrev FirstKindDiscontinuity := @definition_4_26

def definition_4_26_second (f : ℝ → ℝ) (x : ℝ) : Prop :=
  ¬ContinuousAt f x ∧ ¬definition_4_26 f x
abbrev SecondKindDiscontinuity := @definition_4_26_second

theorem definition_4_26_cases (h : definition_4_26 f x) :
    ∃ l r, Tendsto f (𝓝[<] x) (𝓝 l) ∧ Tendsto f (𝓝[>] x) (𝓝 r) ∧
      (l ≠ r ∨ (l = r ∧ l ≠ f x)) := by
  obtain ⟨hn, ⟨l, hl⟩, ⟨r, hr⟩⟩ := h
  refine ⟨l, r, hl, hr, or_iff_not_imp_left.mpr fun he => ?_⟩
  have e := not_not.mp he
  refine ⟨e, fun hval => hn ?_⟩
  subst r
  rw [hval] at hl hr
  apply continuousAt_iff_continuous_left'_right'.mpr
  exact ⟨hl, hr⟩
abbrev SimpleDiscontinuityIsJumpOrRemovable := @definition_4_26_cases

end Rudin.PrinciplesOfMathematicalAnalysis.Chapter04
