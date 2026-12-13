import Bruckner.ElementaryRealAnalysis.Chapter08.FiniteImproper
import Bruckner.ElementaryRealAnalysis.Chapter08.InfiniteImproper
import Bruckner.ElementaryRealAnalysis.Chapter08.RiemannLebesgue

/-! §8.8, Definitions 8.28–8.29. The function of the cutoff is specified
by ordinary tagged sums on *every* admissible truncation. Only after that
test can we replace the values by interval integrals. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter08

open Filter Set MeasureTheory
open scoped Topology

noncomputable section

variable {f : ℝ → ℝ} {a b I J : ℝ}

private theorem taggedCutoff_iff (f u v : ℝ → ℝ) {D : Set ℝ} {l : Filter ℝ}
    (hD : D ∈ l) (I : ℝ) :
    (∃ F : ℝ → ℝ, (∀ t ∈ D, HasRiemannIntegral f (u t) (v t) (F t)) ∧
      Tendsto F l (𝓝 I)) ↔
    (∀ t ∈ D, RiemannIntegrable f (u t) (v t)) ∧
      Tendsto (fun t => ∫ x in (u t)..(v t), f x) l (𝓝 I) := by
  constructor
  · rintro ⟨F, hF, h⟩
    refine ⟨fun t ht => ⟨F t, hF t ht⟩, h.congr' ?_⟩
    filter_upwards [hD] with t ht
    exact (theorem_8_17_value (hF t ht)).2
  · rintro ⟨hp, h⟩
    exact ⟨fun t => ∫ x in (u t)..(v t), f x,
      fun t ht => (riemannIntegral_iff (hp t ht)).mpr rfl, h⟩

theorem p550_l07 (hf : RiemannIntegrable f a b) :
    ∃ M : ℝ, ∀ x ∈ Icc a b, |f x| ≤ M := by
  obtain ⟨_, h⟩ := hf
  exact p534_l04 h

abbrev OrdinaryTaggedIntegrabilityRequiresBoundedness := @p550_l07

def definition_8_28 (f : ℝ → ℝ) (a b I : ℝ) : Prop :=
  a < b ∧
    (∀ δ ∈ Ioo 0 (b - a), ∀ M : ℝ, ∃ x ∈ Ioo a (a + δ), M < |f x|) ∧
    ∃ F : ℝ → ℝ, (∀ δ ∈ Ioo 0 (b - a), HasRiemannIntegral f (a + δ) b (F δ)) ∧
      Tendsto F (𝓝[>] 0) (𝓝 I)

abbrev HasRiemannLeftImproper := definition_8_28

abbrev definition_8_28_convergent (f : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∃ I, HasRiemannLeftImproper f a b I

abbrev RiemannLeftConverges := definition_8_28_convergent

def definition_8_28_absolute (f : ℝ → ℝ) (a b : ℝ) : Prop :=
  RiemannLeftConverges f a b ∧ RiemannLeftConverges (fun x => |f x|) a b

abbrev RiemannLeftAbsolutelyConverges := definition_8_28_absolute

theorem definition_8_28_iff :
    HasRiemannLeftImproper f a b I ↔
      a < b ∧ UnboundedFromRight f a ∧
      (∀ δ ∈ Ioo 0 (b - a), RiemannIntegrable f (a + δ) b) ∧
      Tendsto (fun δ => ∫ x in (a + δ)..b, f x) (𝓝[>] 0) (𝓝 I) := by
  refine and_congr_right fun hab => and_congr ?_ (taggedCutoff_iff f (fun δ => a + δ)
    (fun _ => b) (Ioo_mem_nhdsGT (sub_pos.mpr hab)) I)
  constructor
  · intro hu δ hδ M
    obtain ⟨ε, he, hmin⟩ := exists_between (lt_min hδ (sub_pos.mpr hab))
    obtain ⟨x, hx, hm⟩ := hu ε ⟨he, (lt_min_iff.mp hmin).2⟩ M
    exact ⟨x, ⟨hx.1, by linarith [hx.2, (lt_min_iff.mp hmin).1]⟩, hm⟩
  · exact fun hu δ hδ => hu δ hδ.1

abbrev SingularTaggedLimitByPositiveOffsets := @definition_8_28_iff

theorem p550_l22 (hf : ContinuousOn f (Ioc a b)) :
    HasRiemannLeftImproper f a b I ↔ HasSingularLeftIntegral f a b I := by
  rw [definition_8_28_iff, definition_8_10_iff]
  constructor
  · exact fun h => ⟨h.2.1, hf, h.1, h.2.2.2⟩
  · rintro ⟨hu, _, hab, h⟩
    refine ⟨hab, hu, fun δ hδ => ?_, h⟩
    exact p533_l42 (by linarith [hδ.2]) (hf.mono fun _ hx =>
      ⟨(lt_add_of_pos_right a hδ.1).trans_le hx.1, hx.2⟩)

abbrev ContinuousSingularTaggedAndCauchyLimitsAgree := @p550_l22

theorem definition_8_28_unique (hi : HasRiemannLeftImproper f a b I)
    (hj : HasRiemannLeftImproper f a b J) : I = J :=
  tendsto_nhds_unique (definition_8_28_iff.mp hi).2.2.2 (definition_8_28_iff.mp hj).2.2.2

abbrev UniqueSingularTaggedIntegral := @definition_8_28_unique

def definition_8_29 (f : ℝ → ℝ) (a I : ℝ) : Prop :=
  ∃ F : ℝ → ℝ, (∀ X ∈ Ioi a, HasRiemannIntegral f a X (F X)) ∧
    Tendsto F atTop (𝓝 I)

abbrev HasRiemannTailIntegral := definition_8_29

abbrev definition_8_29_convergent (f : ℝ → ℝ) (a : ℝ) : Prop :=
  ∃ I, HasRiemannTailIntegral f a I

abbrev RiemannTailConverges := definition_8_29_convergent

def definition_8_29_absolute (f : ℝ → ℝ) (a : ℝ) : Prop :=
  RiemannTailConverges f a ∧ RiemannTailConverges (fun x => |f x|) a

abbrev RiemannTailAbsolutelyConverges := definition_8_29_absolute

theorem definition_8_29_iff :
    HasRiemannTailIntegral f a I ↔ (∀ X : ℝ, a < X → RiemannIntegrable f a X) ∧
      Tendsto (fun X => ∫ x in a..X, f x) atTop (𝓝 I) :=
  taggedCutoff_iff f (fun _ => a) id (Ioi_mem_atTop a) I

abbrev TaggedRayLimitByFinitePrefixes := @definition_8_29_iff

theorem p551_l11 (hf : ContinuousOn f (Ici a)) :
    HasRiemannTailIntegral f a I ↔ HasCauchyTailIntegral f a I := by
  rw [definition_8_29_iff]
  exact ⟨fun h => ⟨hf, h.2⟩, fun h =>
    ⟨fun _ hx => p533_l42 hx (hf.mono Icc_subset_Ici_self), h.2⟩⟩

abbrev ContinuousRayTaggedAndCauchyLimitsAgree := @p551_l11

theorem definition_8_29_unique (hi : HasRiemannTailIntegral f a I)
    (hj : HasRiemannTailIntegral f a J) : I = J :=
  tendsto_nhds_unique (definition_8_29_iff.mp hi).2 (definition_8_29_iff.mp hj).2

abbrev UniqueTaggedRayIntegral := @definition_8_29_unique

def p551_l27 (f : ℝ → ℝ) (b I : ℝ) : Prop :=
  ∃ F : ℝ → ℝ, (∀ X ∈ Iio b, HasRiemannIntegral f X b (F X)) ∧
    Tendsto F atBot (𝓝 I)

abbrev HasRiemannLowerTailIntegral := p551_l27

theorem p551_l27_iff :
    HasRiemannLowerTailIntegral f b I ↔ (∀ X : ℝ, X < b → RiemannIntegrable f X b) ∧
      Tendsto (fun X => ∫ x in X..b, f x) atBot (𝓝 I) :=
  taggedCutoff_iff f id (fun _ => b) (Iio_mem_atBot b) I

abbrev TaggedLowerRayLimitByFiniteSuffixes := @p551_l27_iff

def p551_l28 (f : ℝ → ℝ) (I : ℝ) : Prop :=
  ∃ a L R, HasRiemannLowerTailIntegral f a L ∧ HasRiemannTailIntegral f a R ∧ L + R = I

abbrev HasRiemannWholeIntegral := p551_l28

def p551_l50_left (f : ℝ → ℝ) (a b : ℝ) : Prop :=
  a < b ∧ UnboundedFromRight f a ∧
    (∀ δ ∈ Ioo 0 (b - a), RiemannIntegrable f (a + δ) b) ∧ ¬ RiemannLeftConverges f a b

abbrev RiemannLeftDiverges := p551_l50_left

def p551_l50_tail (f : ℝ → ℝ) (a : ℝ) : Prop :=
  (∀ X : ℝ, a < X → RiemannIntegrable f a X) ∧ ¬ RiemannTailConverges f a

abbrev RiemannTailDiverges := p551_l50_tail

def p551_l51_left (f : ℝ → ℝ) (a b : ℝ) : Prop :=
  RiemannLeftConverges f a b ∧ ¬ RiemannLeftConverges (fun x => |f x|) a b

abbrev RiemannLeftConditionallyConverges := p551_l51_left

def p551_l51_tail (f : ℝ → ℝ) (a : ℝ) : Prop :=
  RiemannTailConverges f a ∧ ¬ RiemannTailConverges (fun x => |f x|) a

abbrev RiemannTailConditionallyConverges := p551_l51_tail

end
end Bruckner.ElementaryRealAnalysis.Chapter08
