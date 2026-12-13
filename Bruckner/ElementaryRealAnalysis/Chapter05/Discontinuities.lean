import Bruckner.ElementaryRealAnalysis.Chapter05.LimitBounds
import Bruckner.ElementaryRealAnalysis.Chapter05.LimitSides

/-! §5.9.1. These are discontinuities at members of the domain. A side
with no nearby points cannot witness failure of a finite limit: its
filter is bottom. This convention also handles endpoints. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter05

open Set Filter
open scoped Topology

variable {E : Set ℝ} {x : ℝ} {f : ℝ → ℝ}

def p353_l14 (f : ℝ → ℝ) (E : Set ℝ) (x : ℝ) : Prop :=
  x ∈ E ∧ x ∈ derivedSet E ∧ ∃ L : ℝ, Tendsto f (𝓝[E \ {x}] x) (𝓝 L) ∧ L ≠ f x

abbrev RemovableAt := p353_l14

def p353_l19 (f : ℝ → ℝ) (E : Set ℝ) (x : ℝ) : Prop :=
  x ∈ E ∧ ∃ d : ℝ, HasSignedJump E f x d

abbrev JumpAt := p353_l19

def p354_l04 (f : ℝ → ℝ) (E : Set ℝ) (x : ℝ) : Prop :=
  x ∈ E ∧ ((¬ ∃ R : ℝ, Tendsto f (𝓝[E ∩ Ioi x] x) (𝓝 R)) ∨
    (¬ ∃ L : ℝ, Tendsto f (𝓝[E ∩ Iio x] x) (𝓝 L)))

abbrev EssentialAt := p354_l04

theorem p353_l13 (h : ¬ ContinuousWithinAt f E x) : x ∈ derivedSet E := by
  by_contra hx
  exact h (continuousWithinAt_of_not_accPt hx)

abbrev DiscontinuityRequiresAccumulation := @p353_l13

theorem p353_l06 (hx : x ∈ E) (f : ℝ → ℝ) :
    ¬ ContinuousWithinAt f E x ↔
      (¬ ∃ L, Tendsto f (𝓝[E \ {x}] x) (𝓝 L)) ∨ RemovableAt f E x := by
  constructor
  · intro hd
    by_cases h : ∃ L, Tendsto f (𝓝[E \ {x}] x) (𝓝 L)
    · obtain ⟨L, hL⟩ := h
      refine Or.inr ⟨hx, p353_l13 hd, L, hL, ?_⟩
      rintro rfl
      exact hd (continuousWithinAt_sdiff_self.mp hL)
    · exact Or.inl h
  · intro h hc
    have ht : Tendsto f (𝓝[E \ {x}] x) (𝓝 (f x)) := continuousWithinAt_sdiff_self.mpr hc
    rcases h with hn | ⟨_, ha, L, hL, hne⟩
    · exact hn ⟨_, ht⟩
    · exact hne (theorem_5_10 ha hL ht)

abbrev DiscontinuityByMissingOrWrongLimit := @p353_l06

theorem p353_l17 (h : RemovableAt f E x) :
    ∃! L : ℝ, ContinuousWithinAt (Function.update f x L) E x := by
  obtain ⟨_, ha, L, ht, _⟩ := h
  have he (v : ℝ) : EqOn (Function.update f x v) f (E \ {x}) :=
    fun _ hy => Function.update_of_ne hy.2 v f
  have hv (v : ℝ) : ContinuousWithinAt (Function.update f x v) E x ↔
      Tendsto f (𝓝[E \ {x}] x) (𝓝 v) := by
    rw [← continuousWithinAt_sdiff_self, ContinuousWithinAt, Function.update_self]
    exact p286_l11 (he v) v
  exact ⟨L, (hv L).mpr ht, fun v h' => theorem_5_10 ha ((hv v).mp h') ht⟩

abbrev UniqueContinuousRepairAtRemovablePoint := @p353_l17

theorem p353_l28 (h : JumpAt f E x) :
    ¬ ∃ L : ℝ, Tendsto f (𝓝[E \ {x}] x) (𝓝 L) := by
  obtain ⟨_, _, hr, hl, R, L, hR, hL, hne, _⟩ := h
  haveI := hr
  haveI := hl
  rintro ⟨v, hv⟩
  obtain ⟨hvr, hvl⟩ := (LimitSides.split E x f v).mp hv
  exact hne ((tendsto_nhds_unique hR hvr).trans (tendsto_nhds_unique hvl hL))

abbrev JumpPrecludesFiniteLimit := @p353_l28

theorem p354_l06 (h : EssentialAt f E x) :
    ¬ ∃ L : ℝ, Tendsto f (𝓝[E \ {x}] x) (𝓝 L) := by
  rintro ⟨v, hv⟩
  obtain ⟨hr, hl⟩ := (LimitSides.split E x f v).mp hv
  exact h.2.elim (fun hn => hn ⟨v, hr⟩) (fun hn => hn ⟨v, hl⟩)

abbrev EssentialPointPrecludesFiniteLimit := @p354_l06

theorem p354_l11 (h : JumpAt f E x ∨ EssentialAt f E x)
    {g : ℝ → ℝ} (he : EqOn f g (E \ {x})) : ¬ ContinuousWithinAt g E x := by
  intro hg
  have ht := (p286_l11 he (g x)).mpr (continuousWithinAt_sdiff_self.mpr hg)
  exact (h.elim p353_l28 p354_l06) ⟨g x, ht⟩

abbrev ChangingOnlyTheCenterCannotRepairMissingLimit := @p354_l11

theorem p354_l12 (hx : x ∈ E) (f : ℝ → ℝ) :
    ¬ ContinuousWithinAt f E x ↔ RemovableAt f E x ∨ JumpAt f E x ∨ EssentialAt f E x := by
  rw [p353_l06 hx]
  constructor
  · rintro (hn | hm)
    · right
      by_cases hr : ∃ R, Tendsto f (𝓝[E ∩ Ioi x] x) (𝓝 R)
      · by_cases hl : ∃ L, Tendsto f (𝓝[E ∩ Iio x] x) (𝓝 L)
        · obtain ⟨R, hR⟩ := hr
          obtain ⟨L, hL⟩ := hl
          have hnr : (𝓝[E ∩ Ioi x] x).NeBot := by
            by_contra h
            refine hn ⟨L, (LimitSides.split E x f L).mpr ⟨?_, hL⟩⟩
            rw [not_neBot.mp h]
            exact tendsto_bot
          have hnl : (𝓝[E ∩ Iio x] x).NeBot := by
            by_contra h
            refine hn ⟨R, (LimitSides.split E x f R).mpr ⟨hR, ?_⟩⟩
            rw [not_neBot.mp h]
            exact tendsto_bot
          refine Or.inl ⟨hx, R - L, hnr, hnl, R, L, hR, hL, ?_, rfl⟩
          rintro rfl
          exact hn ⟨_, (LimitSides.split E x f _).mpr ⟨hR, hL⟩⟩
        · exact Or.inr ⟨hx, Or.inr hl⟩
      · exact Or.inr ⟨hx, Or.inl hr⟩
    · exact Or.inl hm
  · exact fun h => h.elim Or.inr (fun h' => Or.inl (h'.elim p353_l28 p354_l06))

abbrev DiscontinuityClassification := @p354_l12

end Bruckner.ElementaryRealAnalysis.Chapter05
