import Bruckner.ElementaryRealAnalysis.Chapter04.CantorGaps
import Bruckner.ElementaryRealAnalysis.Chapter04.CountableCantor
import Bruckner.ElementaryRealAnalysis.Chapter06.CantorGeometry

/-! ## §6.5.2 · Ternary addresses (PDF 389)

Digit `n` is the book's digit `a_{n+1}`. A word of length `n` addresses a
gap cut at step `n+1`; its endpoints are not part of the open gap.
-/

namespace Bruckner.ElementaryRealAnalysis.Chapter06

open Chapter04 Real Set

noncomputable section

theorem p389_l09 (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
    ∃ a : ℕ → Fin 3, ofDigits a = x ∧
      HasSum (fun i => ((a i).val : ℝ) / 3 ^ (i + 1)) x :=
  note_4_3_23.1 x hx

abbrev ClosedUnitIntervalTernaryExpansion := p389_l09

theorem cantorGapBounds (w : List Bool) :
    0 < cantorGapPoint w (1 / 3) ∧
    cantorGapPoint w (1 / 3) < cantorGapPoint w (2 / 3) ∧
    cantorGapPoint w (2 / 3) < 1 := by
  induction w with
  | nil => norm_num [cantorGapPoint]
  | cons b w ih =>
    obtain ⟨hl, hm, hr⟩ := ih
    cases b <;> simp only [cantorGapPoint, Bool.false_eq_true, ↓reduceIte] <;>
      refine ⟨by linarith, by linarith, by linarith⟩

abbrev CantorGapBounds := cantorGapBounds

def cantorArithmeticEndpoints : Set ℝ :=
  {x | ∃ w : List Bool, x = cantorGapPoint w (1 / 3) ∨ x = cantorGapPoint w (2 / 3)}

abbrev CantorArithmeticEndpoints := cantorArithmeticEndpoints

theorem p389_l30_endpoints : CantorComplementaryEndpoints = CantorArithmeticEndpoints := by
  ext x
  constructor
  · intro hx
    obtain ⟨J, hJ, hxJ⟩ := mem_iUnion₂.mp hx
    change J ∈ connectedComponentIn CantorGapOpenSet '' CantorGapOpenSet at hJ
    rw [exercise_4_3_23_a.2] at hJ
    obtain ⟨w, rfl⟩ := hJ
    rw [CantorGapInterval, cantorGapInterval, frontier_Ioo (cantorGapBounds w).2.1,
      mem_insert_iff, mem_singleton_iff] at hxJ
    exact ⟨w, hxJ⟩
  · rintro ⟨w, rfl | rfl⟩
    · exact (p387_l22.2 w).1
    · exact (p387_l22.2 w).2

abbrev ComplementaryEndpointsByTernaryAddress := p389_l30_endpoints

theorem p389_l30 (w : List Bool) (a : ℕ → Fin 3) :
    (ofDigits a = cantorGapPoint w (1 / 3) ↔
      a = CantorGapDigits w (TernaryStart 0 (fun _ => 2)) ∨
      a = CantorGapDigits w (TernaryStart 1 (fun _ => 0))) ∧
    (ofDigits a = cantorGapPoint w (2 / 3) ↔
      a = CantorGapDigits w (TernaryStart 2 (fun _ => 0)) ∨
      a = CantorGapDigits w (TernaryStart 1 (fun _ => 2))) := by
  have h := (cantorGapBounds w).2.1
  simpa only [CantorGapInterval, cantorGapInterval, csInf_Ioo h, csSup_Ioo h] using
    exercise_4_3_23_b w a

abbrev GapEndpointTernaryAlternatives := p389_l30

theorem p389_l11 :
    ofDigits (TernaryStart 1 (fun _ => 0)) = 1 / 3 ∧
    ofDigits (TernaryStart 0 (fun _ => 2)) = 1 / 3 ∧
    TernaryStart 1 (fun _ => 0) ≠ TernaryStart 0 (fun _ => 2) := by
  refine ⟨(p389_l30 [] _).1.mpr (Or.inr rfl), note_4_3_23.2.1, ?_⟩
  intro h
  exact (by decide : (1 : Fin 3) ≠ 0) (congrFun h 0)

abbrev OneThirdHasTwoTernaryExpansions := p389_l11

theorem p389_l13 (a : ℕ → Fin 3) (ha : ofDigits a ∈ Ioo (1 / 3 : ℝ) (2 / 3)) :
    a 0 = 1 :=
  note_4_3_23.2.2.2.1 a ha

abbrev FirstGapForcesFirstOne := p389_l13

theorem ternaryHeadValue (a : ℕ → Fin 3) :
    ofDigits a = ((a 0).val + ofDigits (fun i => a (i + 1))) / 3 := by
  rw [ofDigits_eq_sum_add_ofDigits a 1]
  simp only [Finset.range_one, Finset.sum_singleton, ofDigitsTerm, zero_add,
    Nat.cast_ofNat, pow_one]
  ring

abbrev TernaryHeadValue := ternaryHeadValue

private lemma address_forces_one (w : List Bool) (a : ℕ → Fin 3)
    (ha : ofDigits a ∈ CantorGapInterval w) : a w.length = 1 := by
  induction w generalizing a with
  | nil => exact p389_l13 a ha
  | cons b w ih =>
    apply ih (fun i => a (i + 1))
    obtain ⟨hl, _, hr⟩ := cantorGapBounds w
    have h₀ := ofDigits_nonneg (fun i => a (i + 1))
    have h₁ := ofDigits_le_one (fun i => a (i + 1))
    rw [ternaryHeadValue a] at ha
    rcases (show ∀ d : Fin 3, d = 0 ∨ d = 1 ∨ d = 2 by decide) (a 0) with h | h | h <;>
      cases b <;> norm_num [CantorGapInterval, cantorGapInterval, cantorGapPoint, h] at ha ⊢ <;>
      obtain ⟨hu, hv⟩ := ha <;> constructor <;> linarith

theorem p389_l26 (n : ℕ) (a : ℕ → Fin 3)
    (ha : ofDigits a ∈ preCantorSet n \ preCantorSet (n + 1)) : a n = 1 := by
  rw [← (p257_l15 n).2.2.2.2] at ha
  obtain ⟨J, ⟨⟨w, hw⟩, rfl⟩, hv⟩ := mem_sUnion.mp ha
  simpa only [hw] using address_forces_one w a hv

abbrev StageOfDeletionForcesTernaryOne := p389_l26

theorem p389_l14 (a : ℕ → Fin 3)
    (ha : ofDigits a ∈ Ioo (1 / 9 : ℝ) (2 / 9) ∪ Ioo (7 / 9) (8 / 9)) : a 1 = 1 := by
  apply p389_l26 1 a
  rw [← (p257_l15 1).2.2.2.2, exercise_4_3_23_d.2.1, sUnion_insert, sUnion_singleton]
  exact ha

abbrev SecondGapsForceSecondOne := p389_l14

theorem p389_l27 (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
    x ∈ CantorGapOpenSet ↔ ∀ a : ℕ → Fin 3, ofDigits a = x → ∃ i, a i = 1 :=
  note_4_3_23.2.2.2.2 x hx

abbrev EveryExpansionOfDeletedPointContainsOne := p389_l27

private lemma first_one_in_survivor (a : ℕ → Fin 3) (ha : ofDigits a ∈ cantorSet)
    (hn : a 0 = 1) : ofDigits a ∈ CantorArithmeticEndpoints := by
  refine ⟨[], ?_⟩
  have he := ternaryHeadValue a
  norm_num [hn] at he
  have hl := ofDigits_nonneg (fun i => a (i + 1))
  have hr := ofDigits_le_one (fun i => a (i + 1))
  rw [cantorSet_eq_union_halves] at ha
  rcases ha with ⟨t, ht, heq⟩ | ⟨t, ht, heq⟩
  · exact Or.inl (by rw [cantorGapPoint]; linarith [(cantorSet_subset_unitInterval ht).2])
  · exact Or.inr (by rw [cantorGapPoint]; linarith [(cantorSet_subset_unitInterval ht).1])

private lemma one_in_survivor (a : ℕ → Fin 3) (ha : ofDigits a ∈ cantorSet)
    (n : ℕ) (hn : a n = 1) : ofDigits a ∈ CantorArithmeticEndpoints := by
  induction n generalizing a with
  | zero => exact first_one_in_survivor a ha hn
  | succ n ih =>
    let u := fun i => a (i + 1)
    have he : ofDigits a = ((a 0).val + ofDigits u) / 3 := ternaryHeadValue a
    have hl := ofDigits_nonneg u
    have hr := ofDigits_le_one u
    rcases (show ∀ d : Fin 3, d = 0 ∨ d = 1 ∨ d = 2 by decide) (a 0) with h | h | h
    · norm_num [h] at he
      rw [cantorSet_eq_union_halves] at ha
      rcases ha with ⟨t, ht, heq⟩ | ⟨t, ht, heq⟩
      · have hu : ofDigits u ∈ cantorSet := (show t = ofDigits u by linarith) ▸ ht
        obtain ⟨w, hw⟩ := ih u hu hn
        refine ⟨false :: w, ?_⟩
        simp only [cantorGapPoint, Bool.false_eq_true, ↓reduceIte, zero_add]
        exact hw.imp (fun e => by linarith) (fun e => by linarith)
      · linarith [(cantorSet_subset_unitInterval ht).1]
    · exact first_one_in_survivor a ha h
    · norm_num [h] at he
      rw [cantorSet_eq_union_halves] at ha
      rcases ha with ⟨t, ht, heq⟩ | ⟨t, ht, heq⟩
      · linarith [(cantorSet_subset_unitInterval ht).2]
      · have hu : ofDigits u ∈ cantorSet := (show t = ofDigits u by linarith) ▸ ht
        obtain ⟨w, hw⟩ := ih u hu hn
        refine ⟨true :: w, ?_⟩
        simp only [cantorGapPoint, ↓reduceIte]
        exact hw.imp (fun e => by linarith) (fun e => by linarith)

theorem p389_l31 (x : ℝ) (hx : x ∈ cantorSet \ CantorComplementaryEndpoints) :
    (∀ n : ℕ, x ∉ preCantorSet n \ preCantorSet (n + 1)) ∧
    ∀ a : ℕ → Fin 3, ofDigits a = x → ∀ i, a i = 0 ∨ a i = 2 := by
  rw [p389_l30_endpoints] at hx
  refine ⟨fun n h => h.2 (mem_iInter.mp hx.1 (n + 1)), ?_⟩
  rintro a rfl i
  have h : a i ≠ 1 := fun e => hx.2 (one_in_survivor a hx.1 i e)
  exact (show ∀ d : Fin 3, d ≠ 1 → d = 0 ∨ d = 2 by decide) _ h

abbrev NonendpointSurvivorsUseOnlyZeroAndTwo := p389_l31

theorem p389_l35 :
    cantorSet = {x | ∃ a : ℕ → Fin 3, (∀ i, a i = 0 ∨ a i = 2) ∧ ofDigits a = x} :=
  Set.ext note_4_6_5

abbrev ArithmeticDescriptionOfCantorSet := p389_l35

theorem p389_l38 : ¬ cantorSet.Countable := exercise_4_6_5.2

abbrev ArithmeticCantorSetUncountable := p389_l38

end

end Bruckner.ElementaryRealAnalysis.Chapter06
