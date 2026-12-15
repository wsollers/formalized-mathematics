import Bartle.RealAnalysis.Chapter01.Finite
import Bartle.RealAnalysis.Chapter01.Induction
import Bartle.RealAnalysis.Chapter01.MapExercises
import Mathlib.Data.Fin.SuccPred

/-! Appendix B, pp. 343–344. In `Fin n`, the last index has book label `n`. -/
namespace Bartle.RealAnalysis.AppendixB

open Chapter01 Function Set

variable {m n k : ℕ}

theorem p355_l26 (f : Fin m → Fin 1) : ∀ i, (f i).val + 1 = 1 := by
  intro i
  have := (f i).isLt
  omega

theorem p355_l29_counterexample :
    ∃ P : ℕ → Prop, P 1 ∧ (∀ k, 1 < k → P k → P (k + 1)) ∧ ¬P 2 :=
  ⟨fun n => n = 1, rfl, fun k hk he => False.elim (hk.ne he.symm), by decide⟩

theorem p355_l33 (f : Fin m → Fin (k + 1)) (miss : ∀ i, f i ≠ Fin.last k) :
    ∃ g : Fin m → Fin k, (∀ i, (g i).castSucc = f i) ∧ (Injective f → Injective g) := by
  refine ⟨fun i => (f i).castPred (miss i), fun i => Fin.castSucc_castPred (f i) (miss i), ?_⟩
  exact fun hf _ _ h => hf (Fin.castPred_inj.mp h)

theorem p355_l39 (f : Fin (m + 1) → Fin (k + 1)) (p : Fin (m + 1))
    (unique : ∀ i, f i = Fin.last k ↔ i = p) :
    ∃ g : Fin m → Fin k,
      (∀ i, (g i).castSucc = if i.castSucc < p then f i.castSucc else f i.succ) ∧
      (Injective f → Injective g) := by
  have miss (i : Fin m) : f (p.succAbove i) ≠ Fin.last k :=
    fun h => Fin.succAbove_ne p i ((unique _).mp h)
  refine ⟨fun i => (f (p.succAbove i)).castPred (miss i), ?_, ?_⟩
  · intro i
    rw [Fin.castSucc_castPred, Fin.succAbove]
    split <;> rfl
  · exact fun hf _ _ h => Fin.succAbove_right_injective (hf (Fin.castPred_inj.mp h))

def NoEmbedding (n : ℕ) :=
  ∀ m, n < m → ∀ f : Fin m → Fin n, ¬Injective f

theorem p355_l29_corrected (k : ℕ) (_hk : 1 ≤ k) (ih : NoEmbedding k) :
    NoEmbedding (k + 1) := by
  intro m hm f hf
  by_cases hit : ∃ p, f p = Fin.last k
  · cases m with
    | zero => omega
    | succ m =>
      obtain ⟨p, hp⟩ := hit
      have unique (i) : f i = Fin.last k ↔ i = p :=
        ⟨fun h => hf (h.trans hp.symm), fun e => e.symm ▸ hp⟩
      obtain ⟨g, _, hg⟩ := p355_l39 f p unique
      exact ih m (by omega) g (hg hf)
  · obtain ⟨g, _, hg⟩ := p355_l33 f (fun i h => hit ⟨i, h⟩)
    exact ih m (by omega) g (hg hf)

theorem theorem_b_1 (hn : 1 ≤ n) (hm : n < m) (f : Fin m → Fin n) : ¬Injective f := by
  have base : NoEmbedding 1 := by
    intro r hr g hg
    let i : Fin r := ⟨0, by omega⟩
    let j : Fin r := ⟨1, hr⟩
    have h : g i = g j :=
      Fin.ext (Nat.add_right_cancel ((p355_l26 g i).trans (p355_l26 g j).symm))
    exact Nat.zero_ne_one (congrArg Fin.val (hg h))
  exact p025_l10 NoEmbedding base p355_l29_corrected n hn m hm f

theorem p355_l16 (hn : 1 ≤ n) (hm : n < m) (f : Fin m → Fin n) :
    ∃ i j, i ≠ j ∧ f i = f j := by
  obtain ⟨i, j, h, hne⟩ := not_injective_iff.mp (theorem_b_1 hn hm f)
  exact ⟨i, j, hne, h⟩

variable {X : Type*}

-- With the same domain twice, the composite still takes its values in `Fin m`.
theorem p355_l53_obstruction (f₁ f₂ : Fin m ≃ X) (hn : 1 ≤ n) (hm : n < m) :
    Bijective (f₂.symm ∘ f₁) ∧
    ¬∃ g : Fin m → Fin n, ∀ i, (g i).val = (f₂.symm (f₁ i)).val := by
  have hb := exercise_1_1_19 f₁ f₂.symm f₁.bijective f₂.symm.bijective
  refine ⟨hb, ?_⟩
  rintro ⟨g, hg⟩
  apply theorem_b_1 hn hm g
  intro i j h
  exact hb.injective (Fin.ext ((hg i).symm.trans ((congrArg Fin.val h).trans (hg j))))

theorem p355_l53_corrected (hm : 1 ≤ m) (hn : 1 ≤ n) (f₁ : Fin m ≃ X) (f₂ : Fin n ≃ X) :
    Bijective (f₂.symm ∘ f₁) ∧ Bijective (f₁.symm ∘ f₂) ∧ m = n := by
  have a := exercise_1_1_19 f₁ f₂.symm f₁.bijective f₂.symm.bijective
  have b := exercise_1_1_19 f₂ f₁.symm f₂.bijective f₁.symm.bijective
  exact ⟨a, b, le_antisymm (le_of_not_gt fun h => theorem_b_1 hn h _ a.injective)
    (le_of_not_gt fun h => theorem_b_1 hm h _ b.injective)⟩

theorem theorem_b_2 (hn : 1 ≤ n) (f : Ioi (0 : ℕ) → Fin n) : ¬Injective f := by
  let inc : Fin (n + 1) → Ioi (0 : ℕ) := fun i => ⟨i.val + 1, Nat.succ_pos _⟩
  have hinc : Injective inc := fun _ _ h => Fin.ext (Nat.succ_injective (congrArg Subtype.val h))
  exact fun hf => theorem_b_1 hn (Nat.lt_succ_self n) (f ∘ inc) (hf.comp hinc)

theorem p356_l05 (n : ℕ) : ¬definition_1_3_1_b (Ioi (0 : ℕ)) n := by
  rintro ⟨e⟩
  have h := (e.symm ⟨1, Nat.zero_lt_one⟩).isLt
  exact theorem_b_2 (by omega) e.symm e.symm.injective

abbrev SingleHoleLabel := @p355_l26
abbrev MissingSecondInductionCase := @p355_l29_counterexample
abbrev OmitUnusedLastHole := @p355_l33
abbrev DeleteUniqueLastOccupant := @p355_l39
abbrev PigeonholeInductionStep := @p355_l29_corrected
abbrev NoInjectionIntoShorterSegment := @theorem_b_1
abbrev PigeonholeCollision := @p355_l16
abbrev RepeatedEnumerationDomain := @p355_l53_obstruction
abbrev CompareEnumerationLengths := @p355_l53_corrected
abbrev NoFiniteInjectionOfPositives := @theorem_b_2
abbrev NoFiniteListingOfPositives := @p356_l05

end Bartle.RealAnalysis.AppendixB
