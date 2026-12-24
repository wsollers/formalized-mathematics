import Tao.Analysis2.Chapter08.IndicatorSections

/-! The reductions on PDF 200. Nonnegative combinations and
increasing limits preserve the assertion, including the
measurability of the sections outside one common null set. -/

namespace Tao.Analysis2.Chapter08

noncomputable section
open Set Chapter07
open scoped Classical ENNReal

variable {rev : Bool} {f g : Plane → ℝ≥0∞}

theorem Iterates.zero (rev : Bool) : Iterates rev (fun _ => 0) := by
  have h (n : ℕ) : NonnegativeMeasurable (univ : Set (Coordinates n)) (fun _ => 0) := by
    simpa using castSimpleMeasurable (zeroSimple p171_l33.2) (fun _ _ => le_rfl)
  refine iterateVia (h 2) (h 1) ?_ (aeEverywhere fun x _ => ⟨h 1,(integralZero p171_l33.2).symm⟩)
  rw [integralZero p171_l33.2,integralZero p171_l33.2]

theorem Iterates.scale (hf : Iterates rev f) {a : ℝ} (ha : 0 ≤ a) :
    Iterates rev (fun p => ENNReal.ofReal a * f p) := by
  refine iterateVia (measurableScale hf.plane ha) (measurableScale hf.outerMap ha) ?_
    (aeConsequence hf.sections fun x _ h => ⟨measurableScale h ha,
      (scaleIntegral p171_l33.2 (fun y => f (pointInOrder rev x y)) ha).symm⟩)
  rw [scaleIntegral p171_l33.2 _ ha,scaleIntegral p171_l33.2 _ ha]
  exact congrArg (ENNReal.ofReal a * ·) hf.value

theorem Iterates.add (hf : Iterates rev f) (hg : Iterates rev g) :
    Iterates rev (fun p => f p + g p) := by
  refine iterateVia (measurableAdd hf.plane hg.plane) (measurableAdd hf.outerMap hg.outerMap) ?_
    (aeConsequence (aeAnd hf.sections hg.sections) fun _ _ h =>
      ⟨measurableAdd h.1 h.2,(lemma_8_2_10 h.1 h.2).symm⟩)
  rw [lemma_8_2_10 hf.outerMap hg.outerMap,lemma_8_2_10 hf.plane hg.plane]
  exact congrArg₂ (· + ·) hf.value hg.value

theorem Iterates.sum {J : Type} {u : J → Plane → ℝ≥0∞} (S : Finset J)
    (h : ∀ j ∈ S, Iterates rev (u j)) : Iterates rev (fun p => ∑ j ∈ S, u j p) := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Iterates.zero rev
  | @insert j S hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self _ _)).add (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

theorem p200_l15 {u : ℕ → Plane → ℝ≥0∞} (h : ∀ k, Iterates rev (u k))
    (hm : ∀ p, Monotone (fun k => u k p)) :
    Iterates rev (fun p => ⨆ k, u k p) := by
  have hp (k) := (h k).plane
  have hF (k) := (h k).outerMap
  have hi (x : Line) : Monotone (fun k => innerIntegral rev univ (u k) x) :=
    fun _ _ hle => proposition_8_2_6_c fun y _ => hm (pointInOrder rev x y) hle
  refine iterateVia (measurableSup hp) (measurableSup hF) ?_ ?_
  · rw [(theorem_8_2_9 hF (fun x _ => hi x)).2.2,(theorem_8_2_9 hp (fun p _ => hm p)).2.2]
    exact iSup_congr fun k => (h k).value
  have ha := aeAll (R := fun k x => NonnegativeMeasurable univ (fun y =>
    u k (pointInOrder rev x y))) fun k => (h k).sections
  refine aeConsequence ha fun x _ hx => ?_
  exact ⟨measurableSup hx,(theorem_8_2_9 hx (fun y _ => hm (pointInOrder rev x y))).2.2.symm⟩

abbrev IterateIncreasingLimits := @p200_l15

end

end Tao.Analysis2.Chapter08
