import Mathlib.Data.Set.Card
import Mathlib.Logic.Relation
import Mathlib.Topology.Instances.Irrational
import Mathlib.Topology.Instances.Nat
import Mathlib.Topology.Maps.Basic
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Order.DenselyOrdered

/-! §13.15, Problem 4 (PDF 947), Note 380 (PDF 962).
The empty word includes the starting set. Complementation interchanges
closure and interior, leaving only seven forms and their complements. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter13

open Set

variable {X : Type*} [MetricSpace X]

abbrev ClosureComplementOrbit (A : Set X) : Set (Set X) :=
  {B | Relation.ReflTransGen (fun (S T : Set X) => T = Sᶜ ∨ T = closure S) A B}

private def normalForms (A : Set X) : Set (Set X) :=
  {A, closure A, interior A, closure (interior A), interior (closure A),
    closure (interior (closure A)), interior (closure (interior A))}

private theorem orbitNormalForms (A : Set X) :
    ClosureComplementOrbit A =
      normalForms A ∪ (fun (S : Set X) => Sᶜ) '' normalForms A := by
  have stable {S : Set X} (h : S ∈ normalForms A) :
      closure S ∈ normalForms A ∧ interior S ∈ normalForms A := by
    simp only [normalForms, mem_insert_iff, mem_singleton_iff] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [normalForms, closure_interior_idem, interior_closure_idem]
  have neg {S : Set X} (h : S ∈ ClosureComplementOrbit A) : Sᶜ ∈ ClosureComplementOrbit A :=
    Relation.ReflTransGen.tail h (Or.inl rfl)
  have cl {S : Set X} (h : S ∈ ClosureComplementOrbit A) :
      closure S ∈ ClosureComplementOrbit A :=
    Relation.ReflTransGen.tail h (Or.inr rfl)
  have toInterior {S : Set X} (h : S ∈ ClosureComplementOrbit A) :
      interior S ∈ ClosureComplementOrbit A := by
    rw [interior_eq_compl_closure_compl]
    exact neg (cl (neg h))
  have start : A ∈ ClosureComplementOrbit A := Relation.ReflTransGen.refl
  have reach : normalForms A ⊆ ClosureComplementOrbit A := by
    intro S h
    simp only [normalForms, mem_insert_iff, mem_singleton_iff] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact start
    · exact cl start
    · exact toInterior start
    · exact cl (toInterior start)
    · exact toInterior (cl start)
    · exact cl (toInterior (cl start))
    · exact toInterior (cl (toInterior start))
  refine Subset.antisymm ?_ (union_subset reach ?_)
  · intro B h
    change Relation.ReflTransGen (fun (S T : Set X) => T = Sᶜ ∨ T = closure S) A B at h
    induction h with
    | refl => exact Or.inl (by simp [normalForms])
    | @tail S T _ step ih =>
      rcases step with rfl | rfl
      · rcases ih with hs | ⟨U, hu, rfl⟩
        · exact Or.inr ⟨S, hs, rfl⟩
        · exact Or.inl (by simpa only [compl_compl] using hu)
      · rcases ih with hs | ⟨U, hu, rfl⟩
        · exact Or.inl (stable hs).1
        · exact Or.inr ⟨interior U, (stable hu).2, closure_compl.symm⟩
  · rintro _ ⟨S, hs, rfl⟩
    exact neg (reach hs)

private theorem normalFormsBound (A : Set X) : (normalForms A).encard ≤ 7 := by
  have step (B : Set X) {S : Set (Set X)} {n : ENat} (h : S.encard ≤ n) :
      (insert B S).encard ≤ n + 1 :=
    (encard_insert_le _ _).trans (add_le_add h le_rfl)
  have h := (encard_singleton (interior (closure (interior A)))).le
  exact step A (step (closure A) (step (interior A) (step (closure (interior A))
    (step (interior (closure A)) (step (closure (interior (closure A))) h)))))

/- The membership tests distinguish every pair of normal forms. The first
point separates the entire family from the complementary family. -/
private theorem fourteenByTests (A : Set X) (o x y z w : X)
    (ho : o ∉ A ∧ o ∉ closure A ∧ o ∉ interior A ∧ o ∉ closure (interior A) ∧
      o ∉ interior (closure A) ∧ o ∉ closure (interior (closure A)) ∧
      o ∉ interior (closure (interior A)))
    (hx : x ∈ A ∧ x ∈ closure A ∧ x ∉ interior A ∧ x ∉ closure (interior A) ∧
      x ∉ interior (closure A) ∧ x ∉ closure (interior (closure A)) ∧
      x ∉ interior (closure (interior A)))
    (hy : y ∉ A ∧ y ∈ closure A ∧ y ∉ interior A ∧ y ∈ closure (interior A) ∧
      y ∈ interior (closure A) ∧ y ∈ closure (interior (closure A)) ∧
      y ∈ interior (closure (interior A)))
    (hz : z ∉ closure (interior A) ∧ z ∈ interior (closure A) ∧
      z ∈ closure (interior (closure A)) ∧ z ∉ interior (closure (interior A)))
    (hw : w ∈ closure (interior A) ∧ w ∉ interior (closure A) ∧
      w ∈ closure (interior (closure A)) ∧ w ∉ interior (closure (interior A))) :
    (ClosureComplementOrbit A).encard = 14 := by
  have hOmit (B : Set X) (hB : B ∈ normalForms A) : o ∉ B := by
    simp only [normalForms, mem_insert_iff, mem_singleton_iff] at hB
    grind only
  have hd : Disjoint (normalForms A) ((fun (S : Set X) => Sᶜ) '' normalForms A) := by
    refine disjoint_left.mpr ?_
    rintro _ hB ⟨S, hs, rfl⟩
    exact hOmit _ hB (hOmit _ hs)
  have hc : (normalForms A).encard = 7 := by
    unfold normalForms
    rw [encard_insert_of_notMem, encard_insert_of_notMem, encard_insert_of_notMem,
      encard_insert_of_notMem, encard_insert_of_notMem, encard_insert_of_notMem, encard_singleton]
    all_goals first | rfl | (simp only [mem_insert_iff, mem_singleton_iff]; grind only)
  have hinj : Function.Injective (fun (S : Set X) => Sᶜ) := compl_injective
  rw [orbitNormalForms, encard_union_eq hd, hinj.encard_image, hc] <;> rfl

private def sampleFiber : ℕ → Set ℝ
  | 1 => {0}
  | 2 => ({0} : Set ℝ)ᶜ
  | 3 => range (fun q : ℚ => (q : ℝ))
  | 4 => Ici 0
  | _ => ∅

/-- Note 380: fourteen is attained. The five tests live at the origins of
separate open copies of the real line in a single metric space. -/
theorem note_380 : ∃ A : Set (ℕ × ℝ), (ClosureComplementOrbit A).encard = 14 := by
  let A : Set (ℕ × ℝ) := {p | p.2 ∈ sampleFiber p.1}
  have op (n : ℕ) : IsOpenMap (Prod.mk n : ℝ → ℕ × ℝ) := by
    intro U hU
    rw [← singleton_prod]
    exact (isOpen_discrete _).prod hU
  have preCl (n : ℕ) (B : Set (ℕ × ℝ)) :
      Prod.mk n ⁻¹' closure B = closure (Prod.mk n ⁻¹' B) :=
    (op n).preimage_closure_eq_closure_preimage (Continuous.prodMk_right n) B
  have preInt (n : ℕ) (B : Set (ℕ × ℝ)) :
      Prod.mk n ⁻¹' interior B = interior (Prod.mk n ⁻¹' B) :=
    (op n).preimage_interior_eq_interior_preimage (Continuous.prodMk_right n) B
  have preA (n : ℕ) : Prod.mk n ⁻¹' A = sampleFiber n := rfl
  have test (n : ℕ) (B : Set (ℕ × ℝ)) : (n, 0) ∈ B ↔ (0 : ℝ) ∈ Prod.mk n ⁻¹' B := Iff.rfl
  have hc : closure (range (fun q : ℚ => (q : ℝ))) = univ := Rat.denseRange_cast.closure_range
  have hi : interior (range (fun q : ℚ => (q : ℝ))) = ∅ :=
    interior_eq_empty_iff_dense_compl.mpr dense_irrational
  refine ⟨A, fourteenByTests A (0, 0) (1, 0) (2, 0) (3, 0) (4, 0) ?_ ?_ ?_ ?_ ?_⟩
  all_goals
    simp only [test, preCl, preInt, preA]
    simp [sampleFiber, isClosed_singleton.closure_eq, interior_singleton, closure_compl,
      interior_compl, hc, hi, isClosed_Ici.closure_eq, interior_Ici, closure_Ioi]

abbrev KuratowskiFourteenSetWitness := note_380

theorem exercise_13_15_4 (A : Set X) :
    (ClosureComplementOrbit A).encard ≤ 14 ∧
      ∃ B : Set (ℕ × ℝ), (ClosureComplementOrbit B).encard = 14 := by
  refine ⟨?_, note_380⟩
  rw [orbitNormalForms]
  have h := normalFormsBound A
  exact (encard_union_le _ _).trans
    (add_le_add h ((encard_image_le (fun (S : Set X) => Sᶜ) (normalForms A)).trans h))

abbrev SharpClosureComplementBound := @exercise_13_15_4

end Bruckner.ElementaryRealAnalysis.Chapter13
