import Wilansky.TopologyForAnalysis.Chapter02.FiniteCounts
import Mathlib.Data.Finset.Prod

namespace Wilansky.TopologyForAnalysis.Chapter02
variable {n : ℕ}

-- Both halves are closed under binary operations. For a mixed pair, the
-- intersection omits the chosen point and the union contains it.
private abbrev closedUnderPairs (family : FamilyCode n) :=
  ∀ U ∈ family, ∀ V ∈ family, U ∩ V ∈ family ∧ U ∪ V ∈ family

private def halves (available : FamilyCode n) (required : Finset (Fin n)) :=
  available.powerset.filter fun family => required ∈ family ∧ closedUnderPairs family

def compatiblePairs (point : Fin n) : Finset (FamilyCode n × FamilyCode n) :=
  let containing := halves (Finset.univ.filter fun U : Finset (Fin n) => point ∈ U) Finset.univ
  let omitting := halves (Finset.univ.filter fun U : Finset (Fin n) => point ∉ U) ∅
  (containing ×ˢ omitting).filter fun pair =>
    ∀ U ∈ pair.1, ∀ V ∈ pair.2, U ∩ V ∈ pair.2 ∧ U ∪ V ∈ pair.1

private theorem mem_compatiblePairs {point : Fin n} {A B : FamilyCode n} :
    (A, B) ∈ compatiblePairs point ↔
      ((∀ U ∈ A, point ∈ U) ∧ Finset.univ ∈ A ∧ closedUnderPairs A) ∧
      ((∀ U ∈ B, point ∉ U) ∧ ∅ ∈ B ∧ closedUnderPairs B) ∧
      ∀ U ∈ A, ∀ V ∈ B, U ∩ V ∈ B ∧ U ∪ V ∈ A := by
  simp only [compatiblePairs, halves, Finset.mem_filter, Finset.mem_product,
    Finset.mem_powerset, Finset.subset_iff, Finset.mem_univ, true_and, and_assoc]

-- Test extra conditions only after recombining compatible halves.
theorem countByPoint (point : Fin n) (P : FamilyCode n → Prop) [DecidablePred P] :
    (Finset.univ.filter fun family => passesTopologyTest family ∧ P family).card =
      ((compatiblePairs point).filter fun pair => P (pair.1 ∪ pair.2)).card := by
  refine Finset.card_bij'
    (fun family _ => (family.filter (fun U => point ∈ U), family.filter (fun U => point ∉ U)))
    (fun pair _ => pair.1 ∪ pair.2) ?_ ?_ ?_ ?_
  · intro family valid
    obtain ⟨⟨empty, whole, closed⟩, property⟩ := (Finset.mem_filter.mp valid).2
    have reunited := Finset.filter_union_filter_not_eq (fun U => point ∈ U) family
    refine Finset.mem_filter.mpr ⟨?_, (congrArg P reunited).mpr property⟩
    apply mem_compatiblePairs.mpr
    simp only [closedUnderPairs, Finset.mem_filter]
    refine ⟨⟨fun _ h => h.2, ⟨whole, Finset.mem_univ _⟩, ?_⟩,
      ⟨fun _ h => h.2, ⟨empty, Finset.notMem_empty _⟩, ?_⟩, ?_⟩
    · rintro U ⟨openU, inU⟩ V ⟨openV, inV⟩
      obtain ⟨meet, join⟩ := closed U openU V openV
      exact ⟨⟨meet, Finset.mem_inter.mpr ⟨inU, inV⟩⟩, ⟨join, Finset.mem_union_left _ inU⟩⟩
    · rintro U ⟨openU, outU⟩ V ⟨openV, outV⟩
      obtain ⟨meet, join⟩ := closed U openU V openV
      exact ⟨⟨meet, fun hit => outU (Finset.mem_inter.mp hit).1⟩,
        ⟨join, fun hit => (Finset.mem_union.mp hit).elim outU outV⟩⟩
    · rintro U ⟨openU, inU⟩ V ⟨openV, outV⟩
      obtain ⟨meet, join⟩ := closed U openU V openV
      exact ⟨⟨meet, fun hit => outV (Finset.mem_inter.mp hit).2⟩,
        ⟨join, Finset.mem_union_left _ inU⟩⟩
  · rintro ⟨A, B⟩ valid
    obtain ⟨compatible, property⟩ := Finset.mem_filter.mp valid
    obtain ⟨⟨_, whole, closedA⟩, ⟨_, empty, closedB⟩, mixed⟩ := mem_compatiblePairs.mp compatible
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, property⟩
    change passesTopologyTest (A ∪ B)
    simp only [passesTopologyTest, Finset.mem_union]
    refine ⟨Or.inr empty, Or.inl whole, ?_⟩
    rintro U (inA | inB) V (alsoA | alsoB)
    · exact ⟨Or.inl (closedA U inA V alsoA).1, Or.inl (closedA U inA V alsoA).2⟩
    · exact ⟨Or.inr (mixed U inA V alsoB).1, Or.inl (mixed U inA V alsoB).2⟩
    · rw [Finset.inter_comm, Finset.union_comm]
      exact ⟨Or.inr (mixed V alsoA U inB).1, Or.inl (mixed V alsoA U inB).2⟩
    · exact ⟨Or.inr (closedB U inB V alsoB).1, Or.inr (closedB U inB V alsoB).2⟩
  · intro family _
    exact Finset.filter_union_filter_not_eq (fun U => point ∈ U) family
  · rintro ⟨A, B⟩ valid
    obtain ⟨⟨containsPoint, _, _⟩, ⟨omitsPoint, _, _⟩, _⟩ :=
      mem_compatiblePairs.mp (Finset.mem_filter.mp valid).1
    apply Prod.ext
    · ext U
      simp only [Finset.mem_filter, Finset.mem_union]
      exact ⟨fun ⟨member, hit⟩ => member.resolve_right fun h => omitsPoint U h hit,
        fun h => ⟨Or.inl h, containsPoint U h⟩⟩
    · ext U
      simp only [Finset.mem_filter, Finset.mem_union]
      exact ⟨fun ⟨member, miss⟩ => member.resolve_left fun h => miss (containsPoint U h),
        fun h => ⟨Or.inr h, omitsPoint U h⟩⟩

-- Supplied proof of the note to §2.1 Problem 201 (printed p. 12, PDF 32:25–26).
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem p032_l25_four : TopologyCount 4 = 355 := by
  have count : TopologyCount 4 = (compatiblePairs (0 : Fin 4)).card := by
    simpa [TopologyCount, p032_l23] using countByPoint (0 : Fin 4) (fun _ => True)
  rw [count]
  decide +kernel
abbrev FourPointTopologyCount := p032_l25_four

end Wilansky.TopologyForAnalysis.Chapter02
