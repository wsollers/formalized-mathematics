import Mathlib.Topology.Instances.Irrational

/-! Problem 1.11.5: meeting intervals relative to another set does not require inclusion. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter01

open Set

abbrev exercise_1_11_5 (E A : Set ℝ) : Prop := A ⊆ closure E

abbrev RealDenseInSet := exercise_1_11_5

theorem p049_l03 (E A : Set ℝ) :
    RealDenseInSet E A ↔
      ∀ a b : ℝ, (Ioo a b ∩ A).Nonempty → (Ioo a b ∩ E).Nonempty := by
  constructor
  · rintro h a b ⟨x, hx, hxA⟩
    exact mem_closure_iff.mp (h hxA) _ isOpen_Ioo hx
  · intro h x hx
    apply mem_closure_iff.mpr
    intro U hU hxU
    obtain ⟨a, b, hxI, hI⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hU.mem_nhds hxU)
    obtain ⟨y, hyI, hyE⟩ := h a b ⟨x, hxI, hx⟩
    exact ⟨y, hI hyI, hyE⟩

abbrev RelativeDensityIntervalCriterion := p049_l03

theorem exercise_1_11_5_a (E : Set ℝ) : RealDenseInSet E univ ↔ Dense E := by
  exact ⟨fun h x => h (mem_univ x), fun h x _ => h x⟩

abbrev RelativeDensityInAllReals := exercise_1_11_5_a

theorem p049_l07 (x : ℝ) : Irrational x ↔ x ∉ range ((↑) : ℚ → ℝ) := by
  rfl

abbrev IrrationalOutsideRationalRange := p049_l07

theorem exercise_1_11_5_b :
    ∃ E : Set ℝ, RealDenseInSet E (range fun n : ℕ => (n : ℝ) + 1) ∧
      E ∩ (range fun n : ℕ => (n : ℝ) + 1) = ∅ := by
  refine ⟨{x | Irrational x}, fun x _ => dense_irrational x, ?_⟩
  apply eq_empty_iff_forall_notMem.mpr
  rintro _ ⟨hx, n, rfl⟩
  exact (p049_l07 _).mp hx ⟨(n : ℚ) + 1, by simp⟩

abbrev DenseAtNaturalsDisjointFromThem := exercise_1_11_5_b

theorem exercise_1_11_5_c :
    RealDenseInSet {x | Irrational x} (range ((↑) : ℚ → ℝ)) := by
  exact fun x _ => dense_irrational x

abbrev IrrationalsDenseAtRationals := exercise_1_11_5_c

theorem exercise_1_11_5_d :
    RealDenseInSet (range ((↑) : ℚ → ℝ)) {x | Irrational x} := by
  exact fun x _ => Rat.denseRange_cast x

abbrev RationalsDenseAtIrrationals := exercise_1_11_5_d

theorem exercise_1_11_5_e (E : Set ℝ) : RealDenseInSet Eᶜ E ↔ interior E = ∅ := by
  rw [interior_eq_empty_iff_dense_compl]
  constructor
  · intro h x
    by_cases hx : x ∈ E
    · exact h hx
    · exact subset_closure (show x ∈ Eᶜ from hx)
  · exact fun h x _ => h x

abbrev ComplementDenseAtSetIffEmptyInterior := exercise_1_11_5_e

end Bruckner.ElementaryRealAnalysis.Chapter01
