import Laures.ABasicCourseInTopology.Chapter05.Weyl
import Laures.ABasicCourseInTopology.Chapter07.Mobius
import Laures.ABasicCourseInTopology.Chapter08.Counting
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter05
open Chapter02 Chapter07 Chapter08 Topology

namespace SymmetricCircle

abbrev Power (n : ℕ) := SymmetricPower n (RealProjective 1)

-- A line has a well-defined doubled phase. Multiplication forgets the
-- ordering; varying just one line gives a section in every positive degree.
def product (n : ℕ) : C(Power n,Circle) := by
  let e := projectivePhase.choose
  let f (x : Fin n → RealProjective 1) := ∏ i, e (x i)
  let descend : Power n → Circle := Quotient.lift f (by
    rintro x _ ⟨σ,rfl⟩
    change (∏ i, e (x i)) = ∏ i, e (x (σ i))
    exact (Equiv.prod_comp σ (fun i => e (x i))).symm)
  have cont : Continuous f :=
    continuous_finsetProd _ fun i _ => e.continuous.comp (continuous_apply i)
  exact ⟨descend,
    (isQuotientMap_quotient_mk' (s := symRel n (RealProjective 1))).continuous_iff.mpr cont⟩

def insertPhase {n : ℕ} (j : Fin n) : C(Circle,Power n) := by
  let e := projectivePhase.choose
  let lift (z : Circle) (i : Fin n) := e.symm (if i = j then z else 1)
  have cont : Continuous lift := by
    apply continuous_pi
    intro i
    by_cases h : i = j
    · simp only [lift,if_pos h]
      exact e.symm.continuous
    · simp only [lift,if_neg h]
      exact continuous_const
  exact ⟨fun z => Quotient.mk (symRel n (RealProjective 1)) (lift z),
    (isQuotientMap_quotient_mk' (s := symRel n (RealProjective 1))).continuous.comp cont⟩

lemma retract {n : ℕ} (j : Fin n) :
    (product n).comp (insertPhase j) = ContinuousMap.id Circle := by
  apply ContinuousMap.ext
  intro z
  change (∏ i : Fin n, projectivePhase.choose
    (projectivePhase.choose.symm (if i = j then z else 1))) = z
  simp only [Homeomorph.apply_symm_apply]
  exact Finset.prod_ite_eq_of_mem' Finset.univ j (fun _ => z) (Finset.mem_univ j)

end SymmetricCircle

-- Supplied proof of the higher-degree assertion on p. 95. The retraction
-- alone suffices; no description of its fibers is needed.
-- `dimension : 2 ≤ n` added because of Errata Laures-015.
theorem p103_l25_higher (n : ℕ) (dimension : 2 ≤ n) :
    ¬ Nonempty (SymmetricPower n (RealProjective 1) ≃ₜ RealProjective n) := by
  rintro ⟨e⟩
  let j : Fin n := ⟨0,by omega⟩
  let s := SymmetricCircle.insertPhase j
  obtain ⟨φ,⟨iso⟩⟩ := exercise_7_1_117 s (SymmetricCircle.product n)
    (SymmetricCircle.retract j) 1
  let finiteSide := (corollary_7_1_17 e.toHomotopyEquiv (s 1)).trans
    (example_8_5_4_projective n dimension (e (s 1)))
  let tag (k : Multiplicative ℤ) := finiteSide (iso (SemidirectProduct.inr (exercise_7_1_111 1 k)))
  have injection : Function.Injective tag := by
    intro k l h
    exact (exercise_7_1_111 1).injective
      (SemidirectProduct.inr_injective (iso.injective (finiteSide.injective h)))
  exact (Finite.of_injective tag injection).false
abbrev HigherRealSymmetricPowers := p103_l25_higher

end Laures.ABasicCourseInTopology.Chapter05
