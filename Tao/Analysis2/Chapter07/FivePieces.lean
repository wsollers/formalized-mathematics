import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Data.ENNReal.Operations

/-! PDF 159, the Banach–Tarski aside. State the exact decomposition
assertion and deduce its volume obstruction. The existence of such
a decomposition is separate from this implication. -/

namespace Tao.Analysis2.Chapter07

noncomputable section
open Set Metric Function
open scoped ENNReal

abbrev SpaceThree := EuclideanSpace ℝ (Fin 3)
abbrev RotationThree := {r : SpaceThree ≃ₗᵢ[ℝ] SpaceThree //
  LinearMap.det r.toLinearEquiv.toLinearMap = 1}

def moved (r : RotationThree) (t : SpaceThree) (s : Set SpaceThree) : Set SpaceThree :=
  (fun x => t + r.val x) '' s

def fivePieceParadox : Prop :=
  ∃ (P : Fin 5 → Set SpaceThree) (r : Fin 5 → RotationThree)
    (t : Fin 5 → SpaceThree) (a b : SpaceThree),
    (∀ i, (P i).Nonempty) ∧ Pairwise (Disjoint on P) ∧
    (⋃ i, P i) = closedBall 0 1 ∧
    Pairwise (Disjoint on (fun i => moved (r i) (t i) (P i))) ∧
    Disjoint (closedBall a 1) (closedBall b 1) ∧
    (⋃ i, moved (r i) (t i) (P i)) = closedBall a 1 ∪ closedBall b 1

theorem p159_l38 (h : fivePieceParadox) (m : Set SpaceThree → ℝ≥0∞)
    (finite : m (closedBall 0 1) ≠ ∞) (pos : 0 < m (closedBall 0 1))
    (add : ∀ {s t}, Disjoint s t → m (s ∪ t) = m s + m t)
    (invariant : ∀ r t s, m (moved r t s) = m s) : False := by
  have sum (P : Fin 5 → Set SpaceThree) (d : Pairwise (Disjoint on P)) :
      m (⋃ i, P i) = ∑ i, m (P i) := by
    have empty : m ∅ = 0 := by
      have he := add (show Disjoint (∅ : Set SpaceThree) (closedBall 0 1) by simp)
      rw [empty_union] at he
      exact (ENNReal.add_left_inj finite).mp (he.symm.trans (zero_add _).symm)
    suffices ∀ F : Finset (Fin 5), m (⋃ i ∈ F, P i) = ∑ i ∈ F, m (P i) by
      simpa using this Finset.univ
    intro F
    induction F using Finset.induction_on with
    | empty => simp [empty]
    | @insert i F hi ih =>
      have hd : Disjoint (P i) (⋃ j ∈ F, P j) := by
        refine disjoint_iUnion_right.mpr fun j => disjoint_iUnion_right.mpr fun hj => d ?_
        exact fun e => hi (e.symm ▸ hj)
      rw [Finset.set_biUnion_insert,add hd,ih,Finset.sum_insert hi]
  obtain ⟨P,r,t,a,b,_,hd,hP,hD,hab,hQ⟩ := h
  have moveBall (a : SpaceThree) : m (closedBall a 1) = m (closedBall 0 1) := by
    let e : RotationThree := ⟨LinearIsometryEquiv.refl ℝ SpaceThree,by
      change LinearMap.det (LinearMap.id : SpaceThree →ₗ[ℝ] SpaceThree) = 1
      exact LinearMap.det_id⟩
    have eq : moved e a (closedBall 0 1) = closedBall a 1 := by
      change (fun x => a + x) '' closedBall 0 1 = _
      ext x
      constructor
      · rintro ⟨y,hy,rfl⟩
        simpa [mem_closedBall] using hy
      · intro hx
        exact ⟨x-a,by simpa [mem_closedBall,dist_eq_norm] using hx,add_sub_cancel _ _⟩
    exact eq ▸ invariant e a (closedBall 0 1)
  have hp := sum P hd
  have hq := sum (fun i => moved (r i) (t i) (P i)) hD
  rw [hP] at hp
  rw [hQ,add hab,moveBall a,moveBall b] at hq
  simp_rw [invariant,← hp] at hq
  exact pos.ne' ((ENNReal.add_left_inj finite).mp (hq.trans (zero_add _).symm))

abbrev FivePieceVolumeObstruction := p159_l38

end

end Tao.Analysis2.Chapter07
