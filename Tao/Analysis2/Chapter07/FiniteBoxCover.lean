import Tao.Analysis2.Chapter07.OpenBoxes
import Tao.Analysis2.Chapter07.SliceIntegrals
import Mathlib.Data.Fin.Tuple.Basic

/-! Equation (7.1), PDFs 164–166. Integrate interval indicators
in dimension one and the corresponding weighted indicators on
each last coordinate in the induction step. -/

namespace Tao.Analysis2.Chapter07

noncomputable section
open Set
open scoped Classical

variable {n : ℕ} {J : Type}

def baseBox (B : BoxData (n+1)) : BoxData n :=
  ⟨fun i => B.lo i.castSucc,fun i => B.hi i.castSucc,fun i => B.ordered i.castSucc⟩

def lowerSide (B : BoxData (n+1)) := B.lo (Fin.last n)
def upperSide (B : BoxData (n+1)) := B.hi (Fin.last n)

theorem p165_l23 (B : BoxData (n+1)) :
    boxVolume B = boxVolume (baseBox B) * (upperSide B - lowerSide B) :=
  Fin.prod_univ_castSucc _

abbrev BoxVolumeByLastSide := @p165_l23

def finiteCover (B : BoxData n) (A : J → BoxData n) (F : Finset J) :=
  closedBox B ⊆ ⋃ j ∈ F, inside (A j)

theorem p164_l46 {B : BoxData 1} {A : J → BoxData 1} {F : Finset J}
    (hc : finiteCover B A F) {x} (hx : x ∈ Icc (B.lo 0) (B.hi 0)) :
    1 ≤ sliceSum F (fun j => (A j).lo 0) (fun j => (A j).hi 0) (fun _ => 1) x := by
  have h : (fun _ => x) ∈ closedBox B :=
    ⟨fun i => by rw [Subsingleton.elim i 0]; exact hx.1,
      fun i => by rw [Subsingleton.elim i 0]; exact hx.2⟩
  obtain ⟨j,hj,hxj⟩ := mem_iUnion₂.mp (hc h)
  exact Finset.single_le_sum (f := fun _ => (1:ℝ)) (fun _ _ => zero_le_one)
    (Finset.mem_filter.mpr ⟨hj,hxj 0⟩)

abbrev IntervalCoverMultiplicity := @p164_l46

theorem p164_l59 {B : BoxData 1} {A : J → BoxData 1} {F : Finset J}
    (hc : finiteCover B A F) : boxVolume B ≤ ∑ j ∈ F, boxVolume (A j) := by
  have h := p166_l12 F (fun j => (A j).lo 0) (fun j => (A j).hi 0) (fun _ => 1)
    (B.ordered 0) (fun j _ => (A j).ordered 0) (fun _ _ => zero_le_one) (fun _ hx => p164_l46 hc hx)
  simpa only [boxVolume,definition_7_2_1_volume,Fin.prod_univ_one,one_mul] using h

abbrev FiniteIntervalCoverBound := @p164_l59

theorem p165_l55 {B : BoxData (n+1)} {A : J → BoxData (n+1)} {F : Finset J}
    (hc : finiteCover B A F) {x} (hx : x ∈ Icc (lowerSide B) (upperSide B)) :
    finiteCover (baseBox B) (fun j => baseBox (A j))
      (F.filter fun j => x ∈ Ioo (lowerSide (A j)) (upperSide (A j))) := by
  intro y hy
  let z : Coordinates (n+1) := Fin.snoc y x
  have hz : z ∈ closedBox B := by
    constructor
    · intro i
      cases i using Fin.lastCases with
      | last => simpa [z] using (show B.lo (Fin.last n) ≤ x from hx.1)
      | cast i => simpa [z] using (show B.lo i.castSucc ≤ y i from hy.1 i)
    · intro i
      cases i using Fin.lastCases with
      | last => simpa [z] using (show x ≤ B.hi (Fin.last n) from hx.2)
      | cast i => simpa [z] using (show y i ≤ B.hi i.castSucc from hy.2 i)
  obtain ⟨j,hj,hzj⟩ := mem_iUnion₂.mp (hc hz)
  refine mem_iUnion₂.mpr ⟨j,Finset.mem_filter.mpr ⟨hj,?_⟩,?_⟩
  · simpa [lowerSide,upperSide,z] using hzj (Fin.last n)
  · intro i
    simpa [baseBox,z] using hzj i.castSucc

abbrev ProjectCoverAtHeight := @p165_l55

theorem equation_7_1 {B : BoxData (n+1)} {A : J → BoxData (n+1)} {F : Finset J}
    (hc : finiteCover B A F) : boxVolume B ≤ ∑ j ∈ F, boxVolume (A j) := by
  induction n generalizing F with
  | zero => exact p164_l59 hc
  | succ n ih =>
    rw [p165_l23 B]
    conv_rhs => enter [2,j]; rw [p165_l23 (A j)]
    refine p166_l12 F (fun j => lowerSide (A j)) (fun j => upperSide (A j))
      (fun j => boxVolume (baseBox (A j))) (B.ordered _) (fun j _ => (A j).ordered _)
      (fun j _ => boxVolume_nonneg _) ?_
    exact fun _ hx => ih (p165_l55 hc hx)

abbrev FiniteBoxCoverBound := @equation_7_1

end

end Tao.Analysis2.Chapter07
