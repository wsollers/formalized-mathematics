import Tao.Analysis2.Chapter07.CountableFailure
import Tao.Analysis2.Chapter07.DisjointPieces
import Tao.Analysis2.Chapter07.GridBounds

/-! PDF 159, lines 21–35. The choice argument of Section 7.3 also
excludes a measure on all subsets of any positive dimensional space.
Keep the normalization on the open cube as in the introduction. -/

namespace Tao.Analysis2.Chapter07

noncomputable section
open Set Function
open scoped ENNReal

variable {n : ℕ} [NeZero n]

def slab (n : ℕ) [NeZero n] (s : Set ℝ) : Set (Coordinates n) :=
  {x | x 0 ∈ s ∧ ∀ j : Fin n, j ≠ 0 → x j ∈ Ioo 0 1}

theorem shiftedSlab (s : RationalCosets → ℝ) (q : ShortRational) :
    slab n (shortTranslate s q) =
      translate (Pi.single 0 (q.val : ℝ)) (slab n (transversal s)) := by
  let t : Coordinates n := Pi.single 0 (q.val : ℝ)
  ext x
  constructor
  · rintro ⟨⟨y,hy,he⟩,hx⟩
    refine ⟨x-t,⟨?_,?_⟩,add_sub_cancel _ _⟩
    · change (q.val:ℝ) + y = x 0 at he
      simpa [t,← he] using hy
    · intro i hi
      simpa [t,Pi.single_eq_of_ne hi] using hx i hi
  · rintro ⟨y,hy,rfl⟩
    refine ⟨⟨y 0,hy.1,by simp⟩,?_⟩
    intro i hi
    simpa [Pi.single_eq_of_ne hi] using hy.2 i hi

theorem finiteOnClosedBox {m : Set (Coordinates n) → ℝ≥0∞}
    (unit : m (inside (unitBox n)) = 1)
    (mono : p160_l24 (fun _ => True) m)
    (add : p160_l44 (fun _ => True) m)
    (shift : p160_l53 (fun _ => True) m) (B : BoxData n) : m (closedBox B) ≠ ∞ := by
  obtain ⟨x,hx⟩ := p162_l55 n
  have hc : Covers (fun q => shiftBox (x q) (unitBox n)) (closedBox B) :=
    fun y _ => hx (mem_univ y)
  obtain ⟨F,hF⟩ := p164_l03 hc
  let A (i : F) := inside (shiftBox (x i.val) (unitBox n))
  have hs : closedBox B ⊆ ⋃ i, A i := by
    intro y hy
    obtain ⟨i,hi,hy⟩ := mem_iUnion₂.mp (hF hy)
    exact mem_iUnion.mpr ⟨⟨i,hi⟩,hy⟩
  have sub : p160_l26 (fun _ => True) m :=
    @p160_l58_finite n (fun _ => True) m (fun _ _ => trivial)
      (fun _ _ => ⟨trivial,trivial⟩) (@p160_l55 n (fun _ => True) m add)
  have h := (mono _ _ trivial trivial hs).trans (sub A (fun _ => trivial))
  have he (i) : m (A i) = 1 := by
    change m (inside (shiftBox (x i.val) (unitBox n))) = 1
    rw [shiftInside,(shift _ _ trivial).2,unit]
  simp_rw [he,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at h
  exact ne_top_of_le_ne_top (ENNReal.natCast_ne_top _) h

theorem p159_l32 (m : Set (Coordinates n) → ℝ≥0∞)
    (unit : m (inside (unitBox n)) = 1)
    (mono : p160_l24 (fun _ => True) m)
    (add : p160_l44 (fun _ => True) m)
    (shift : p160_l53 (fun _ => True) m) : False := by
  obtain ⟨s,hs⟩ := p169_l29
  let A (q : ShortRational) := slab n (shortTranslate s q)
  let B : BoxData n := ⟨fun _ => -1,fun _ => 2,fun _ => by norm_num⟩
  have hu : inside (unitBox n) ⊆ ⋃ q, A q := by
    intro x hx
    obtain ⟨q,hq⟩ := mem_iUnion.mp (p169_l38 hs (a := x 0) ⟨(hx 0).1.le,(hx 0).2.le⟩)
    exact mem_iUnion.mpr ⟨q,hq,fun j _ => hx j⟩
  have hb : (⋃ q, A q) ⊆ closedBox B := by
    intro x hx
    obtain ⟨q,hq⟩ := mem_iUnion.mp hx
    have h (i : Fin n) : x i ∈ Icc (-1:ℝ) 2 := by
      by_cases hi : i = 0
      · rw [hi]
        exact p169_l37 hs (mem_iUnion.mpr ⟨q,hq.1⟩)
      · exact ⟨by linarith [(hq.2 i hi).1],by linarith [(hq.2 i hi).2]⟩
    exact ⟨fun i => (h i).1,fun i => (h i).2⟩
  have hd : Pairwise (Disjoint on A) := by
    intro i j hij
    exact disjoint_left.mpr fun _ hi hj => disjoint_left.mp (shortDisjoint hs hij) hi.1 hj.1
  have he (q) : m (A q) = m (slab n (transversal s)) := by
    change m (slab n (shortTranslate s q)) = _
    rw [shiftedSlab,(shift _ _ trivial).2]
  have eq := add A (fun _ => trivial) hd
  simp_rw [he] at eq
  rcases p170_l11 (m (slab n (transversal s))) with hz|ht
  · have h := mono _ _ trivial trivial hu
    rw [unit,eq,hz] at h
    exact one_ne_zero (le_antisymm h bot_le)
  · have h := mono _ _ trivial trivial hb
    rw [eq,ht] at h
    exact finiteOnClosedBox unit mono add shift B (top_unique h)

abbrev UniversalVolumeImpossible := @p159_l32

end

end Tao.Analysis2.Chapter07
