import Tao.Analysis2.Chapter07.RationalCosets

/-! PDF 169. The translates indexed by rational numbers between
−1 and 1 are disjoint. Their union contains [0,1] and is contained
in [−1,2]. Keep the selector explicit throughout. -/

namespace Tao.Analysis2.Chapter07

noncomputable section
open Set Function
open scoped ENNReal

abbrev ShortRational := Icc (-1 : ℚ) 1

variable {s : RationalCosets → ℝ}

def shiftedSelection (s : RationalCosets → ℝ) (q : ℚ) : Set ℝ :=
  (fun t => (q:ℝ) + t) '' transversal s

def p169_l32 (s : RationalCosets → ℝ) := ⋃ q : ShortRational, shiftedSelection s q.val
abbrev selectedUnion := p169_l32

theorem p169_l37 (hs : selector s) : selectedUnion s ⊆ Icc (-1) 2 := by
  intro x hx
  obtain ⟨q,y,hy,rfl⟩ := mem_iUnion.mp hx
  have ht : (-1:ℝ) ≤ (q.val : ℝ) ∧ (q.val : ℝ) ≤ 1 := by
    exact_mod_cast (show -1 ≤ q.val ∧ q.val ≤ 1 from q.property)
  have hb := selectedRange hs hy
  exact ⟨by linarith [hb.1],by linarith [hb.2]⟩

abbrev TranslatesBounded := @p169_l37

theorem p169_l38 (hs : selector s) : Icc 0 1 ⊆ selectedUnion s := by
  intro x hx
  let A : RationalCosets := ⟨rationalCoset x,x,rfl⟩
  have h : s A ∈ rationalCoset x := (hs A).1
  obtain ⟨q,hq⟩ := h
  have hy := (hs A).2
  have hr : (-1:ℝ) ≤ ((-q:ℚ) : ℝ) ∧ ((-q:ℚ) : ℝ) ≤ 1 := by
    push_cast
    constructor <;> linarith [hx.1,hx.2,hy.1,hy.2]
  have hq' : -q ∈ ShortRational := by
    change -1 ≤ -q ∧ -q ≤ 1
    exact_mod_cast hr
  refine mem_iUnion.mpr ⟨⟨-q,hq'⟩,s A,⟨A,rfl⟩,?_⟩
  change ((-q:ℚ) : ℝ) + s A = x
  push_cast
  linarith

abbrev TranslatesCoverUnit := @p169_l38

theorem p169_l43 (hs : selector s) : Pairwise (Disjoint on shiftedSelection s) := by
  intro p q hpq
  apply disjoint_left.mpr
  rintro _ ⟨_,⟨A,rfl⟩,rfl⟩ ⟨_,⟨B,rfl⟩,he⟩
  have eq : A = B := by
    apply Subtype.ext
    rw [cosetAtMember A (hs A).1,cosetAtMember B (hs B).1]
    apply sameCoset (q-p)
    push_cast
    change (q:ℝ) + s B = (p:ℝ) + s A at he
    linarith
  subst B
  exact hpq (Rat.cast_injective (α := ℝ) (add_right_cancel he.symm))

abbrev DisjointRationalTranslates := @p169_l43

theorem closedIntervalCost {a b : ℝ} (h : a ≤ b) :
    outerLine (Icc a b) = ENNReal.ofReal (b-a) := by
  let B : BoxData 1 := ⟨fun _ => a,fun _ => b,fun _ => h⟩
  have eq : onLine (Icc a b) = closedBox B := by
    ext x
    constructor
    · intro hx
      exact ⟨fun i => by rw [Subsingleton.elim i 0]; exact hx.1,
        fun i => by rw [Subsingleton.elim i 0]; exact hx.2⟩
    · exact fun hx => ⟨hx.1 0,hx.2 0⟩
  rw [outerLine,eq,proposition_7_2_6,cost,(p161_l37 B).2]

theorem p169_l53 (hs : selector s) :
    1 ≤ outerLine (selectedUnion s) ∧ outerLine (selectedUnion s) ≤ 3 := by
  constructor
  · rw [← p167_l53]
    exact lemma_7_2_5_vii (preimage_mono (p169_l38 hs))
  · have he := closedIntervalCost (a := -1) (b := 2) (by norm_num)
    norm_num at he
    exact (lemma_7_2_5_vii (preimage_mono (p169_l37 hs))).trans_eq he

abbrev TranslatesOuterBounds := @p169_l53

end

end Tao.Analysis2.Chapter07
