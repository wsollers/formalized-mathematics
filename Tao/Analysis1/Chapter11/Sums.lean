import Tao.Analysis1.Chapter11.Darboux
import Mathlib.Data.EReal.Operations

noncomputable section
namespace Tao.Analysis1.Chapter11
open Set
open scoped Classical
variable {P : Finset (Set ℝ)} {I J : Set ℝ} {α f g : ℝ → ℝ}

def lowCell (f : ℝ → ℝ) (J : Set ℝ) := sInf (f '' J)
def highCell (f : ℝ → ℝ) (J : Set ℝ) := sSup (f '' J)
def weighted (α : ℝ → ℝ) (P : Finset (Set ℝ)) (v : Set ℝ → ℝ) :=
  ∑ J ∈ P.filter Set.Nonempty, v J * inc α J
def definition_11_3_9 (P : Finset (Set ℝ)) (f : ℝ → ℝ) :=
  (weighted id P (lowCell f),weighted id P (highCell f))
abbrev LowerAndUpperSums := definition_11_3_9

theorem remark_11_3_10 :
    sInf (∅ : Set EReal) = ⊤ ∧ sSup (∅ : Set EReal) = ⊥ := by simp
abbrev EmptyCellExtendedExtrema := remark_11_3_10

theorem weighted_all (α : ℝ → ℝ) (P : Finset (Set ℝ)) (v : Set ℝ → ℝ) :
    weighted α P v = ∑ J ∈ P, v J * inc α J := by
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro J j n
  have e : J = ∅ := not_nonempty_iff_eq_empty.mp (fun t => n (Finset.mem_filter.mpr ⟨j,t⟩))
  simp [e]

theorem Part.assign (p : Part I P) (v : Set ℝ → ℝ) (α : ℝ → ℝ) :
    ∃ g, PC I g ∧ (∀ J ∈ P, ∀ x ∈ J, g x = v J) ∧ pc α I g = weighted α P v := by
  let g := fun x => if h : x ∈ I then v (p.cover x h).choose else 0
  have a : ∀ J ∈ P, ∀ x ∈ J, g x = v J := by
    intro J j x m
    have u := p.sub J j m
    obtain ⟨k,l⟩ := (p.cover x u).choose_spec
    simp only [g,dif_pos u,p.unique _ k J j x l m]
  have h : Flat P g := fun J j => ⟨_,a J j⟩
  refine ⟨g,⟨P,p,h⟩,a,?_⟩
  rw [pc_eq p h,weighted_all]
  exact Finset.sum_congr rfl fun J j => cellValue α (a J j)

theorem Part.bracket (p : Part I P) (b : Bound I f) (α : ℝ → ℝ) :
    ∃ l r, Sandwich I f l r ∧ pc α I l = weighted α P (lowCell f) ∧
      pc α I r = weighted α P (highCell f) := by
  obtain ⟨l,u,a,e⟩ := p.assign (lowCell f) α
  obtain ⟨r,v,k,t⟩ := p.assign (highCell f) α
  refine ⟨l,r,⟨u,v,?_,?_⟩,e,t⟩
  · intro x m
    obtain ⟨J,j,h⟩ := p.cover x m
    rw [a J j x h]
    exact csInf_le (b.sub (p.sub J j)).lo (mem_image_of_mem _ h)
  intro x m
  obtain ⟨J,j,h⟩ := p.cover x m
  rw [k J j x h]
  exact le_csSup (b.sub (p.sub J j)).hi (mem_image_of_mem _ h)

theorem lemma_11_3_11 (p : Part I P) (_ : Bound I f) (h : Flat P g) :
    (Below I f g → weighted id P (highCell f) ≤ pc id I g) ∧
    (Below I g f → pc id I g ≤ weighted id P (lowCell f)) := by
  rw [pc_eq p h,weighted_all,weighted_all]
  constructor <;> intro k <;> apply Finset.sum_le_sum <;> intro J j
  all_goals
    rcases J.eq_empty_or_nonempty with rfl|n
    · simp
    obtain ⟨c,e⟩ := h J j
    rw [e _ (tag_mem n)]
    apply mul_le_mul_of_nonneg_right _ (positiveId I J (p.cell J j) (p.sub J j))
  · apply csSup_le (n.image f)
    rintro _ ⟨x,m,rfl⟩; exact (k x (p.sub J j m)).trans_eq (e x m)
  apply le_csInf (n.image f)
  rintro _ ⟨x,m,rfl⟩; exact (e x m).symm.trans_le (k x (p.sub J j m))
abbrev OptimalCellConstants := @lemma_11_3_11
abbrev exercise_11_3_4 := @lemma_11_3_11
abbrev CompareAdaptedStepsToSums := @exercise_11_3_4

theorem exercise_11_3_5_hint (p : Part I P) (b : Bound I f) :
    weighted id P (lowCell f) ∈ minors id I f ∧ weighted id P (highCell f) ∈ majors id I f := by
  obtain ⟨l,r,s,e,t⟩ := p.bracket b id
  exact ⟨⟨_,s.left,s.lo,e⟩,⟨_,s.right,s.hi,t⟩⟩
abbrev RealizeBothDarbouxSums := @exercise_11_3_5_hint

def sums (I : Set ℝ) (v : Set ℝ → ℝ) := {x | ∃ P, Part I P ∧ weighted id P v = x}

theorem proposition_11_3_12 (i : Box I) (b : Bound I f) :
    upper id I f = sInf (sums I (highCell f)) ∧ lower id I f = sSup (sums I (lowCell f)) := by
  obtain ⟨a,k,_⟩ := envelopes i (positiveId I) b
  have n (v) : (sums I v).Nonempty := ⟨_,_,Part.one i,rfl⟩
  constructor
  · symm; apply IsGLB.csInf_eq _ (n _)
    constructor
    · rintro _ ⟨P,p,rfl⟩; exact k.1 (exercise_11_3_5_hint p b).2
    intro z hz; apply k.2
    rintro _ ⟨g,⟨P,p,v⟩,h,rfl⟩
    exact (hz ⟨_,p,rfl⟩).trans ((lemma_11_3_11 p b v).1 h)
  symm; apply IsLUB.csSup_eq _ (n _)
  constructor
  · rintro _ ⟨P,p,rfl⟩; exact a.1 (exercise_11_3_5_hint p b).1
  intro z hz; apply a.2
  rintro _ ⟨g,⟨P,p,v⟩,h,rfl⟩
  exact ((lemma_11_3_11 p b v).2 h).trans (hz ⟨_,p,rfl⟩)
abbrev DarbouxRepresentation := @proposition_11_3_12
abbrev exercise_11_3_5 := @proposition_11_3_12
abbrev BothDarbouxIdentities := @exercise_11_3_5

theorem remark_11_3_5 (i : Box I) (b : Bound I f) (t : ℝ) :
    RI I f t ↔ sSup (sums I (lowCell f)) = t ∧ sInf (sums I (highCell f)) = t := by
  obtain ⟨u,l⟩ := proposition_11_3_12 i b
  rw [← l,← u]
  exact ⟨fun h => ⟨h.low,h.high⟩,fun h => ⟨i,positiveId I,b,h.1,h.2⟩⟩
abbrev EquivalentSumCriterion := @remark_11_3_5

end Tao.Analysis1.Chapter11
