import Tao.Analysis2.Chapter07.NonmeasurableSelector
import Tao.Analysis2.Chapter07.CountableSplits

/-! The missing hypothesis in Lemma 8.2.13 matters. A finite
union of rational translates of the selector from Chapter 7
contains no positive-measure measurable set in the unit interval. -/

namespace Tao.Analysis2.Chapter08

noncomputable section
open Set Chapter07
open scoped Classical ENNReal Function

theorem rationalGap (D : Finset ℚ) :
    ∃ δ : ℚ, 0 < δ ∧ δ ≤ 1 ∧ ∀ q ∈ D, q ≠ 0 → δ ≤ |q| := by
  induction D using Finset.induction_on with
  | empty => exact ⟨1,one_pos,le_rfl,by simp⟩
  | @insert a D _ ih =>
    obtain ⟨δ,hδ,h₁,h⟩ := ih
    by_cases ha : a = 0
    · refine ⟨δ,hδ,h₁,fun q hq hn => h q ?_ hn⟩
      exact (Finset.mem_insert.mp hq).resolve_left (fun he => hn (he.trans ha))
    refine ⟨min δ |a|,lt_min hδ (abs_pos.mpr ha),(min_le_left _ _).trans h₁,?_⟩
    intro q hq hn
    rcases Finset.mem_insert.mp hq with rfl|hq
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (h _ hq hn)

def initialTranslates (s : RationalCosets → ℝ) (Q : Finset ℚ) :=
  {x : Coordinates 1 | x 0 ∈ Icc (0:ℝ) 1 ∧ ∃ q ∈ Q, x 0 ∈ shiftedSelection s q}

variable {s : RationalCosets → ℝ}

theorem disjointSmallTranslates (hs : selector s) (Q : Finset ℚ) :
    ∃ r : ℕ → ℚ, (∀ k, (0:ℚ) < r k ∧ r k < 1) ∧
      Pairwise (Disjoint on fun k => translate (fun _ => (r k:ℝ)) (initialTranslates s Q)) := by
  obtain ⟨δ,hδ,h₁,hgap⟩ := rationalGap ((Q ×ˢ Q).image fun p => p.1 - p.2)
  letI : Infinite (Ioo (0:ℚ) δ) := Set.Ioo.infinite hδ
  let e := Infinite.natEmbedding (Ioo (0:ℚ) δ)
  let r (k) := (e k).val
  have hr (k) : (0:ℚ) < r k ∧ r k < δ := (e k).property
  refine ⟨r,fun k => ⟨(hr k).1,(hr k).2.trans_le h₁⟩,?_⟩
  intro i j hij
  apply disjoint_left.mpr
  rintro z ⟨x,⟨_,p,hp,y,hy,he⟩,hx⟩ ⟨w,⟨_,q,hq,t,ht,hf⟩,hw⟩
  have hne : r i + p ≠ r j + q := by
    intro heq
    have hn : q - p ≠ 0 := by
      intro h
      apply hij
      apply e.injective
      exact Subtype.ext (show r i = r j by linarith)
    have hmem : q - p ∈ ((Q ×ˢ Q).image fun a => a.1 - a.2) :=
      Finset.mem_image.mpr ⟨(q,p),Finset.mem_product.mpr ⟨hq,hp⟩,rfl⟩
    have hlt : |q-p| < δ := abs_lt.mpr
      ⟨by linarith [(hr i).1,(hr j).2],by linarith [(hr i).2,(hr j).1]⟩
    exact hlt.not_ge (hgap _ hmem hn)
  have hi : z 0 ∈ shiftedSelection s (r i + p) := by
    refine ⟨y,hy,?_⟩
    change ((r i+p:ℚ):ℝ) + y = z 0
    rw [← hx,Rat.cast_add,add_assoc]
    exact congrArg ((r i:ℝ) + ·) he
  have hj : z 0 ∈ shiftedSelection s (r j + q) := by
    refine ⟨t,ht,?_⟩
    change ((r j+q:ℚ):ℝ) + t = z 0
    rw [← hw,Rat.cast_add,add_assoc]
    exact congrArg ((r j:ℝ) + ·) hf
  exact disjoint_left.mp (p169_l43 hs hne) hi hj

theorem measurableSubsetNull (hs : selector s) {Q : Finset ℚ}
    {A : Set (Coordinates 1)} (hm : Lebesgue A) (ha : A ⊆ initialTranslates s Q) :
    outer A = 0 := by
  obtain ⟨r,hr,hd⟩ := disjointSmallTranslates hs Q
  let B (k : ℕ) := translate (fun _ => (r k:ℝ)) A
  have hm' (k) : Lebesgue (B k) := (lemma_7_4_4_b _ hm).1
  have hd' : Pairwise (Disjoint on B) := fun _ _ hij =>
    (hd hij).mono (image_mono ha) (image_mono ha)
  have hb : (⋃ k, B k) ⊆ onLine (Icc 0 2) := by
    refine iUnion_subset fun k => ?_
    rintro _ ⟨x,hx,rfl⟩
    have h : (0:ℝ) < r k ∧ (r k:ℝ) < 1 := by exact_mod_cast hr k
    change (0:ℝ) ≤ (r k:ℝ) + x 0 ∧ (r k:ℝ) + x 0 ≤ 2
    constructor <;> linarith [(ha hx).1.1,(ha hx).1.2]
  have h := lemma_7_2_5_vii hb
  have hv (k) : outer (B k) = outer A := (lemma_7_4_4_b _ hm).2
  have he : outer (onLine (Icc 0 2)) = 2 := by
    simpa [outerLine] using closedIntervalCost (a := 0) (b := 2) (by norm_num)
  rw [(lemma_7_4_8 hm' hd').2] at h
  simp_rw [hv] at h
  by_contra hn
  rw [ENNReal.tsum_const_eq_top_of_ne_zero hn,he] at h
  exact (by norm_num : (2:ℝ≥0∞) < ∞).not_ge h

end

end Tao.Analysis2.Chapter08
