import Tao.Analysis2.Chapter08.DisjointIntegral
import Tao.Analysis2.Chapter07.ProductEquality
import Tao.Analysis2.Chapter07.OuterOnLine

/-! Remark 8.1.8. The set below a simple graph is a finite
disjoint union of prisms. To verify that each is measurable,
split every open box vertically over its base. -/

namespace Tao.Analysis2.Chapter08

noncomputable section
open Set Chapter07
open scoped Classical ENNReal Function

variable {n : ℕ} [NeZero n]

def basePoint (z : Coordinates (n+1)) : Coordinates n := fun i => z (i.castAdd 1)
def height (z : Coordinates (n+1)) := z (Fin.natAdd n (0 : Fin 1))

def cylinder (A : Set (Coordinates n)) := basePoint ⁻¹' A

omit [NeZero n] in
theorem verticalSplit {A : Set (Coordinates n)} (U : BoxData (n+1)) :
    inside U ∩ cylinder A ⊆ paired (inside (firstBox U) ∩ A) (inside (secondBox U)) := by
  intro z hz
  exact ⟨basePoint z,⟨fun i => hz.1 (i.castAdd 1),hz.2⟩,
    (fun i => z (i.natAdd n)),fun i => hz.1 (i.natAdd n),Fin.append_castAdd_natAdd⟩

theorem cylinderMeasurable {A : Set (Coordinates n)} (h : Lebesgue A) :
    Lebesgue (cylinder A) := by
  apply measurableByBoxSplit
  intro U
  have hs : inside U \ cylinder A ⊆ paired (inside (firstBox U) \ A)
      (inside (secondBox U)) := verticalSplit (A := Aᶜ) U
  refine (add_le_add ((lemma_7_2_5_vii (verticalSplit (A := A) U)).trans
    (exercise_7_2_2 _ _)) ((lemma_7_2_5_vii hs).trans (exercise_7_2_2 _ _))).trans ?_
  rw [← add_mul,← h,corollary_7_2_7,corollary_7_2_7,splitProductCost]

def prism (A : Set (Coordinates n)) (r : ℝ) :=
  {z : Coordinates (n+1) | basePoint z ∈ A ∧ height z ∈ Ioo 0 r}

theorem prismMeasurable {A : Set (Coordinates n)} (h : Lebesgue A) (r : ℝ) :
    Lebesgue (prism A r) := by
  have ho : IsOpen (height ⁻¹' Ioo 0 r : Set (Coordinates (n+1))) :=
    isOpen_Ioo.preimage (continuous_apply _)
  exact (lemma_7_4_4_c (cylinderMeasurable h) (lemma_7_4_11 _ (.inl ho))).1

theorem prismVolume (A : Set (Coordinates n)) {r : ℝ} (hr : 0 ≤ r) :
    outer (prism A r) = ENNReal.ofReal r * outer A := by
  have he : prism A r = paired A (onLine (Ioo 0 r)) := by
    ext z
    constructor
    · intro hz
      exact ⟨basePoint z,hz.1,(fun i => z (i.natAdd n)),hz.2,Fin.append_castAdd_natAdd⟩
    · rintro ⟨x,hx,y,hy,rfl⟩
      have hb : basePoint (Fin.append x y) = x := by ext i; simp [basePoint]
      have ht : height (Fin.append x y) = y 0 := Fin.append_right _ _ _
      exact ⟨hb.symm ▸ hx,ht.symm ▸ (show y 0 ∈ Ioo 0 r from hy)⟩
  have hv := intervalCost hr
  rw [outerLine,sub_zero] at hv
  rw [he,p168_l16,hv,mul_comm]

def belowGraph (Ω : Set (Coordinates n)) (f : Coordinates n → ℝ) :=
  {z : Coordinates (n+1) | basePoint z ∈ Ω ∧ height z ∈ Ioo 0 (f (basePoint z))}

theorem remark_8_1_8 {Ω : Set (Coordinates n)} {f : Coordinates n → ℝ}
    (hf : SimpleOn Ω f) (hn : ∀ x ∈ Ω, 0 ≤ f x) :
    Lebesgue (belowGraph Ω f) ∧ outer (belowGraph Ω f) = simpleIntegral Ω f := by
  letI := hf.2.fintype
  let P := levelPieces hf
  let A (i : f '' Ω) := prism (P.sets i) i.val
  have he : belowGraph Ω f = ⋃ i, A i := by
    ext z
    rw [mem_iUnion]
    constructor
    · rintro ⟨hx,ht⟩
      exact ⟨⟨_,mem_image_of_mem f hx⟩,⟨hx,rfl⟩,ht⟩
    · rintro ⟨i,⟨hx,hi⟩,ht⟩
      exact ⟨hx,hi.symm ▸ ht⟩
  have hm (i) : Lebesgue (A i) := prismMeasurable (P.measurable i) _
  have hd : Pairwise (Disjoint on A) := fun _ _ h =>
    disjoint_left.mpr fun _ hx hy => disjoint_left.mp (P.disjoint h) hx.1 hy.1
  rw [he]
  refine ⟨(lemma_7_4_4_d A hm).1,?_⟩
  rw [(lemma_7_4_5 hm hd).2,integralOnPieces P Subtype.val (lemma_8_1_4 hf)]
  refine Finset.sum_congr rfl fun i _ => prismVolume _ ?_
  obtain ⟨x,hx,hi⟩ := i.property
  exact hi ▸ hn x hx

abbrev VolumeBelowSimpleGraph := @remark_8_1_8

end

end Tao.Analysis2.Chapter08
