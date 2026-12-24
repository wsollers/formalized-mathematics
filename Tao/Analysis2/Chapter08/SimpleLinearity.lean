import Tao.Analysis2.Chapter08.SimpleVanishing

/-! Proposition 8.1.10(b)–(d). Use all levels, including zero
when attained, for the two partitions. Each function and its
sum are constant on their common rectangular refinement. -/

namespace Tao.Analysis2.Chapter08

noncomputable section
open Set Chapter07
open scoped Classical ENNReal Function

variable {n : ℕ} {Ω : Set (Coordinates n)} {f g : Coordinates n → ℝ}
variable {I J : Type}

def Pieces.refine (P : Pieces Ω I) (Q : Pieces Ω J) : Pieces Ω (I × J) where
  sets p := P.sets p.1 ∩ Q.sets p.2
  measurable p := (lemma_7_4_4_c (P.measurable _) (Q.measurable _)).1
  subset p := inter_subset_left.trans (P.subset _)
  disjoint := by
    intro p q h
    apply disjoint_left.mpr
    intro x hx hy
    exact h (Prod.ext (Classical.byContradiction fun hn => disjoint_left.mp (P.disjoint hn) hx.1 hy.1)
      (Classical.byContradiction fun hn => disjoint_left.mp (Q.disjoint hn) hx.2 hy.2))

theorem p183_l66 (hf : SimpleOn Ω f) : (⋃ i, (levelPieces hf).sets i) = Ω := by
  ext x
  rw [mem_iUnion]
  exact ⟨fun ⟨_,hi⟩ => hi.1,coverByLevels hf x⟩

abbrev LevelPartitionCovers := @p183_l66

theorem p184_l03 (hf : SimpleOn Ω f) (hg : SimpleOn Ω g) :
    letI := hf.2.fintype
    letI := hg.2.fintype
    let R := (levelPieces hf).refine (levelPieces hg)
    EqOn f (R.sum (fun p => p.1.val)) Ω ∧
    EqOn g (R.sum (fun p => p.2.val)) Ω ∧
    EqOn (fun x => f x + g x) (R.sum (fun p => p.1.val + p.2.val)) Ω := by
  letI := hf.2.fintype
  letI := hg.2.fintype
  let R := (levelPieces hf).refine (levelPieces hg)
  have h (c : (f '' Ω) × (g '' Ω) → ℝ) (x) (hx : x ∈ Ω) :
      R.sum c x = c (⟨f x,mem_image_of_mem _ hx⟩,⟨g x,mem_image_of_mem _ hx⟩) :=
    R.sumOnPiece c ⟨⟨hx,rfl⟩,hx,rfl⟩
  exact ⟨fun x hx => (h (fun p => p.1.val) x hx).symm,
    fun x hx => (h (fun p => p.2.val) x hx).symm,
    fun x hx => (h (fun p => p.1.val + p.2.val) x hx).symm⟩

abbrev CommonLevelRefinement := @p184_l03

theorem levelNonnegative (h : ∀ x ∈ Ω, 0 ≤ f x) (i : f '' Ω) : 0 ≤ i.val := by
  obtain ⟨x,hx,hi⟩ := i.property
  exact hi ▸ h x hx

theorem proposition_8_1_10_b (hf : SimpleOn Ω f) (hg : SimpleOn Ω g)
    (hn : ∀ x ∈ Ω, 0 ≤ f x) (hm : ∀ x ∈ Ω, 0 ≤ g x) :
    simpleIntegral Ω (fun x => f x + g x) = simpleIntegral Ω f + simpleIntegral Ω g := by
  letI := hf.2.fintype
  letI := hg.2.fintype
  let R := (levelPieces hf).refine (levelPieces hg)
  obtain ⟨h₁,h₂,h₃⟩ := p184_l03 hf hg
  rw [integralOnPieces R _ h₃,integralOnPieces R _ h₁,integralOnPieces R _ h₂,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun p _ => by
    rw [ENNReal.ofReal_add (levelNonnegative hn p.1) (levelNonnegative hm p.2),add_mul]

abbrev SimpleIntegralAddition := @proposition_8_1_10_b

theorem proposition_8_1_10_c (hf : SimpleOn Ω f) {c : ℝ} (hc : 0 ≤ c) :
    simpleIntegral Ω (fun x => c * f x) = ENNReal.ofReal c * simpleIntegral Ω f := by
  letI := hf.2.fintype
  let P := levelPieces hf
  have h : EqOn (fun x => c * f x) (P.sum (fun i => c * i.val)) Ω := by
    intro x hx
    exact (P.sumOnPiece (fun i => c * i.val)
      (i := ⟨f x,mem_image_of_mem _ hx⟩) ⟨hx,rfl⟩).symm
  rw [integralOnPieces P _ h,integralOnPieces P _ (lemma_8_1_4 hf),Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [ENNReal.ofReal_mul hc,mul_assoc]

abbrev SimpleIntegralScaling := @proposition_8_1_10_c

theorem proposition_8_1_10_d (hf : SimpleOn Ω f) (hg : SimpleOn Ω g)
    (hn : ∀ x ∈ Ω, 0 ≤ f x) (hle : ∀ x ∈ Ω, f x ≤ g x) :
    simpleIntegral Ω f ≤ simpleIntegral Ω g := by
  have hs : SimpleOn Ω (fun x => g x - f x) := by
    have h := (lemma_8_1_3 hg (lemma_8_1_3 hf hg (-1)).2 0).1
    simpa only [neg_one_mul,sub_eq_add_neg] using h
  have he := proposition_8_1_10_b hf hs hn (fun x hx => sub_nonneg.mpr (hle x hx))
  simp only [add_sub_cancel] at he
  exact le_trans le_self_add he.ge

abbrev SimpleIntegralMonotonicity := @proposition_8_1_10_d

end

end Tao.Analysis2.Chapter08
