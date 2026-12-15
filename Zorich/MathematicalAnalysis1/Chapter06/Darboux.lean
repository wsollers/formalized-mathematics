import Zorich.MathematicalAnalysis1.Chapter06.Partitions
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

namespace Zorich.MathematicalAnalysis1.Chapter06
noncomputable section
open Set Filter Topology MeasureTheory Finset
variable {a b c d e I : ℝ} {f g : ℝ → ℝ}

def Bounded (f : ℝ → ℝ) (a b : ℝ) := ∃ C : ℝ, ∀ x ∈ Set.Icc a b, |f x| ≤ C
lemma locate (p : Division a b) {x} (hx : x ∈ Set.Ioc a b) :
    ∃ i < p.n, x ∈ Set.Ioc (p.x i) (p.x (i+1)) := by
  have ex : ∃ i, x ≤ p.x i := ⟨p.n,p.last.symm ▸ hx.2⟩
  have hn := Nat.find_min' ex (show x ≤ p.x p.n by rw [p.last]; exact hx.2)
  have h := Nat.find_spec ex
  have hz : Nat.find ex ≠ 0 := by intro e; rw [e,p.first] at h; exact hx.1.not_ge h
  refine ⟨Nat.find ex - 1,by omega,lt_of_not_ge (Nat.find_min ex (by omega)),?_⟩
  rwa [Nat.sub_add_cancel (by omega)]

-- 355:66-356:27 proposition BoundedNecessary | Change one tag in a fixed fine partition. The positive width turns the two-sum bound into a local bound.
theorem proposition_6_1_1 (h : Proper f a b) : Bounded f a b := by
  obtain ⟨δ,hδ,H⟩ := (p355_l13 h.1).mp h 1 one_pos
  obtain ⟨q,hq⟩ := p353_l24 h.1 hδ
  let M i := |f (q.t i)| + 1 / dx q.p i
  obtain ⟨C,hC⟩ := (Set.finite_range (fun i : Fin q.p.n => M i.val)).bddAbove
  refine ⟨max |f a| C,fun x hx => ?_⟩
  rcases hx.1.eq_or_lt with rfl|ha
  · exact le_max_left _ _
  obtain ⟨i,hi,hx'⟩ := locate q.p (x := x) ⟨ha,hx.2⟩
  let r : Tagged a b := ⟨q.p,Function.update q.t i x,by
    intro j hj; by_cases e : j = i
    · subst j; simpa [cell] using (Set.Ioc_subset_Icc_self hx' : x ∈ cell q.p i)
    · simpa [e] using q.mem j hj⟩
  have u := H r q hq hq
  unfold definition_6_1_3 at u
  dsimp [r] at u
  rw [← sum_sub_distrib,sum_eq_single_of_mem i (mem_range.mpr hi)
    (by intro j _ ne; simp [ne]),Function.update_self,← sub_mul,abs_mul,
    abs_of_pos (width_pos q.p hi)] at u
  apply le_trans _ ((hC (Set.mem_range_self (⟨i,hi⟩ : Fin q.p.n))).trans (le_max_right _ _))
  dsimp [M]; linarith [abs_sub_abs_le_abs_sub (f x) (f (q.t i)),
    (lt_div_iff₀ (width_pos q.p hi)).mpr u]

-- 356:32-37 definition Refines | All the old cuts remain, including the endpoints.
def p356_l32 (p q : Division a b) := p.x '' Set.Iic p.n ⊆ q.x '' Set.Iic q.n

-- 356:38-45 claim BlockWidths | Apply the width identity separately to each block in the double indexing.
theorem p356_l38 (p : Division a b) (i : ℕ) (q : Division (p.x i) (p.x (i+1))) :
    ∑ j ∈ range q.n, dx q j = dx p i := widths q

-- 356:46-49 claim JointCuts | The union of the two finite systems retains all cuts.
theorem p356_l46 (p q : Division a b) :
    ∃ S : Set ℝ, S.Finite ∧ p.x '' Set.Iic p.n ⊆ S ∧ q.x '' Set.Iic q.n ⊆ S ∧
      S = p.x '' Set.Iic p.n ∪ q.x '' Set.Iic q.n :=
  ⟨_,((finite_Iic _).image _).union ((finite_Iic _).image _),subset_union_left,subset_union_right,rfl⟩

def low (f : ℝ → ℝ) (p : Division a b) (i : ℕ) := sInf (f '' cell p i)
def high (f : ℝ → ℝ) (p : Division a b) (i : ℕ) := sSup (f '' cell p i)
def weight (p : Division a b) (v : ℕ → ℝ) := ∑ i ∈ range p.n, v i * dx p i
lemma bounds (h : Bounded f a b) (p : Division a b) {i x} (hi : i < p.n)
    (hx : x ∈ cell p i) : low f p i ≤ f x ∧ f x ≤ high f p i := by
  obtain ⟨C,u⟩ := h
  exact ⟨csInf_le ⟨-C,by rintro _ ⟨y,hy,rfl⟩; exact (abs_le.mp (u y (inside p hi hy))).1⟩
    ⟨x,hx,rfl⟩,le_csSup ⟨C,by rintro _ ⟨y,hy,rfl⟩; exact (abs_le.mp (u y (inside p hi hy))).2⟩
    ⟨x,hx,rfl⟩⟩

-- 356:50-357:5 claim CellSpread | The bounded cell image has diameter equal to its supremum minus its infimum.
theorem p356_l50 (h : Bounded f a b) (p : Division a b) {i} (hi : i < p.n) :
    IsLUB {z | ∃ x ∈ cell p i, ∃ y ∈ cell p i, z = |f x - f y|} (high f p i-low f p i) := by
  constructor
  · rintro _ ⟨x,hx,y,hy,rfl⟩
    obtain ⟨u,v⟩ := bounds h p hi hx
    obtain ⟨s,t⟩ := bounds h p hi hy
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  · intro z hz
    have ne := (Set.nonempty_Icc.mpr (p.inc i hi).le).image f
    apply sub_le_iff_le_add.mpr
    apply csSup_le ne
    rintro _ ⟨x,hx,rfl⟩
    rw [← sub_le_iff_le_add']
    apply le_csInf ne
    rintro _ ⟨y,hy,rfl⟩
    linarith [(le_abs_self _).trans (hz (show |f x-f y| ∈ _ from ⟨x,hx,y,hy,rfl⟩))]

-- 357:14-96 estimate RefinementError | The contribution from each block is at most its oscillation times its original width.
theorem p357_l14 (h : Bounded f a b) (q : Tagged a b) {i} (hi : i < q.p.n)
    (r : Tagged (q.p.x i) (q.p.x (i+1))) :
    |definition_6_1_3 f r - f (q.t i)*dx q.p i| ≤
      (high f q.p i-low f q.p i)*dx q.p i := by
  rw [← p356_l38 q.p i r.p,mul_sum,mul_sum,definition_6_1_3,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro j hj
  have hj' := mem_range.mp hj
  rw [← sub_mul,abs_mul,abs_of_pos (width_pos r.p hj')]
  exact mul_le_mul_of_nonneg_right ((p356_l50 h q.p hi).1
    ⟨_,inside r.p hj' (r.mem j hj'),_,q.mem i hi,rfl⟩) (width_pos r.p hj').le

-- 360:25-44 definition DarbouxPair | Lower and upper weighted sums for one partition.
def definition_6_1_6 (f : ℝ → ℝ) (p : Division a b) := (weight p (low f p),weight p (high f p))

-- 360:45-48 estimate SumSandwich | (6.7) Every choice of tags lies between these two sums.
theorem p360_l45 (h : Bounded f a b) (q : Tagged a b) :
    weight q.p (low f q.p) ≤ definition_6_1_3 f q ∧
    definition_6_1_3 f q ≤ weight q.p (high f q.p) := by
  constructor <;> apply sum_le_sum <;> intro i hi <;>
    apply mul_le_mul_of_nonneg_right _ (width_pos q.p (mem_range.mp hi)).le
  · exact (bounds h q.p (mem_range.mp hi) (q.mem i (mem_range.mp hi))).1
  · exact (bounds h q.p (mem_range.mp hi) (q.mem i (mem_range.mp hi))).2

def values (f : ℝ → ℝ) (p : Division a b) :=
  {z | ∃ q : Tagged a b, q.p = p ∧ definition_6_1_3 f q = z}

-- 360:49-361:36 lemma ExtremalTags | (6.8) Approximate each extremum independently to within ε/(b−a); no attainment needed.
theorem lemma_6_1_1 (hab : a < b) (h : Bounded f a b) (p : Division a b) :
    IsGLB (values f p) (weight p (low f p)) ∧ IsLUB (values f p) (weight p (high f p)) := by
  have near (v : ℕ → ℝ) (ε : ℝ) (he : 0 < ε)
      (H : ∀ i < p.n, ∃ x ∈ cell p i, |v i - f x| < ε/(b-a)) :
      ∃ z ∈ values f p, |weight p v - z| < ε := by
    choose! t ht hv using H
    refine ⟨_,⟨⟨p,t,ht⟩,rfl,rfl⟩,?_⟩
    simp only [weight,definition_6_1_3,← sum_sub_distrib]
    apply lt_of_le_of_lt (abs_sum_le_sum_abs _ _)
    calc
      _ < ∑ i ∈ range p.n, ε/(b-a)*dx p i := by
        apply sum_lt_sum_of_nonempty (nonempty_range_iff.mpr p.pos.ne')
        intro i hi; have u := mem_range.mp hi
        rw [← sub_mul,abs_mul,abs_of_pos (width_pos p u)]
        exact mul_lt_mul_of_pos_right (hv i u) (width_pos p u)
      _ = ε := by rw [← mul_sum,widths,div_mul_cancel₀ _ (sub_ne_zero.mpr hab.ne')]
  constructor
  · refine ⟨by rintro _ ⟨q,rfl,rfl⟩; exact (p360_l45 h q).1,?_⟩
    intro z hz; by_contra! lt
    obtain ⟨y,hy,k⟩ := near (low f p) _ (sub_pos.mpr lt) (by
      intro i hi
      have ne := (Set.nonempty_Icc.mpr (p.inc i hi).le).image f
      obtain ⟨_,⟨x,hx,rfl⟩,u⟩ := exists_lt_of_csInf_lt ne
        (lt_add_of_pos_right (low f p i) (div_pos (sub_pos.mpr lt) (sub_pos.mpr hab)))
      exact ⟨x,hx,by rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (bounds h p hi hx).1)]; linarith⟩)
    linarith [hz hy,(abs_lt.mp k).1]
  · refine ⟨by rintro _ ⟨q,rfl,rfl⟩; exact (p360_l45 h q).2,?_⟩
    intro z hz; by_contra! lt
    obtain ⟨y,hy,k⟩ := near (high f p) _ (sub_pos.mpr lt) (by
      intro i hi
      have ne := (Set.nonempty_Icc.mpr (p.inc i hi).le).image f
      obtain ⟨_,⟨x,hx,rfl⟩,u⟩ := exists_lt_of_lt_csSup ne
        (sub_lt_self (high f p i) (div_pos (sub_pos.mpr lt) (sub_pos.mpr hab)))
      exact ⟨x,hx,by rw [abs_of_nonneg (sub_nonneg.mpr (bounds h p hi hx).2)]; linarith⟩)
    linarith [hz hy,(abs_lt.mp k).2]

-- 360:55-56 remark UnattainedCellSupremum | Footnote 1: resetting the last value of the identity loses the supremum.
theorem p360_l55 : ∃ f : ℝ → ℝ, IsLUB (f '' Set.Icc 0 1) 1 ∧ 1 ∉ f '' Set.Icc 0 1 := by
  refine ⟨fun x => if x = 1 then 0 else x,?_⟩
  have h : (fun x : ℝ => if x = 1 then 0 else x) '' Set.Icc 0 1 = Set.Ico 0 1 := by
    ext x; constructor
    · rintro ⟨y,⟨u,v⟩,rfl⟩; dsimp only; split <;> simp_all [lt_of_le_of_ne]
    · intro hx; exact ⟨x,⟨hx.1,hx.2.le⟩,if_neg hx.2.ne⟩
  rw [h]; exact ⟨isLUB_Ico zero_lt_one,by simp⟩

-- 361:39-65 proposition CommonDarbouxLimit | (6.9) Both sums converge to exactly the tagged limit.
theorem proposition_6_1_3 (hab : a < b) (h : Bounded f a b) : HasRiemann f a b I ↔
    Tendsto (fun q : Tagged a b => weight q.p (low f q.p)) (FineFilter a b) (𝓝 I) ∧
    Tendsto (fun q : Tagged a b => weight q.p (high f q.p)) (FineFilter a b) (𝓝 I) := by
  constructor
  · intro H
    constructor <;> rw [Metric.tendsto_nhds] <;> intro ε he <;>
      obtain ⟨δ,hd,k⟩ := H _ (half_pos he) <;>
      refine fine_basis.eventually_iff.mpr ⟨δ,hd,fun q hq => ?_⟩ <;>
      have u := lemma_6_1_1 hab h q.p <;>
      have l : I-ε/2 ≤ weight q.p (low f q.p) := u.1.2 (by
        rintro _ ⟨r,hr,rfl⟩; linarith [(abs_lt.mp (k r (hr.symm ▸ hq))).2]) <;>
      have v : weight q.p (high f q.p) ≤ I+ε/2 := u.2.2 (by
        rintro _ ⟨r,hr,rfl⟩; linarith [(abs_lt.mp (k r (hr.symm ▸ hq))).1]) <;>
      obtain ⟨s,t⟩ := p360_l45 h q <;> rw [Real.dist_eq,abs_lt] <;> constructor <;> linarith
  · rintro ⟨u,v⟩
    exact p354_l23.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le u v
      (fun q => (p360_l45 h q).1) (fun q => (p360_l45 h q).2))

abbrev BoundedNecessary := @proposition_6_1_1
abbrev Refines := @p356_l32
abbrev BlockWidths := @p356_l38
abbrev JointCuts := @p356_l46
abbrev CellSpread := @p356_l50
abbrev RefinementError := @p357_l14
abbrev DarbouxPair := @definition_6_1_6
abbrev SumSandwich := @p360_l45
abbrev ExtremalTags := @lemma_6_1_1
abbrev UnattainedCellSupremum := @p360_l55
abbrev CommonDarbouxLimit := @proposition_6_1_3
end
end Zorich.MathematicalAnalysis1.Chapter06
