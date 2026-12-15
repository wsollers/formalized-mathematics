import Tao.Analysis1.Chapter11.Continuous
import Tao.Analysis1.Chapter09.Jumps
import Tao.Analysis1.Chapter07.Positive

noncomputable section
namespace Tao.Analysis1.Chapter11
open Set Chapter07 Chapter09
open scoped Classical Topology
variable {I J : Set ℝ} {P : Finset (Set ℝ)} {f : ℝ → ℝ} {a b d t u : ℝ}

theorem p306_l20 (p : Part (Icc a b) P) (h : MonotoneOn f (Icc a b))
    (m : ∀ J ∈ P, width J = d ∨ J.Subsingleton) :
    weighted id P (highCell f) - weighted id P (lowCell f) ≤ inc f (Icc a b)*d := by
  rw [weighted_all,weighted_all,← Finset.sum_sub_distrib,lemma_11_8_4 p f,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro J j
  rcases J.eq_empty_or_nonempty with rfl|n
  · simp
  have l := le_csInf n (show a ∈ lowerBounds J from fun _ k => (p.sub J j k).1)
  have r := csSup_le n (show b ∈ upperBounds J from fun _ k => (p.sub J j k).2)
  have e := exercise_11_1_1_hint (p.cell J j) n
  have A : highCell f J ≤ f (sSup J) := by
    apply csSup_le (n.image f)
    rintro _ ⟨x,k,rfl⟩
    exact h (p.sub J j k) ⟨l.trans e.1,r⟩ (e.2.2 k).2
  have B : f (sInf J) ≤ lowCell f J := by
    apply le_csInf (n.image f)
    rintro _ ⟨x,k,rfl⟩
    exact h ⟨l,e.1.trans r⟩ (p.sub J j k) (e.2.2 k).1
  rcases m J j with z|z
  · rw [← sub_mul,← z]
    exact mul_le_mul_of_nonneg_right (sub_le_sub A B) (positiveId _ J (p.cell J j) (p.sub J j))
  rw [z.eq_singleton_of_mem n.some_mem]; simp
abbrev TelescopeMonotoneGrid := @p306_l20

theorem incSegment (k : a < b) (h : MonotoneOn f (Icc a b)) :
    RiemannIntegrable (Icc a b) f := by
  have l := left_mem_Icc.mpr k.le
  have r := right_mem_Icc.mpr k.le
  have B : Bound (Icc a b) f := by
    refine ⟨max (-f a) (f b),fun x m => abs_le.mpr ⟨?_,?_⟩⟩
    · linarith [h l m m.1,le_max_left (-f a) (f b)]
    exact (h m r m.2).trans (le_max_right _ _)
  refine ⟨_,byGap (positiveId _) ?_⟩
  intro ε e
  obtain ⟨δ,y,z⟩ := exists_pos_mul_lt e (inc f (Icc a b))
  obtain ⟨n,_,q,P,p,_,s⟩ := p303_l06 (edgeCO k.le) k y
  have w := p.union (Part.one (boxPt (a := b))) boxCC
    (show Ico a b ∪ {b} = Icc a b by ext; simp; grind)
    (by rw [disjoint_left]; simp; grind)
  obtain ⟨L,R,v,A,D⟩ := w.bracket B id
  refine ⟨L,R,v,?_⟩
  rw [A,D]
  apply lt_of_le_of_lt (p306_l20 w h (d := (b-a)/n) ?_)
  · have j : 0 ≤ inc f (Icc a b) := by
      rw [(edgeCC k.le).value]; exact sub_nonneg.mpr (h l r k.le)
    exact (mul_le_mul_of_nonneg_left q.le j).trans_lt z
  intro J j
  rcases Finset.mem_union.mp j with j|j
  · exact .inl (s J j)
  rw [Finset.mem_singleton.mp j]; exact .inr subsingleton_singleton

theorem proposition_11_6_1 (h : MonotoneOn f (Icc a b) ∨ AntitoneOn f (Icc a b)) :
    RiemannIntegrable (Icc a b) f := by
  rcases lt_trichotomy a b with k|rfl|k
  · rcases h with h|h
    · exact incSegment k h
    obtain ⟨_,v⟩ := incSegment k (f := -f) (fun _ m _ n l => neg_le_neg (h m n l))
    exact ⟨_,by simpa using v.neg⟩
  · rw [Icc_self]; exact ⟨_,remark_11_3_8 subsingleton_singleton f⟩
  rw [Icc_eq_empty_of_lt k]; exact ⟨_,remark_11_3_8 subsingleton_empty f⟩
abbrev IntegrateMonotoneSegment := @proposition_11_6_1

theorem p295_l41 : RiemannIntegrable (Icc 0 1) id ∧ ¬ PC (Icc 0 1) id := by
  refine ⟨proposition_11_6_1 (.inl (fun _ _ _ _ h => h)),?_⟩
  rintro ⟨P,p,v⟩
  have z : ∀ J ∈ P, inc id J = 0 := by
    intro J j
    obtain ⟨c,e⟩ := v J j
    rcases J.eq_empty_or_nonempty with rfl|⟨x,m⟩
    · simp
    have u : J.Subsingleton := fun y k z l => (e y k).trans (e z l).symm
    rw [u.eq_singleton_of_mem m,inc_pt]
  have a := lemma_11_8_4 p id
  rw [Finset.sum_eq_zero z,(edgeCC zero_le_one).value] at a
  norm_num at a
abbrev IntegralStrictlyExtendsSteps := p295_l41

theorem remark_11_6_2 (q : ℕ ≃ ℚ) :
    StrictMono (Staircase q) ∧ ¬ PiecewiseContinuous (Icc 0 1) (Staircase q) := by
  refine ⟨exercise_9_8_5_a q,?_⟩
  rintro ⟨P,p,c⟩
  have z : ∀ J ∈ P, inc id J = 0 := by
    intro J j
    rcases (p.cell J j).cases with k|⟨a,b,l,e⟩
    · rcases J.eq_empty_or_nonempty with rfl|n
      · simp
      rw [k.eq_singleton_of_mem n.some_mem]; simp
    obtain ⟨r,u,v⟩ := exists_rat_btwn l
    exact (exercise_9_8_5_b q r ((c J j _ (e.2.1 ⟨u,v⟩)).continuousAt
      (Filter.mem_of_superset (Ioo_mem_nhds u v) e.2.1))).elim
  have t := lemma_11_8_4 p id
  rw [Finset.sum_eq_zero z,(edgeCC zero_le_one).value] at t
  norm_num at t
abbrev DenseJumpsNotPiecewiseContinuous := remark_11_6_2

theorem corollary_11_6_3 (i : Box I) (h : MonotoneOn f I ∨ AntitoneOn f I) (B : Bound I f) :
    RiemannIntegrable I f :=
  exercise_11_6_1_hint i B fun _ _ _ s =>
    proposition_11_6_1 (h.imp (fun k => k.mono s) (fun k => k.mono s))
abbrev IntegrateBoundedMonotone := @corollary_11_6_3
abbrev exercise_11_6_1 := @corollary_11_6_3
abbrev MonotoneCoreProof := @exercise_11_6_1

def exercise_11_6_2_definition (I : Set ℝ) (f : ℝ → ℝ) :=
  ∃ P, Part I P ∧ ∀ J ∈ P, MonotoneOn f J ∨ AntitoneOn f J
abbrev PiecewiseMonotone := exercise_11_6_2_definition
theorem exercise_11_6_2 (h : PiecewiseMonotone I f) (B : Bound I f) : RiemannIntegrable I f := by
  obtain ⟨P,p,v⟩ := h
  exact exercise_11_5_1_hint p (positiveId _) fun J j =>
    corollary_11_6_3 (p.cell J j) (v J j) (B.sub (p.sub J j))
abbrev IntegrateMonotonePieces := @exercise_11_6_2

theorem RIcc (h : a ≤ b) (c : ℝ) : RI (Icc a b) (fun _ => c) (c*(b-a)) := by
  have e : width (Icc a b) = b-a := (edgeCC h).value id
  rw [← e]; exact theorem_11_4_1_f boxCC (by simp)

theorem RI.dropLeft (h : RI (Icc a b) f t) : RI (Ioc a b) f t := by
  by_cases k : a ≤ b
  · have p := h.restrict boxOC Ioc_subset_Icc_self
    have e := (remark_11_3_8 (subsingleton_singleton (a := a)) f).join p boxCC (positiveId _)
      (show {a} ∪ Ioc a b = Icc a b by ext; simp; grind) (by rw [disjoint_left]; simp <;> grind)
    rw [h.unique e,zero_add]; exact p
  rw [Icc_eq_empty_of_lt (not_le.mp k)] at h
  rw [Ioc_eq_empty (fun l => k l.le)]; exact h

theorem RI.dropRight (h : RI (Icc a b) f t) : RI (Ico a b) f t := by
  by_cases k : a ≤ b
  · have p := h.restrict boxCO Ico_subset_Icc_self
    have e := p.join (remark_11_3_8 (subsingleton_singleton (a := b)) f) boxCC (positiveId _)
      (show Ico a b ∪ {b} = Icc a b by ext; simp; grind) (by rw [disjoint_left]; simp <;> grind)
    rw [h.unique e,add_zero]; exact p
  rw [Icc_eq_empty_of_lt (not_le.mp k)] at h
  rw [Ico_eq_empty (fun l => k l.le)]; exact h

theorem RI.append {c : ℝ} (h : RI (Icc a b) f t) (k : RI (Icc b c) f u)
    (l : a ≤ b) (r : b ≤ c) : RI (Icc a c) f (t+u) :=
  h.join (RI.dropLeft k) boxCC (positiveId _)
    (by ext; simp; grind) (by rw [disjoint_left]; simp; grind)

theorem RI.subinterval (h : RI I f t) (k : RI J f u) (s : J ⊆ I) (v : ∀ x ∈ I, 0 ≤ f x) :
    u ≤ t := (theorem_11_4_1_g k h.box s).mono h (by
  intro x m; by_cases n : x ∈ J <;> simp [n]; exact v x m)

end Tao.Analysis1.Chapter11
