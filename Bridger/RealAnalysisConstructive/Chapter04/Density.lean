import Bridger.RealAnalysisConstructive.Chapter04.Limits

namespace Bridger.RealAnalysisConstructive.Chapter04
noncomputable section
open Set Filter Chapter03
open scoped Topology
variable {a b l r x e : ℝ} {S T : Set ℝ}

def definition_4_2_7 (S T : Set ℝ) :=
  S ⊆ T ∧ ∀ l r, (Ioo l r ∩ T).Nonempty → (Ioo l r ∩ S).Nonempty
abbrev DenseIn := definition_4_2_7
def Approx (S T : Set ℝ) := ∀ x ∈ T, ∀ e > 0, ∃ y ∈ S, |y-x| < e
def BySeq (S T : Set ℝ) := ∀ x ∈ T, ∃ s : SeqR, (∀ n, s n ∈ S) ∧ Lim s x

theorem p166_l28 (h : DenseIn S T) (i : x ∈ T) :
    ∃ s : SeqR, (∀ n, s n ∈ S ∧ |s n-x| < 1/((n:ℝ)+1)) ∧ Lim s x := by
  have aux (n : ℕ) : ∃ z ∈ S, |z-x| < 1/((n:ℝ)+1) := by
    let u := 1/((n:ℝ)+1)
    have t : 0 < u := by unfold u; positivity
    obtain ⟨z,⟨p,q⟩,k⟩ := h.2 (x-u) (x+u) ⟨x,⟨by linarith,by linarith⟩,i⟩
    exact ⟨z,k,show |z-x| < u from abs_lt.mpr ⟨by linarith,by linarith⟩⟩
  choose s k using aux
  refine ⟨s,k,Metric.tendsto_nhds.mpr ?_⟩
  intro e p
  filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
    (gt_mem_nhds p)] with n t
  rw [Real.dist_eq]; exact (k n).2.trans t

theorem proposition_4_2_8_12 (h : DenseIn S T) : BySeq S T := by
  intro x i
  obtain ⟨s,k,v⟩ := p166_l28 h i
  exact ⟨s,fun n => (k n).1,v⟩
theorem proposition_4_2_8_23 (h : BySeq S T) : Approx S T := by
  intro x i e p
  obtain ⟨s,k,v⟩ := h x i
  obtain ⟨n,t⟩ := (Metric.tendsto_nhds.mp v e p).exists
  exact ⟨s n,k n,by rwa [Real.dist_eq] at t⟩
theorem proposition_4_2_8_31 (sub : S ⊆ T) (h : Approx S T) : DenseIn S T := by
  refine ⟨sub,?_⟩
  rintro l r ⟨x,⟨i,j⟩,k⟩
  obtain ⟨y,u,v⟩ := h x k _ (lt_min (sub_pos.mpr i) (sub_pos.mpr j))
  obtain ⟨w,z⟩ := lt_min_iff.mp v
  exact ⟨y,⟨by linarith [(abs_lt.mp w).1],by linarith [(abs_lt.mp z).2]⟩,u⟩
lemma near (h : DenseIn S T) : Approx S T :=
  proposition_4_2_8_23 (proposition_4_2_8_12 h)
theorem proposition_4_2_8 (sub : S ⊆ T) :
    (DenseIn S T ↔ BySeq S T) ∧ (DenseIn S T ↔ Approx S T) ∧
    (DenseIn S T ↔ T ⊆ closure S) := by
  refine ⟨⟨proposition_4_2_8_12,fun k => proposition_4_2_8_31 sub (proposition_4_2_8_23 k)⟩,
    ⟨near,proposition_4_2_8_31 sub⟩,?_⟩
  constructor
  · intro h x i
    rw [Metric.mem_closure_iff]
    simpa only [Real.dist_eq,abs_sub_comm x] using near h x i
  · intro h
    apply proposition_4_2_8_31 sub
    intro x i
    simpa only [Real.dist_eq,abs_sub_comm x] using Metric.mem_closure_iff.mp (h i)

theorem remark_4_2_9 (i : x ∈ S) : (∀ _n : ℕ, x ∈ S) ∧ Lim (fun _ => x) x :=
  ⟨fun _ => i,tendsto_const_nhds⟩

theorem example_4_2_10_rat : DenseIn (range (fun q : ℚ => (q:ℝ))) univ := by
  refine ⟨subset_univ _,?_⟩
  rintro l r ⟨_,⟨i,j⟩,_⟩
  obtain ⟨q,u,v⟩ := exists_rat_btwn (i.trans j)
  exact ⟨q,⟨u,v⟩,q,rfl⟩

theorem p166_l15 (x : ℝ) :
    ∃ r : ℕ → ℚ, (∀ n, |(r n:ℝ)-x| < 1/((n:ℝ)+1)) ∧ Lim (fun n => (r n:ℝ)) x := by
  obtain ⟨s,h,l⟩ := p166_l28 example_4_2_10_rat (mem_univ x)
  have a (n : ℕ) : ∃ q : ℚ, (q:ℝ) = s n := (h n).1
  choose r w using a
  exact ⟨r,fun n => by rw [w]; exact (h n).2,by simpa only [w] using l⟩

def rationals (a b : ℚ) : Set ℝ := (fun q : ℚ => (q:ℝ)) '' Icc a b
theorem example_4_2_10_interval (a b : ℚ) : DenseIn (rationals a b) (Icc a b) := by
  constructor
  · rintro _ ⟨q,⟨i,j⟩,rfl⟩
    exact ⟨by exact_mod_cast i,by exact_mod_cast j⟩
  · rintro l r ⟨x,⟨i,j⟩,u,v⟩
    obtain ⟨q,p,t⟩ := exists_rat_btwn (i.trans j)
    have o : a ≤ b := by exact_mod_cast u.trans v
    refine ⟨_,?_,max a (min b q),⟨le_max_left _ _,max_le o (min_le_left _ _)⟩,rfl⟩
    push_cast
    exact ⟨lt_max_of_lt_right (lt_min (i.trans_le v) p),max_lt (u.trans_lt j)
      ((min_le_right _ _).trans_lt t)⟩

lemma interiorRoom (o : a < b) (h : (Ioo l r ∩ Icc a b).Nonempty) :
    max a l < min b r := by
  obtain ⟨_,⟨i,j⟩,u,v⟩ := h
  exact max_lt (lt_min o (u.trans_lt j)) (lt_min (i.trans_le v) (i.trans j))

theorem example_4_2_10_open (o : a < b) : DenseIn (Ioo a b) (Icc a b) := by
  refine ⟨Ioo_subset_Icc_self,fun l r h => ?_⟩
  obtain ⟨x,u,v⟩ := exists_between (interiorRoom o h)
  obtain ⟨c,d⟩ := max_lt_iff.mp u
  obtain ⟨e,f⟩ := lt_min_iff.mp v
  exact ⟨x,⟨d,f⟩,c,e⟩
lemma enlarge {U : Set ℝ} (h : DenseIn S T) (i : S ⊆ U) (j : U ⊆ T) : DenseIn U T := by
  refine ⟨j,fun l r t => ?_⟩
  obtain ⟨x,k,m⟩ := h.2 l r t
  exact ⟨x,k,i m⟩
theorem example_4_2_10_left (o : a < b) : DenseIn (Ioc a b) (Icc a b) :=
  enlarge (example_4_2_10_open o) (fun _ i => ⟨i.1,i.2.le⟩) (fun _ i => ⟨i.1.le,i.2⟩)
theorem example_4_2_10_right (o : a < b) : DenseIn (Ico a b) (Icc a b) :=
  enlarge (example_4_2_10_open o) (fun _ i => ⟨i.1.le,i.2⟩) (fun _ i => ⟨i.1,i.2.le⟩)

def definition_4_2_14 (a b : ℝ) (c : List ℝ) :=
  {x ∈ Icc a b | ∀ y ∈ c, 0 < |x-y|}
abbrev Punctured := definition_4_2_14

theorem exercise_4_2_2_hint (c : List ℝ) (o : l < r) :
    ∃ x ∈ Ioo l r, ∀ y ∈ c, 0 < |x-y| := by
  induction c generalizing l r with
  | nil =>
    obtain ⟨x,p,q⟩ := exists_between o
    exact ⟨x,⟨p,q⟩,by simp⟩
  | cons y c ih =>
    let u := l+(r-l)/3
    let v := l+2*(r-l)/3
    have p : l < u := by unfold u; linarith
    have q : u < v := by unfold u v; linarith
    have t : v < r := by unfold v; linarith
    have alt := Chapter01.lemma_1_6_10 (A := Chapter02.name u) (B := Chapter02.name v)
      (by simpa [Chapter01.realLt] using q) (Chapter02.name y)
    simp only [Chapter01.realLt,Chapter02.name_val] at alt
    rcases alt with h|h
    · obtain ⟨x,i,k⟩ := ih p
      exact ⟨x,⟨i.1,i.2.trans (q.trans t)⟩,by
        simpa only [List.forall_mem_cons] using And.intro
          (abs_pos.mpr (sub_ne_zero.mpr (i.2.trans h).ne)) k⟩
    · obtain ⟨x,i,k⟩ := ih t
      exact ⟨x,⟨p.trans (q.trans i.1),i.2⟩,by
        simpa only [List.forall_mem_cons] using And.intro
          (abs_pos.mpr (sub_ne_zero.mpr (h.trans i.1).ne')) k⟩

theorem exercise_4_2_2 (o : a < b) (c : List ℝ) : DenseIn (Punctured a b c) (Icc a b) := by
  refine ⟨fun _ h => h.1,fun l r h => ?_⟩
  obtain ⟨x,⟨u,v⟩,k⟩ := exercise_4_2_2_hint c (interiorRoom o h)
  obtain ⟨s,t⟩ := max_lt_iff.mp u
  obtain ⟨w,z⟩ := lt_min_iff.mp v
  exact ⟨x,⟨t,z⟩,⟨s.le,w.le⟩,k⟩
theorem proposition_4_2_15_corrected (o : a < b) (c : List ℝ) (i : x ∈ Icc a b) (p : 0 < e) :
    ∃ y ∈ Icc a b, |x-y| < e ∧ ∀ z ∈ c, 0 < |y-z| := by
  obtain ⟨y,⟨u,v⟩,w⟩ := near (exercise_4_2_2 o c) x i e p
  exact ⟨y,u,by rwa [abs_sub_comm],v⟩
theorem proposition_4_2_15_counterexample :
    Punctured 0 0 [0] = ∅ ∧ ¬ DenseIn (Ioo 0 0) (Icc 0 0) := by
  refine ⟨eq_empty_iff_forall_notMem.mpr ?_,?_⟩
  · intro x h
    have w := h.2 0 (by simp)
    rw [le_antisymm h.1.2 h.1.1,sub_zero,abs_zero] at w
    exact lt_irrefl _ w
  intro h
  obtain ⟨x,i,_⟩ := near h 0 ⟨le_rfl,le_rfl⟩ 1 one_pos
  exact (lt_irrefl _) (i.1.trans i.2)

theorem p172_l23_counterexample : ¬ DenseIn (Punctured 0 0 [0]) (Icc 0 0) := by
  rw [proposition_4_2_15_counterexample.1]
  intro h
  obtain ⟨_,w,_⟩ := near h 0 ⟨le_rfl,le_rfl⟩ 1 one_pos
  exact w

abbrev RelativeDensity := @definition_4_2_7
abbrev RemoveOnlyPoint := @p172_l23_counterexample
abbrev ReciprocalSampling := @p166_l28
abbrev DenseSequences := @proposition_4_2_8_12
abbrev SequenceApproximation := @proposition_4_2_8_23
abbrev ApproximationDensity := @proposition_4_2_8_31
abbrev DensityEquivalences := @proposition_4_2_8
abbrev ConstantApproximation := @remark_4_2_9
abbrev RationalDensity := @example_4_2_10_rat
abbrev RationalApproximants := @p166_l15
abbrev RationalSegmentDensity := @example_4_2_10_interval
abbrev InteriorDensity := @example_4_2_10_open
abbrev MissingLeftDensity := @example_4_2_10_left
abbrev MissingRightDensity := @example_4_2_10_right
abbrev FinitePunctures := @definition_4_2_14
abbrev AvoidByThirds := @exercise_4_2_2_hint
abbrev FiniteRemovalDensity := @exercise_4_2_2
abbrev NearbyUnpuncturedPoint := @proposition_4_2_15_corrected
abbrev PuncturedSingleton := @proposition_4_2_15_counterexample
end
end Bridger.RealAnalysisConstructive.Chapter04
