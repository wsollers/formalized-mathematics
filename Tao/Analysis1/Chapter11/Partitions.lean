import Tao.Analysis1.Chapter11.Intervals

noncomputable section
namespace Tao.Analysis1.Chapter11
open Set
open scoped Classical

variable {I J K : Set ℝ} {P : Finset (Set ℝ)} {a b : ℝ}

theorem Part.two (i : Box I) (j : Box J) (k : Box K) (s : J ∪ K = I)
    (d : Disjoint J K) : Part I {J,K} := by
  subst I
  rw [Set.disjoint_left] at d
  refine ⟨i,?_,?_,?_,?_⟩ <;> simp [subset_def] <;> grind

theorem Part.clip (p : Part I P) (j : Box J) (s : J ⊆ I) :
    Part J (P.image fun K => K ∩ J) := by
  refine ⟨j,?_,?_,?_,?_⟩
  · intro L m; obtain ⟨K,k,rfl⟩ := Finset.mem_image.mp m; exact (p.cell K k).inter j
  · intro L m; obtain ⟨K,k,rfl⟩ := Finset.mem_image.mp m; exact inter_subset_right
  · intro x h; obtain ⟨K,k,t⟩ := p.cover x (s h)
    exact ⟨_,Finset.mem_image.mpr ⟨K,k,rfl⟩,t,h⟩
  intro L m M n
  obtain ⟨A,u,rfl⟩ := Finset.mem_image.mp m
  obtain ⟨B,v,rfl⟩ := Finset.mem_image.mp n
  intro x h k
  rw [p.unique _ u _ v x h.1 k.1]

theorem Part.union (p : Part I P) {Q : Finset (Set ℝ)} (q : Part J Q) (k : Box K)
    (e : I ∪ J = K) (d : Disjoint I J) : Part K (P ∪ Q) := by
  subst K
  rw [disjoint_left] at d
  refine ⟨k,?_,?_,?_,?_⟩
  · intro L m; exact (Finset.mem_union.mp m).elim (p.cell L) (q.cell L)
  · intro L m
    exact (Finset.mem_union.mp m).elim (fun t => (p.sub L t).trans subset_union_left)
      (fun t => (q.sub L t).trans subset_union_right)
  · intro x h
    rcases h with u|u
    · obtain ⟨L,l,m⟩ := p.cover x u; exact ⟨L,Finset.mem_union_left _ l,m⟩
    obtain ⟨L,l,m⟩ := q.cover x u; exact ⟨L,Finset.mem_union_right _ l,m⟩
  intro L l M m x u v
  rcases Finset.mem_union.mp l with l|l <;> rcases Finset.mem_union.mp m with m|m
  · exact p.unique _ l _ m x u v
  · exact (d (p.sub L l u) (q.sub M m v)).elim
  · exact (d (p.sub M m v) (q.sub L l u)).elim
  exact q.unique _ l _ m x u v

theorem Part.split (i : Box I) (a : ℝ) : Part I {I ∩ Iio a,I ∩ Ici a} :=
  Part.two i (i.cut inter_subset_left (i.mid.inter ordConnected_Iio))
    (i.cut inter_subset_left (i.mid.inter ordConnected_Ici))
    (by ext; simp; grind) (by rw [disjoint_left]; simp; grind)

theorem Part.eraseEmpty (p : Part I P) : Part I (P.erase ∅) := by
  by_cases t : ∅ ∈ P
  · simpa using p287_l24 p t (by simpa using p.base)
  rw [Finset.erase_eq_of_notMem t]; exact p

theorem Part.flat (i : Box I) (h : ∀ J ∈ P, Box J)
    (u : ∀ x, x ∈ I ↔ ∃ J ∈ P, x ∈ J)
    (d : ∀ J ∈ P, ∀ K ∈ P, ∀ x ∈ J, x ∈ K → J = K) : Part I P :=
  ⟨i,h,fun J j x m => (u x).mpr ⟨J,j,m⟩,fun x => (u x).mp,d⟩

set_option maxHeartbeats 2000000 in
theorem examples_11_1_12_valid :
    Part (Icc 1 8) {{1},Ioo 1 3,Ico 3 5,{5},Ioc 5 8,∅} ∧
    Part (Icc 1 8) {{1},Ioo 1 3,Ico 3 5,{5},Ioc 5 8} := by
  constructor <;> apply Part.flat boxCC
  · simp [boxPt,boxOO,boxCO,boxOC,boxEmpty]
  · simp
    grind
  · intro J j K k x hx hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at j k
    rcases j with (rfl | rfl | rfl | rfl | rfl | rfl) <;> rcases k with (rfl | rfl | rfl | rfl | rfl | rfl) <;> first | rfl | simp_all <;> linarith
  · simp [boxPt,boxOO,boxCO,boxOC,boxEmpty]
  · simp
    grind
  · intro J j K k x hx hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at j k
    rcases j with (rfl | rfl | rfl | rfl | rfl) <;> rcases k with (rfl | rfl | rfl | rfl | rfl) <;> first | rfl | simp_all <;> linarith
abbrev OptionalEmptyCell := examples_11_1_12_valid

theorem examples_11_1_12_invalid :
    ¬ Part (Icc 1 5) {Icc 1 4,Icc 3 5} ∧ ¬ Part (Ioo 1 5) {Ioo 1 3,Ioo 3 5} ∧
    ¬ Part (Ioo 1 5) {Ioo 0 3,Ico 3 5} := by
  refine ⟨fun h => ?_,fun h => ?_,fun h => ?_⟩
  · have e := h.unique (Icc 1 4) (by simp) (Icc 3 5) (by simp) 3 (by norm_num) (by norm_num)
    have : (1:ℝ) ∈ Icc 3 5 := e ▸ (show (1:ℝ) ∈ Icc 1 4 by norm_num)
    norm_num at this
  · have := h.cover 3 (by norm_num); norm_num at this
  have := h.sub (Ioo 0 3) (by simp) (show (1:ℝ) ∈ Ioo 0 3 by norm_num)
  norm_num at this
abbrev OverlapHoleAndOverhang := examples_11_1_12_invalid

theorem example_11_1_15 :
    let P : Finset (Set ℝ) := {Ico 1 2,{2},Ioo 2 3,Icc 3 4}
    let Q : Finset (Set ℝ) := {Icc 1 2,Ioc 2 4}
    Part (Icc 1 4) P ∧ Part (Icc 1 4) Q ∧ Finer P Q ∧
    ∀ R, Part (Icc 1 4) R → Finer R {Icc 1 4} := by
  dsimp
  refine ⟨?_,?_,?_,fun R h J j => ⟨_,Finset.mem_singleton_self _,h.sub J j⟩⟩
  · apply Part.flat boxCC <;> simp [boxPt,boxCO,boxOO,boxCC] <;> grind
  · apply Part.flat boxCC <;> simp [boxCC,boxOC] <;> grind
  simp [Finer,definition_11_1_14,subset_def]; grind
abbrev SuccessiveCuts := example_11_1_15

theorem example_11_1_15_no_finest (p : Part (Icc 1 4) P) :
    ¬ ∀ Q, Part (Icc 1 4) Q → Finer P Q := by
  intro h
  have s : ∀ J ∈ P, J.Subsingleton := by
    intro J j x hx y hy
    have t (u v : ℝ) (m : u ∈ J) (n : v ∈ J) : v ≤ u := by
      obtain ⟨K,k,e⟩ := h _ (Part.split p.base v) J j
      have a := e m
      have b := e n
      simp at k; rcases k with rfl|rfl
      · exact (lt_irrefl v (show v < v from b.2)).elim
      exact a.2
    exact le_antisymm (t y x hy hx) (t x y hx hy)
  have z := theorem_11_1_13 p rfl
  have u : ∀ J ∈ P, width J = 0 := by
    intro J j
    rcases J.eq_empty_or_nonempty with rfl|⟨x,m⟩
    · exact inc_empty _
    rw [(s _ j).eq_singleton_of_mem m]; exact inc_pt _ _
  rw [Finset.sum_eq_zero u] at z
  have w : width (Icc 1 4) = 4-1 := (edgeCC (by norm_num)).value id
  linarith
abbrev NoFinestFinitePartition := @example_11_1_15_no_finest

theorem p288_l15 {Q : Finset (Set ℝ)} (p : Part (Icc 1 4) P) (q : Part (Icc 2 5) Q) :
    ¬ Finer P Q ∧ ¬ Finer Q P := by
  constructor
  · intro h
    obtain ⟨J,j,t⟩ := p.cover 1 (by norm_num)
    obtain ⟨K,k,s⟩ := h J j
    have := q.sub K k (s t); norm_num at this
  intro h
  obtain ⟨J,j,t⟩ := q.cover 5 (by norm_num)
  obtain ⟨K,k,s⟩ := h J j
  have := p.sub K k (s t); norm_num at this
abbrev DifferentDomainsFailCellContainment := @p288_l15

theorem example_11_1_17 :
    Part (Icc 1 4) {Ico 1 3,Icc 3 4} ∧
    Common {Ico 1 3,Icc 3 4} {Icc 1 2,Ioc 2 4} = {Icc 1 2,Ioo 2 3,Icc 3 4,∅} := by
  constructor
  · apply Part.flat boxCC <;> simp [boxCO,boxCC] <;> grind
  have a : Ico (1:ℝ) 3 ∩ Icc 1 2 = Icc 1 2 := by ext; simp; grind
  have b : Ico (1:ℝ) 3 ∩ Ioc 2 4 = Ioo 2 3 := by ext; simp; grind
  have c : Icc (3:ℝ) 4 ∩ Icc 1 2 = ∅ := by ext; simp; grind
  have d : Icc (3:ℝ) 4 ∩ Ioc 2 4 = Icc 3 4 := by ext; simp; grind
  ext J; simp [a,b,c,d]; tauto
abbrev FourIntersections := example_11_1_17

end Tao.Analysis1.Chapter11
