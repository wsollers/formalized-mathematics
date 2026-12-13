import Abbott.UnderstandingAnalysis.Chapter06.Examples

namespace Abbott.UnderstandingAnalysis.Chapter06
open Set Filter Metric
open scoped Topology

variable {f g : ℕ → ℝ → ℝ} {F G : ℝ → ℝ} {a b c x r : ℝ} {A : Set ℝ}
variable {B : Set ℝ}
def Equi (f : ℕ → ℝ → ℝ) (A : Set ℝ) := ∀ ε > 0, ∃ δ > 0,
  ∀ n, ∀ x ∈ A, ∀ y ∈ A, dist x y < δ → dist (f n x) (f n y) < ε

theorem exercise_6_2_13_a (h : ∀ n, |f n x| ≤ b) : ∃ y : ℝ, ∃ φ : ℕ → ℕ, StrictMono φ ∧
    Tendsto (fun n => f (φ n) x) atTop (𝓝 y) := by
  obtain ⟨y,_,φ,hφ,t⟩ := (isCompact_Icc (a := -b) (b := b)).tendsto_subseq
    (x := fun n => f n x) (fun n => abs_le.mp (h n))
  exact ⟨y,φ,hφ,t⟩
abbrev FirstSubsequence := @exercise_6_2_13_a

theorem exercise_6_2_13_b (h : ∀ n, |f n x| ≤ b) {φ : ℕ → ℕ} (p : StrictMono φ)
    (t : Tendsto (fun n => f (φ n) a) atTop (𝓝 c)) :
    ∃ ψ : ℕ → ℕ, StrictMono (φ ∘ ψ) ∧ Tendsto (fun n => f (φ (ψ n)) a) atTop (𝓝 c) ∧
      ∃ y, Tendsto (fun n => f (φ (ψ n)) x) atTop (𝓝 y) := by
  obtain ⟨y,ψ,q,u⟩ := exercise_6_2_13_a (f := f ∘ φ) (fun n => h (φ n))
  exact ⟨ψ,p.comp q,t.comp q.tendsto_atTop,y,u⟩
abbrev NestedSubsequence := @exercise_6_2_13_b

theorem exercise_6_2_13_c (h : A.Countable) (m : ∀ n, ∀ x ∈ A, |f n x| ≤ b) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ F, Pointwise (f ∘ φ) F A := by
  classical
  letI : Countable A := h.to_subtype
  let u : ℕ → A → Icc (-b) b := fun n y => ⟨f n y,abs_le.mp (m n y y.property)⟩
  obtain ⟨v,_,φ,hφ,t⟩ := isCompact_univ.tendsto_subseq (x := u) (fun _ => mem_univ _)
  refine ⟨φ,hφ,fun y => if p : y ∈ A then (v ⟨y,p⟩ : ℝ) else 0,fun y hy => ?_⟩
  simp only [dif_pos hy]
  exact continuous_subtype_val.continuousAt.tendsto.comp (tendsto_pi_nhds.mp t ⟨y,hy⟩)
abbrev CountableDiagonal := @exercise_6_2_13_c

theorem exercise_6_2_14_a (h : Equi f A) (n : ℕ) : UniformContinuousOn (f n) A := by
  rw [Metric.uniformContinuousOn_iff]
  intro ε he
  obtain ⟨δ,hd,u⟩ := h ε he
  exact ⟨δ,hd,u n⟩
abbrev CommonModulus := @exercise_6_2_14_a

noncomputable def ratUnit := Icc (0:ℝ) 1 ∩ range ((↑) : ℚ → ℝ)
theorem ratUnitDense : Icc (0:ℝ) 1 ⊆ closure ratUnit := by
  rw [← closure_Ioo zero_ne_one]
  apply closure_minimal _ isClosed_closure
  intro y hy
  rw [Metric.mem_closure_iff]
  intro ε he
  obtain ⟨δ,hd,u⟩ := Metric.isOpen_iff.mp isOpen_Ioo y hy
  obtain ⟨z,hz,d⟩ := Metric.mem_closure_iff.mp (Rat.denseRange_cast y) (min ε δ) (lt_min he hd)
  exact ⟨z,⟨Ioo_subset_Icc_self (u (by rw [mem_ball,dist_comm]; exact (lt_min_iff.mp d).2)),hz⟩,
    (lt_min_iff.mp d).1⟩

theorem exercise_6_2_15_a (h : ∀ n, ∀ x ∈ Icc (0:ℝ) 1, |f n x| ≤ b) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ F, Pointwise (f ∘ φ) F ratUnit :=
  exercise_6_2_13_c ((countable_range _).mono inter_subset_right) (b := b)
    fun n y hy => h n y hy.1
abbrev RationalSubsequence := @exercise_6_2_15_a

theorem exercise_6_2_15_b (h : Pointwise f F B) (s : Set ℝ) (hs : s.Finite) (p : s ⊆ B)
    {ε : ℝ} (he : 0 < ε) : ∃ N, ∀ m ≥ N, ∀ n ≥ N, ∀ y ∈ s, dist (f m y) (f n y) < ε := by
  have t := (eventually_all_finite hs).mpr (fun y hy =>
    Metric.tendsto_nhds.mp (h y (p hy)) _ (half_pos he))
  obtain ⟨N,u⟩ := eventually_atTop.mp t
  exact ⟨N,fun m hm n hn y hy => (dist_triangle_right _ _ (F y)).trans_lt
    (by linarith [u m hm y hy,u n hn y hy])⟩
abbrev FiniteCauchy := @exercise_6_2_15_b

theorem denseUniformCauchy (h : Equi f A) (k : IsCompact A) (s : B ⊆ A)
    (p : A ⊆ closure B) (t : Pointwise f F B) : UniformCauchySeqOn f atTop A := by
  rw [Metric.uniformCauchySeqOn_iff]
  intro ε he
  obtain ⟨δ,hd,w⟩ := h (ε/3) (by positivity)
  have cover : A ⊆ ⋃ y ∈ B, ball y δ := by
    intro x hx
    obtain ⟨y,hy,u⟩ := Metric.mem_closure_iff.mp (p hx) δ hd
    exact mem_iUnion₂.mpr ⟨y,hy,u⟩
  obtain ⟨S,q,r,u⟩ := k.elim_finite_subcover_image (c := fun y => ball y δ)
    (fun _ _ => isOpen_ball) cover
  obtain ⟨N,v⟩ := exercise_6_2_15_b t S r q (show 0 < ε/3 by positivity)
  refine ⟨N,fun m hm n hn y hy => ?_⟩
  obtain ⟨z,hz,d⟩ := mem_iUnion₂.mp (u hy)
  have j := s (q hz)
  linarith [dist_triangle (f m y) (f m z) (f n y),dist_triangle_right (f m z) (f n y) (f n z),
    w m y hy z j d,w n y hy z j d,v m hm n hn z hz]

theorem exercise_6_2_15_c (h : ∀ n, ∀ x ∈ Icc (0:ℝ) 1, |f n x| ≤ b) (q : Equi f (Icc 0 1)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ F, TendstoUniformlyOn (f ∘ φ) F atTop (Icc 0 1) := by
  obtain ⟨φ,hφ,G,t⟩ := exercise_6_2_15_a h
  refine ⟨φ,hφ,theorem_6_2_5.mpr (denseUniformCauchy ?_ isCompact_Icc inter_subset_left ratUnitDense t)⟩
  intro ε he
  obtain ⟨δ,hd,w⟩ := q ε he
  exact ⟨δ,hd,fun n => w (φ n)⟩
abbrev ArzelaAscoli := @exercise_6_2_15_c

theorem exercise_6_2_14_b_equi : ¬ Equi (fun n x => x^n) (Icc 0 1) := by
  intro h
  exact exercise_6_2_14_b.2 ((denseUniformCauchy h isCompact_Icc Subset.rfl subset_closure
    example_6_2_2_ii).tendstoUniformlyOn_of_tendsto example_6_2_2_ii)
abbrev PowerFamilyFailure := @exercise_6_2_14_b_equi

end Abbott.UnderstandingAnalysis.Chapter06
