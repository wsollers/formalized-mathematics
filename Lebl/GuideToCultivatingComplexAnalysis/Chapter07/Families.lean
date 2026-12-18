import Lebl.GuideToCultivatingComplexAnalysis.Chapter07.Harnack
import Lebl.GuideToCultivatingComplexAnalysis.Chapter06.Montel

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter07
open Set Filter Metric Topology
open scoped Topology
variable {U : Set ℂ} {p : ℂ} {u : ℂ → ℝ} {F : ℕ → ℂ → ℝ}

def diverges (F : ℕ → ℂ → ℝ) (U : Set ℂ) :=
  ∀ K ⊆ U, IsCompact K → ∀ A : ℝ, ∀ᶠ n in atTop, ∀ z ∈ K, A ≤ F n z

theorem exercise_7_2_25_a (o : IsOpen U) (c : IsConnected U) (hp : p ∈ U)
    (h : ∀ n, positiveClass U (F n)) (l : Tendsto (fun n => F n p) atTop atTop) :
    diverges F U := by
  intro K s k A
  obtain ⟨C,a,t⟩ := corollary_7_2_8 o c (insert_subset hp s) (k.insert p)
  filter_upwards [l.eventually (eventually_ge_atTop (C*A))] with n hn
  exact fun z hz => (mul_le_mul_iff_right₀ a).mp
    (hn.trans (t _ (h n) p (mem_insert _ _) z (mem_insert_of_mem _ hz)))
abbrev DivergenceFromOnePoint := @exercise_7_2_25_a

theorem exercise_7_2_25_b (o : IsOpen U) (c : IsConnected U) (hp : p ∈ U)
    (h : ∀ n, Harmonic (F n) U) (g : Harmonic u U) (e : ∀ n z, z ∈ U → F n z ≤ u z)
    (l : Tendsto (fun n => F n p) atTop (𝓝 (u p))) : compactConvergence F u U := by
  intro K s k
  obtain ⟨C,a,t⟩ := corollary_7_2_8 o c (insert_subset hp s) (k.insert p)
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε b
  have d : Tendsto (fun n => C*(u p - F n p)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := u p) |>.sub l).const_mul C
  filter_upwards [d.eventually (gt_mem_nhds b)] with n hn
  intro z hz
  rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (e n z (s hz)))]
  exact lt_of_le_of_lt (t (u-F n) ⟨g.sub (h n),fun w hw => sub_nonneg.mpr (e n w hw)⟩
    z (mem_insert_of_mem _ hz) p (mem_insert _ _)) hn
abbrev ConvergeToHarmonicMajorant := @exercise_7_2_25_b

theorem theorem_7_2_9 (o : IsOpen U) (c : IsConnected U) (h : ∀ n, Harmonic (F n) U)
    (m : ∀ z ∈ U, Monotone (fun n => F n z)) :
    diverges F U ∨ ∃ u, Harmonic u U ∧ compactConvergence F u U := by
  by_cases b : ∀ z ∈ U, BddAbove (range fun n => F n z)
  · let u := fun z => ⨆ n, F n z
    have l (z) (hz : z ∈ U) : Tendsto (fun n => F n z) atTop (𝓝 (u z)) :=
      tendsto_atTop_ciSup (m z hz) (b z hz)
    obtain ⟨p,hp⟩ := c.nonempty
    have e : compactConvergence F u U := by
      intro K s k
      obtain ⟨C,a,t⟩ := corollary_7_2_8 o c (insert_subset hp s) (k.insert p)
      apply Metric.tendstoUniformlyOn_iff.mpr
      intro ε d
      have q : Tendsto (fun n => C*(u p-F n p)) atTop (𝓝 0) := by
        simpa using ((tendsto_const_nhds (x := u p)).sub (l p hp)).const_mul C
      filter_upwards [q.eventually (gt_mem_nhds d)] with n hn
      intro z hz
      rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (le_ciSup (b z (s hz)) n))]
      apply lt_of_le_of_lt _ hn
      apply le_of_tendsto_of_tendsto ((l z (s hz)).sub_const (F n z))
        (((l p hp).sub_const (F n p)).const_mul C)
      filter_upwards [eventually_ge_atTop n] with i hi
      exact t (F i-F n) ⟨(h i).sub (h n),fun w hw => sub_nonneg.mpr (m w hw hi)⟩
        z (mem_insert_of_mem _ hz) p (mem_insert _ _)
    exact Or.inr ⟨u,theorem_7_2_6 o h e,e⟩
  · push_neg at b
    obtain ⟨p,hp,n⟩ := b
    have l : Tendsto (fun i => F i p-F 0 p) atTop atTop := by
      refine tendsto_atTop.2 fun A => ?_
      obtain ⟨_,⟨i,rfl⟩,j⟩ := not_bddAbove_iff.mp n (A+F 0 p)
      exact (eventually_ge_atTop i).mono fun a ha => by linarith [m p hp ha]
    have q := exercise_7_2_25_a o c hp (F := fun i => F i-F 0)
      (fun i => ⟨(h i).sub (h 0),fun z hz => sub_nonneg.mpr (m z hz (Nat.zero_le i))⟩) l
    left
    intro K s k A
    obtain ⟨B,b⟩ := k.bddBelow_image ((h 0).contDiffOn.continuousOn.mono s)
    filter_upwards [q K s k (A-B)] with i hi
    intro z hz
    have t : A-B ≤ F i z - F 0 z := hi z hz
    linarith [b (mem_image_of_mem _ hz)]
abbrev IncreasingHarnackDichotomy := @theorem_7_2_9

lemma boundedSelection (o : IsOpen U) (h : ∀ n, positiveClass U (F n))
    (b : ∀ z ∈ U, ∃ M > 0, ∀ n, F n z ≤ M) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ u, Harmonic u U ∧ compactConvergence (F ∘ σ) u U := by
  classical
  letI := o.locallyCompactSpace
  let G : ℕ → C(U,ℝ) := fun n => ⟨_,((h n).1.contDiffOn.continuousOn).restrict⟩
  have e : Equicontinuous (fun n => (G n : U → ℝ)) := by
    intro x
    obtain ⟨M,a,l⟩ := b _ x.property
    obtain ⟨R,d,s⟩ := Metric.isOpen_iff.mp o _ x.property
    apply Metric.equicontinuousAt_iff.mpr
    intro ε t
    obtain ⟨r,j,w⟩ := exists_between (lt_min (half_pos d) (show 0 < ε*R/(4*M) by positivity))
    obtain ⟨r1,r2⟩ := lt_min_iff.mp w
    refine ⟨r,j,fun y hy i => ?_⟩
    have k := theorem_7_2_7 (u := F i) ⟨(h i).1.mono s,fun _ hz => (h i).2 _ (s hz)⟩ j
      (show r < R by linarith) (show (y:ℂ) ∈ closedBall x.val r from mem_closedBall.mpr hy.le)
    obtain ⟨q,v⟩ := k
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at q
    rw [div_mul_eq_mul_div,le_div_iff₀ (by linarith)] at v
    rw [lt_div_iff₀ (by positivity)] at r2
    change dist (F i x) (F i y) < ε
    rw [Real.dist_eq,abs_lt]
    constructor
    · apply (mul_lt_mul_iff_right₀ (show 0 < R-r by linarith)).mp
      nlinarith [mul_le_mul_of_nonneg_left (l i) j.le]
    · apply (mul_lt_mul_iff_right₀ (show 0 < R+r by positivity)).mp
      nlinarith [mul_le_mul_of_nonneg_left (l i) j.le]
  have q : Equicontinuous (fun i : range G => (i.val : U → ℝ)) := by
    choose j hj using fun i : range G => i.property
    simpa only [Function.comp_def,hj] using e.comp j
  have t : IsClosedEmbedding (ContinuousMap.toUniformOnFunIsCompact (α := U) (β := ℝ)) := by
    refine ⟨ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact.isEmbedding,?_⟩
    rw [ContinuousMap.range_toUniformOnFunIsCompact]
    exact UniformOnFun.isClosed_setOf_continuous CompactlyCoherentSpace.isCoherentWith
  have k : IsCompact (closure (range G)) := by
    apply ArzelaAscoli.isCompact_closure_of_isClosedEmbedding (𝔖 := {K : Set U | IsCompact K})
      (F := fun g : C(U,ℝ) => (g : U → ℝ)) (fun _ a => a) t (fun K _ => q.equicontinuousOn K)
    intro _ _ x _
    obtain ⟨M,_,l⟩ := b _ x.property
    refine ⟨_,isCompact_Icc (a := (0:ℝ)) (b := M),?_⟩
    rintro _ ⟨⟨_,i,rfl⟩,rfl⟩
    exact ⟨(h i).2 _ x.property,l i⟩
  obtain ⟨g,_,σ,m,l⟩ := k.tendsto_subseq (x := G) fun _ => subset_closure (mem_range_self _)
  let u := fun x => if hx : x ∈ U then g ⟨x,hx⟩ else 0
  have L : compactConvergence (F ∘ σ) u U := by
    apply (tendstoLocallyUniformlyOn_iff_forall_isCompact o).mp
    rw [tendstoLocallyUniformlyOn_iff_tendstoLocallyUniformly_comp_coe]
    simpa [u,G,Function.comp_def] using ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mp l
  exact ⟨σ,m,u,theorem_7_2_6 o (fun n => (h (σ n)).1) L,L⟩

theorem exercise_7_2_26 (o : IsOpen U) (c : IsConnected U) (h : ∀ n, positiveClass U (F n)) :
    (∃ σ : ℕ → ℕ, StrictMono σ ∧ diverges (F ∘ σ) U) ∨
    (∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ u, Harmonic u U ∧ compactConvergence (F ∘ σ) u U) := by
  obtain ⟨p,hp⟩ := c.nonempty
  by_cases l : Tendsto (fun n => F n p) atTop atTop
  · exact Or.inl ⟨id,strictMono_id,exercise_7_2_25_a o c hp h l⟩
  rw [tendsto_atTop] at l
  obtain ⟨A,n⟩ := not_forall.mp l
  obtain ⟨σ,m,b⟩ := extraction_of_frequently_atTop (not_eventually.mp n)
  have k (z) (hz : z ∈ U) : ∃ M > 0, ∀ n, (F ∘ σ) n z ≤ M := by
    obtain ⟨C,a,t⟩ := corollary_7_2_8 o c (insert_subset hp (singleton_subset_iff.mpr hz))
      (isCompact_singleton.insert p)
    exact ⟨C*(|A|+1),by positivity,fun i =>
      (t _ (h (σ i)) z (by simp) p (by simp)).trans
        (mul_le_mul_of_nonneg_left (by linarith [lt_of_not_ge (b i),le_abs_self A]) a.le)⟩
  obtain ⟨τ,d,u,g,t⟩ := boundedSelection o (fun n => h (σ n)) k
  exact Or.inr ⟨σ ∘ τ,m.comp d,u,g,t⟩
abbrev PositiveMontel := @exercise_7_2_26

end Lebl.GuideToCultivatingComplexAnalysis.Chapter07
