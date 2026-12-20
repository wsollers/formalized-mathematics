import Trench.IntroductionToRealAnalysis.Chapter08.Grids

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter08
open Filter Set Metric Topology
open scoped ENNReal

def box (p : ℝ≥0∞) (b : ℕ → ℝ) : Set (Seq ℕ p) := {x | ∀ i, |x i| ≤ b i}

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {b : ℕ → ℝ}

lemma boxCompact (hb : Memℓp b p)
    (pass : ∀ (u : ℕ → Seq ℕ p) (x : Seq ℕ p), (∀ n, u n ∈ box p b) → x ∈ box p b →
      (∀ i, Tendsto (fun n => u n i) atTop (𝓝 (x i))) → Tendsto u atTop (𝓝 x)) :
    IsCompact (box p b) := by
  apply isCompact_iff_isSeqCompact.mpr
  intro u hu
  let S (i : ℕ) := Icc (-b i) (b i)
  have v (n : ℕ) : (fun i => u n i) ∈ univ.pi S :=
    fun i _ => abs_le.mp (hu n i)
  obtain ⟨y,hy,φ,k,t⟩ := (isCompact_univ_pi (s := S) (fun _ => isCompact_Icc)).tendsto_subseq v
  have l (i) : |y i| ≤ b i := abs_le.mpr (hy i (mem_univ _))
  let x : Seq ℕ p := ⟨y,hb.mono (fun i => (Real.norm_eq_abs _).trans_le (l i))⟩
  exact ⟨x,l,φ,k,pass _ x (fun n => hu (φ n)) l (tendsto_pi_nhds.mp t)⟩

theorem example_8_2_1 (hb : Tendsto b atTop (𝓝 0)) : IsCompact (box ∞ b) := by
  apply boxCompact (memℓp_infty hb.cauchySeq.norm_bddAbove)
  intro u x hu hx h
  apply Metric.tendsto_atTop.mpr
  intro ε e
  obtain ⟨N,l⟩ := eventually_atTop.1 (hb.eventually (gt_mem_nhds (show 0 < ε/4 by positivity)))
  have r : ∀ᶠ n in atTop, ∀ i ∈ Finset.range N, dist (u n i) (x i) < ε/2 :=
    (Finset.eventually_all _).mpr (fun i _ => (h i).eventually (ball_mem_nhds _ (half_pos e)))
  obtain ⟨M,m⟩ := eventually_atTop.1 r
  refine ⟨M,fun n hn => lt_of_le_of_lt ?_ (half_lt_self e)⟩
  rw [dist_eq_norm]
  apply lp.norm_le_of_forall_le (half_pos e).le
  intro i
  change ‖u n i - x i‖ ≤ ε/2
  rcases lt_or_ge i N with hi|hi
  · rw [← dist_eq_norm]
    exact (m n hn i (Finset.mem_range.mpr hi)).le
  rw [Real.norm_eq_abs]
  linarith [abs_sub (u n i) (x i),hu n i,hx i,l i hi]
abbrev CompactNullEnvelope := @example_8_2_1

theorem p551_l49_counterexample :
    ∃ b : ℕ → ℝ, Tendsto b atTop (𝓝 0) ∧ (∀ i ≥ 1, b i ≤ 1) ∧
      ∃ x ∈ box ∞ b, ∀ y : BSeq, (∀ i ≥ 1, y i = 0) → ¬ dist x y < 1 := by
  refine ⟨fun i => if i = 1 then 1 else 0,?_,?_,spike 1,?_,?_⟩
  · apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop 1] with i hi using (if_neg hi.ne').symm
  · intro i _; dsimp only; split <;> norm_num
  · intro i; by_cases e : i = 1
    · simp [e,spike]
    simp [spike,lp.coeFn_single,Pi.single_apply,e,Ne.symm e]
  intro y hy a
  have k := (coordLe (spike 1) y 1).trans_lt a
  simp [spike,hy 1 le_rfl,Real.dist_eq] at k
abbrev TailEqualityMissesOpenNet := p551_l49_counterexample

theorem p551_l49_corrected (h : Tendsto b atTop (𝓝 0)) {ε : ℝ} (e : 0 < ε) :
    ∃ N p : ℕ, ∃ t : Set BSeq, t.Finite ∧
      (∀ y ∈ t, (∀ i < N, y i ∈ levels p ε) ∧ ∀ i ≥ N, y i = 0) ∧
      box ∞ b ⊆ ⋃ y ∈ t, ball y ε := by
  obtain ⟨N,k⟩ := eventually_atTop.mp (h.eventually (gt_mem_nhds (half_pos e)))
  obtain ⟨M,hM⟩ := h.cauchySeq.norm_bddAbove
  obtain ⟨p,hp⟩ := exists_nat_gt (M/ε)
  obtain ⟨fin,round⟩ := p551_l47 (p := p) e
  letI := fin.to_subtype
  let extend (u : Fin N → levels p ε) (i : ℕ) : ℝ := if hi : i < N then (u ⟨i,hi⟩).val else 0
  have bound (u : Fin N → levels p ε) : Memℓp (extend u) ∞ := by
    apply memℓp_infty
    apply Set.Finite.bddAbove
    apply ((fin.insert 0).image (fun x => ‖x‖)).subset
    rintro _ ⟨i,rfl⟩
    refine ⟨extend u i,?_,rfl⟩
    unfold extend
    split
    · exact mem_insert_of_mem _ (u _).property
    exact mem_insert _ _
  let code (u : Fin N → levels p ε) : BSeq := ⟨extend u,bound u⟩
  refine ⟨N,p,range code,finite_range _,?_,?_⟩
  · rintro _ ⟨u,rfl⟩
    exact ⟨fun i hi => by simpa [code,extend,hi] using (u ⟨i,hi⟩).property,
      fun i hi => dif_neg (not_lt.mpr hi)⟩
  intro x hx
  have r (i : Fin N) : ∃ z : levels p ε, |z.val-x i| < ε := by
    have w : b i ≤ M := (Real.le_norm_self _).trans (hM (mem_range_self i.val))
    obtain ⟨z,hz,t⟩ := round _ ((hx _).trans (w.trans ((div_lt_iff₀ e).mp hp).le))
    exact ⟨⟨z,hz⟩,t⟩
  choose u hu using r
  let A := insert (ε/2) ((Finset.range N).image (fun i => |x i - extend u i|))
  have ne : A.Nonempty := ⟨_,Finset.mem_insert_self _ _⟩
  have m : A.max' ne < ε := by
    apply (Finset.max'_lt_iff A ne).mpr
    intro t ht
    rcases Finset.mem_insert.mp ht with rfl|ht
    · exact half_lt_self e
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ht
    rw [abs_sub_comm]
    simpa [extend,Finset.mem_range.mp hi] using hu ⟨i,Finset.mem_range.mp hi⟩
  have pos : ε/2 ≤ A.max' ne := Finset.le_max' _ _ (Finset.mem_insert_self _ _)
  refine mem_iUnion₂.mpr ⟨code u,mem_range_self _,mem_ball.mpr (lt_of_le_of_lt ?_ m)⟩
  rw [dist_eq_norm]
  apply lp.norm_le_of_forall_le ((half_pos e).le.trans pos)
  intro i
  change ‖x i - extend u i‖ ≤ _
  rw [Real.norm_eq_abs]
  rcases lt_or_ge i N with hi|hi
  · apply Finset.le_max' A
    exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr hi,rfl⟩)
  simp only [extend,dif_neg (not_lt.mpr hi),sub_zero]
  exact (hx i).trans ((k i hi).le.trans pos)
abbrev TruncatedFiniteNetWithMargin := @p551_l49_corrected

lemma finitePowerBox (hp : 0 < p.toReal) (hb : Memℓp b p) : IsCompact (box p b) := by
  apply boxCompact hb
  intro u x hu hx h
  let d (n i : ℕ) := ‖u n i - x i‖ ^ p.toReal
  have l (i : ℕ) : Tendsto (fun n => d n i) atTop (𝓝 0) := by
    simpa [d,Real.zero_rpow hp.ne'] using
      (((h i).sub_const (x i)).norm.rpow_const (p := p.toReal) (Or.inr hp.le))
  have s := (hb.add hb).summable hp
  have t : Tendsto (fun n => ∑' i, d n i) atTop (𝓝 0) := by
    have k := tendsto_tsum_of_dominated_convergence (f := d) (g := fun _ => (0:ℝ))
      s l (Eventually.of_forall fun n i => by
        unfold d
        rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
        apply Real.rpow_le_rpow (norm_nonneg _) _ hp.le
        rw [Pi.add_apply,Real.norm_eq_abs,Real.norm_eq_abs]
        exact (abs_sub _ _).trans ((add_le_add (hu n i) (hx i)).trans (le_abs_self _)))
    simpa using k
  rw [tendsto_iff_dist_tendsto_zero]
  have q := t.rpow_const (p := p.toReal⁻¹) (Or.inr (inv_pos.mpr hp).le)
  simpa [dist_eq_norm,lp.norm_eq_tsum_rpow hp,d,Real.zero_rpow (inv_pos.mpr hp).ne',
    one_div] using q

theorem exercise_8_2_6 (h : Summable b) : IsCompact (box 1 b) := by
  by_cases k : ∀ i, 0 ≤ b i
  · apply finitePowerBox (by simp)
    apply memℓp_gen
    simpa [Real.norm_eq_abs,abs_of_nonneg (k _)] using h
  push_neg at k
  obtain ⟨i,l⟩ := k
  have e : box 1 b = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx =>
    (l.not_ge ((abs_nonneg _).trans (hx i)))
  rw [e]; exact isCompact_empty
abbrev CompactSummableEnvelope := @exercise_8_2_6

theorem exercise_8_2_7 (h : Summable (fun i => b i ^ 2)) : IsCompact (box 2 b) := by
  apply finitePowerBox (by norm_num)
  apply memℓp_gen
  simpa [Real.norm_eq_abs,Real.rpow_two,sq_abs] using h
abbrev CompactSquareSummableEnvelope := @exercise_8_2_7
end Trench.IntroductionToRealAnalysis.Chapter08
