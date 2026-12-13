import Bruckner.ElementaryRealAnalysis.Chapter13.TotalBounded
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.UniformSpace.Dini

/-! Exercise 13.12.47. Coordinate `k` is book coordinate `k + 1`.
Thus the tail starting at book index `N = n + 1` discards `range n`,
and its first summand uses coordinate `0 + n`. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter13

open Filter Set Metric
open scoped ENNReal Topology

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

private def tailEnergy13 (p : ℝ≥0∞) (n : ℕ) (x : lp (fun _ : ℕ => ℝ) p) :=
  ∑' k : ℕ, ‖x (k + n)‖ ^ p.toReal

private theorem tailEnergy13_eq (hp : 0 < p.toReal) (n : ℕ) (x : lp (fun _ : ℕ => ℝ) p) :
    tailEnergy13 p n x = ‖x‖ ^ p.toReal - ∑ k ∈ Finset.range n, ‖x k‖ ^ p.toReal := by
  unfold tailEnergy13
  rw [lp.norm_rpow_eq_tsum hp, ← ((lp.memℓp x).summable hp).sum_add_tsum_nat_add n,
    add_sub_cancel_left]

private theorem compactUniformTails13 (hp : 0 < p.toReal)
    {E : Set (lp (fun _ : ℕ => ℝ) p)} (hc : IsCompact E) :
    TendstoUniformlyOn (tailEnergy13 p) (fun _ => 0) atTop E := by
  refine Antitone.tendstoUniformlyOn_of_forall_tendsto hc ?_ ?_ continuousOn_const ?_
  · intro n
    have hfun : tailEnergy13 p n = fun x : lp (fun _ : ℕ => ℝ) p =>
        ‖x‖ ^ p.toReal - ∑ k ∈ Finset.range n, ‖x k‖ ^ p.toReal :=
      funext (tailEnergy13_eq hp n)
    rw [hfun]
    apply Continuous.continuousOn
    refine ((Real.continuous_rpow_const hp.le).comp continuous_norm).sub ?_
    refine continuous_finsetSum _ fun i _ => ?_
    exact (Real.continuous_rpow_const hp.le).comp
      (lp.lipschitzWith_one_eval (E := fun _ : ℕ => ℝ) p i).continuous.norm
  · intro x _
    apply antitone_nat_of_succ_le
    intro n
    rw [tailEnergy13_eq hp, tailEnergy13_eq hp, Finset.sum_range_succ]
    exact sub_le_sub_left (le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg _) _)) _
  · intro x _
    exact tendsto_sum_nat_add (fun k => ‖x k‖ ^ p.toReal)

private def finitePrefix13 (p : ℝ≥0∞) (n : ℕ) (z : ℕ → ℝ) : lp (fun _ : ℕ => ℝ) p :=
  ∑ k ∈ Finset.range n, lp.single (E := fun _ : ℕ => ℝ) p k (z k)

private theorem prefixDistance13 (hp : 0 < p.toReal) (n : ℕ)
    (x : lp (fun _ : ℕ => ℝ) p) :
    dist x (finitePrefix13 p n x) ^ p.toReal = tailEnergy13 p n x := by
  rw [dist_eq_norm, tailEnergy13_eq hp]
  exact lp.norm_compl_sum_single hp x (Finset.range n)

private theorem prefixCover13 {E : Set (lp (fun _ : ℕ => ℝ) p)}
    (hb : Bornology.IsBounded E) (n : ℕ) :
    ∃ K : Set (lp (fun _ : ℕ => ℝ) p), IsCompact K ∧ ∀ x ∈ E, finitePrefix13 p n x ∈ K := by
  obtain ⟨R, hR⟩ := hb.exists_norm_le
  let box : Set (ℕ → ℝ) := univ.pi fun _ => Icc (-R) R
  have hbox : IsCompact box := isCompact_univ_pi fun _ => isCompact_Icc
  have hpre : Continuous (finitePrefix13 p n) := by
    unfold finitePrefix13
    refine continuous_finsetSum _ fun k _ => ?_
    exact (lp.isometry_single (p := p) (E := fun _ : ℕ => ℝ) k).continuous.comp
      (continuous_apply k)
  refine ⟨_, hbox.image hpre, fun x hx => ⟨⇑x, ?_, rfl⟩⟩
  intro i _
  change -R ≤ x i ∧ x i ≤ R
  apply abs_le.mp
  rw [← Real.norm_eq_abs]
  have hp : 0 < p := zero_lt_one.trans_le Fact.out
  exact (lp.norm_apply_le_norm hp.ne' x i).trans (hR x hx)

private theorem compactIffUniformTails13 (hp : 0 < p.toReal)
    {E : Set (lp (fun _ : ℕ => ℝ) p)} (hc : IsClosed E) (hb : Bornology.IsBounded E) :
    IsCompact E ↔ TendstoUniformlyOn (tailEnergy13 p) (fun _ => 0) atTop E := by
  refine ⟨compactUniformTails13 hp, fun h => ?_⟩
  refine TotallyBounded.isCompact_of_isClosed ?_ hc
  apply Metric.totallyBounded_iff.mpr
  intro ε hε
  have hhalf := half_pos hε
  obtain ⟨n, hn⟩ := (Metric.tendstoUniformlyOn_iff.mp h _
    (Real.rpow_pos_of_pos hhalf p.toReal)).exists
  obtain ⟨K, hk, hpre⟩ := prefixCover13 hb n
  obtain ⟨F, hf, hnet⟩ := Metric.totallyBounded_iff.mp hk.totallyBounded _ hhalf
  refine ⟨F, hf, fun x hx => ?_⟩
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (hnet (hpre x hx))
  have hdist : dist x (finitePrefix13 p n x) < ε / 2 := by
    rw [← Real.rpow_lt_rpow_iff dist_nonneg hhalf.le hp, prefixDistance13 hp]
    have hsmall : dist (0 : ℝ) (tailEnergy13 p n x) < (ε / 2) ^ p.toReal := hn x hx
    rw [dist_zero_left, Real.norm_eq_abs] at hsmall
    exact (le_abs_self _).trans_lt hsmall
  refine mem_iUnion₂.mpr ⟨y, hy, mem_ball.mpr ?_⟩
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add hdist (mem_ball.mp hxy)).trans_eq
    (add_halves ε))

theorem exercise_13_12_47 {E : Set (lp (fun _ : ℕ => ℝ) 2)}
    (hc : IsClosed E) (hb : Bornology.IsBounded E) :
    IsCompact E ↔ TendstoUniformlyOn
      (fun (n : ℕ) (x : lp (fun _ : ℕ => ℝ) 2) => ∑' k : ℕ, (x (k + n)) ^ 2)
      (fun _ => (0 : ℝ)) atTop E := by
  have he : tailEnergy13 2 = fun (n : ℕ) (x : lp (fun _ : ℕ => ℝ) 2) => ∑' k : ℕ, (x (k + n)) ^ 2 := by
    funext n x
    simp only [tailEnergy13, ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]
  simpa only [he, ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] using
    compactIffUniformTails13 (p := 2) (by norm_num) hc hb

abbrev HilbertCompactnessByUniformSquareTails := @exercise_13_12_47

theorem exercise_13_12_47_one {E : Set (lp (fun _ : ℕ => ℝ) 1)}
    (hc : IsClosed E) (hb : Bornology.IsBounded E) :
    IsCompact E ↔ TendstoUniformlyOn
      (fun (n : ℕ) (x : lp (fun _ : ℕ => ℝ) 1) => ∑' k : ℕ, |x (k + n)|)
      (fun _ => (0 : ℝ)) atTop E := by
  have he : tailEnergy13 1 = fun (n : ℕ) (x : lp (fun _ : ℕ => ℝ) 1) => ∑' k : ℕ, |x (k + n)| := by
    funext n x
    simp only [tailEnergy13, ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs]
  simpa only [he, ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs] using
    compactIffUniformTails13 (p := 1) (by norm_num) hc hb

abbrev AbsoluteSequenceCompactnessByUniformAbsoluteTails := @exercise_13_12_47_one

end Bruckner.ElementaryRealAnalysis.Chapter13
