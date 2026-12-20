import Lebl.TastyBitsOfSeveralComplexVariables.Chapter05.BallKernels
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter01.Kernels

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter05
open Chapter01 Set MeasureTheory Complex Metric Filter
open scoped Real InnerProductSpace ComplexConjugate ENNReal
variable {n : ℕ} [NeZero n] {z : Space n} {f : Space n → ℂ}

theorem p166_l13_ball (hf : f ∈ p165_l15 (UnitBall n)) (hz : z ∈ UnitBall n) :
    ⟪spherePoint z,trace (surfaceArea n) (p039_l08 n).2.1 hf⟫_ℂ = f z := by
  let σ := surfaceArea n
  let F := trace σ (p039_l08 n).2.1 hf
  let M := (measureUnivNNReal σ : ℝ) ^ (2:ℝ≥0∞).toReal⁻¹
  let C := ‖spherePoint z‖ * M + 1
  have p : 0 < C := by unfold C M; positivity
  by_contra ne
  let d := ‖⟪spherePoint z,F⟫_ℂ - f z‖
  have hd : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr ne)
  let δ := d / C
  have q : 0 < δ := div_pos hd p
  obtain ⟨s,c,t⟩ := p164_l75 hf q
  let G := ∑ i ∈ s, c i • edgeMono σ i
  have b : ‖F-G‖ ≤ M * δ := by
    change ‖F.val - G.val‖ ≤ _
    apply Lp.norm_le_of_ae_bound q.le
    have r : ∀ᵐ x ∂σ, ∀ i, (c i • (edgeMono σ i).val : TraceL2 σ) x = c i * p018_l35 x.val i := by
      refine ae_all_iff.mpr fun i => ?_
      filter_upwards [Lp.coeFn_smul (c i) (edgeMono σ i).val,edgeMono_eval σ i] with x h g
      exact h.trans (congrArg (c i * ·) g)
    have g : G.val = ∑ i ∈ s, c i • (edgeMono σ i).val := by simp [G]
    have e : ∀ᵐ x ∂σ, F.val x = f x.val := (p165_l17 σ (p039_l08 n).2.1 hf).2.coeFn_toLp
    filter_upwards [r,e,Lp.coeFn_sub F.val G.val,
      Lp.coeFn_fun_finsetSum s (fun i => c i • (edgeMono σ i).val)] with x hr he hs ht
    erw [hs,Pi.sub_apply,he,g,ht]
    simp only [hr]
    exact (t x.val (frontier_subset_closure x.property)).le
  have h : ‖f z-⟪spherePoint z,G⟫_ℂ‖ < δ := by
    have mult (i) : ⟪spherePoint z,c i • edgeMono σ i⟫_ℂ = c i * p018_l35 z i := by
      erw [inner_smul_right (spherePoint z) (edgeMono σ i) (c i),spherePoint_apply hz]
    simp only [G,inner_sum,mult]
    exact t z (subset_closure hz)
  have a := (norm_inner_le_norm (𝕜 := ℂ) (spherePoint z) (F-G)).trans
    (mul_le_mul_of_nonneg_left b (norm_nonneg _))
  rw [inner_sub_right] at a
  have l := norm_sub_le_norm_sub_add_norm_sub ⟪spherePoint z,F⟫_ℂ ⟪spherePoint z,G⟫_ℂ (f z)
  rw [norm_sub_rev ⟪spherePoint z,G⟫_ℂ (f z)] at l
  have m : C * δ = d := mul_div_cancel₀ _ p.ne'
  change d ≤ _ at l
  unfold C at m
  linarith
abbrev SphereTraceEvaluation := @p166_l13_ball

private lemma total_sphere (F G : H (surfaceArea n))
    (h : ∀ z ∈ UnitBall n, ⟪spherePoint z,F⟫_ℂ = ⟪spherePoint z,G⟫_ℂ) : F = G := by
  let b := sphereBasis n
  let c (V : H (surfaceArea n)) (a : MultiIndex n) :=
    b.repr V a / (‖edgeMono (surfaceArea n) a‖:ℂ)
  have m : (0:Space n) ∈ UnitBall n := mem_ball_euclid.mpr (by simp [mem_ball])
  obtain ⟨y,hy,gt⟩ := Chapter02.larger_corner (complete_ball n) m
  let r : Radius n := ⟨fun i => ‖y i‖,fun i => (norm_nonneg _).trans_lt (gt i)⟩
  have s : definition_1_1_1 (0:Space n) r ⊆ UnitBall n :=
    fun x hx => (complete_ball n).2 y hy x (fun i => (mem_ball_zero_iff.mp (hx i)).le)
  have e (V : H (surfaceArea n)) (x) (hx : x ∈ UnitBall n) :
      p019_l57 (c V) 0 x ⟪spherePoint x,V⟫_ℂ := by
    refine (b.hasSum_inner_mul_inner (spherePoint x) V).congr_fun fun a => ?_
    unfold c
    rw [p019_l30,sub_zero,HilbertBasis.repr_apply_apply]
    have t : ⟪spherePoint x,b a⟫_ℂ = (‖edgeMono (surfaceArea n) a‖:ℂ)⁻¹ * p018_l35 x a := by
      unfold b
      erw [sphereBasis_apply,inner_smul_right (spherePoint x) (edgeMono (surfaceArea n) a) (‖edgeMono (surfaceArea n) a‖:ℂ)⁻¹,spherePoint_apply hx]
    rw [t]
    ring
  let f (x) := ⟪spherePoint x,G⟫_ℂ
  have id : c F = c G :=
    (p022_l39 (r := r) (a := 0) (f := f) (c := c F)
      (fun x hx => by rw [show f x = _ from (h x (s hx)).symm]; exact e F x (s hx))).trans
      (p022_l39 (r := r) (a := 0) (f := f) (c := c G) (fun x hx => e G x (s hx))).symm
  apply b.repr.injective
  ext a
  have ne := norm_ne_zero_iff.mpr ((exercise_5_3_1 n).2.1 a)
  exact (div_left_inj' (show (‖edgeMono (surfaceArea n) a‖:ℂ) ≠ 0 by exact_mod_cast ne)).mp
    (congrFun id a)

def sphereFormula (z w : Space n) :=
  ((n-1).factorial:ℂ) / (2*(π:ℂ)^n) / (1-pairing z w)^n

theorem exercise_5_3_3_boundary (hz : z ∈ UnitBall n) :
    ∀ᵐ x ∂surfaceArea n, conj ((spherePoint z).val x) = sphereFormula z x.val := by
  let g (x : Space n) := sphereFormula x z
  have den (x : Space n) (hx : x ∈ closure (UnitBall n)) : 1-pairing x z ≠ 0 := by
    have t := pairing_lt hz hx
    rw [pairing_euclid,← inner_conj_symm,norm_conj,← pairing_euclid] at t
    exact sub_ne_zero.mpr fun e => by rw [← e,norm_one] at t; exact lt_irrefl _ t
  have d : Differentiable ℂ (fun x : Space n => pairing x z) := by
    simp only [pairing,p013_l41]
    fun_prop
  have a : g ∈ p165_l15 (UnitBall n) := by
    constructor
    · unfold g sphereFormula
      simp only [div_eq_mul_inv]
      exact (differentiableOn_const _).mul (((d.const_sub 1).pow n).differentiableOn.inv
        (fun x hx => pow_ne_zero _ (den x (subset_closure hx))))
    exact continuousOn_const.div ((d.const_sub 1).pow n).continuous.continuousOn
      (fun x hx => pow_ne_zero _ (den x hx))
  have eq : spherePoint z = trace (surfaceArea n) (p039_l08 n).2.1 a := by
    apply total_sphere
    intro w hw
    rw [exercise_5_3_3 hw hz,p166_l13_ball a hw]
    rfl
  rw [eq]
  filter_upwards [(p165_l17 (surfaceArea n) (p039_l08 n).2.1 a).2.coeFn_toLp] with x hx
  change conj (((p165_l17 (surfaceArea n) (p039_l08 n).2.1 a).2.toLp _) x) = _
  rw [hx]
  simp [g,sphereFormula,pairing_euclid,inner_conj_symm,map_ofNat]
abbrev BallSzegoBoundaryValues := @exercise_5_3_3_boundary

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter05
