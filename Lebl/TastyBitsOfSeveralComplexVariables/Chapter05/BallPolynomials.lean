import Lebl.TastyBitsOfSeveralComplexVariables.Chapter05.Hardy
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter05.Dilation
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter02.ReinhardtSeries

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter05
open Chapter01 Set MeasureTheory Complex Filter Metric
open scoped ComplexConjugate InnerProductSpace Topology ENNReal
variable {n : ℕ} {f : Space n → ℂ}

lemma complete_ball (n : ℕ) : p025_l06 (UnitBall n) := by
  refine ⟨(p039_l08 n).1.1,fun z hz x hx => ?_⟩
  simp only [UnitBall,p014_l16,p014_l09,mem_setOf_eq,sub_zero,p013_l45] at hz ⊢
  exact lt_of_le_of_lt (Real.sqrt_le_sqrt
    (Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hx i) 2)) hz

private lemma ball_taylor (d : DifferentiableOn ℂ f (UnitBall n)) :
    TendstoLocallyUniformlyOn (fun S : Finset (MultiIndex n) => fun x =>
      ∑ i ∈ S, p019_l30 (p022_l31 f 0) 0 x i) f atTop (UnitBall n) := by
  apply (complete_ball n).1.1.tendstoLocallyUniformlyOn_iff_forall_tendsto.mpr
  intro x hx
  obtain ⟨y,hy,gt⟩ := Chapter02.larger_corner (complete_ball n) hx
  let r : Radius n := ⟨fun i => ‖y i‖,fun i => (norm_nonneg _).trans_lt (gt i)⟩
  let D := definition_1_1_1 (0:Space n) r
  have h : x ∈ D := fun i => mem_ball_zero_iff.mpr (gt i)
  have s : D ⊆ UnitBall n := fun z hz => (complete_ball n).2 y hy z
    (fun i => (mem_ball_zero_iff.mp (hz i)).le)
  have o := box_open (0:Space n) r
  have a := exercise_1_2_3 (ordinary _ r) (of_joint o (d.mono s))
  have l : TendstoLocallyUniformlyOn (fun S : Finset (MultiIndex n) => fun x =>
      ∑ i ∈ S, p019_l30 (p022_l31 f 0) 0 x i) f atTop D :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact o).mpr fun K t k =>
      hasSumUniformlyOn_iff_tendstoUniformlyOn.mp (a K t k).1
  exact o.tendstoLocallyUniformlyOn_iff_forall_tendsto.mp l x h

-- A radial contraction takes the entire closed ball into one compact
-- subset of the open ball. Only the contracted Taylor series is truncated.
theorem p164_l75 (a : f ∈ p165_l15 (UnitBall n)) {ε : ℝ} (he : 0 < ε) :
    ∃ (s : Finset (MultiIndex n)) (c : MultiIndex n → ℂ),
      ∀ x ∈ closure (UnitBall n), ‖f x - ∑ i ∈ s, c i * p018_l35 x i‖ < ε := by
  have k := (p039_l08 n).2.1.isCompact_closure
  obtain ⟨δ,p,q⟩ := Metric.uniformContinuousOn_iff.mp
    (k.uniformContinuousOn_of_continuous a.2) (ε/2) (half_pos he)
  obtain ⟨M,hM,b⟩ := k.isBounded.exists_pos_norm_lt
  obtain ⟨r,hr,t⟩ := exists_between (show max 0 (1-δ/M) < 1 by
    rw [max_lt_iff]; exact ⟨zero_lt_one,sub_lt_self 1 (by positivity)⟩)
  obtain ⟨p',q'⟩ := max_lt_iff.mp hr
  let R (x : Space n) := r • x
  have sub : MapsTo R (closure (UnitBall n)) (UnitBall n) := by
    intro x hx
    unfold R
    rw [mem_ball_euclid,mem_ball_zero_iff,← Complex.coe_smul,map_smul,norm_smul,
      Complex.norm_real,Real.norm_of_nonneg p'.le,norm_euclid]
    exact (mul_le_of_le_one_right p'.le (ball_closure.mp hx)).trans_lt t
  have y := (tendstoLocallyUniformlyOn_iff_forall_isCompact (complete_ball n).1.1).mp
    (ball_taylor a.1) _ sub.image_subset (k.image (show Continuous R by unfold R; fun_prop))
  obtain ⟨s,hs⟩ := (Metric.tendstoUniformlyOn_iff.mp y (ε/2) (half_pos he)).exists
  refine ⟨s,fun i => p022_l31 f 0 i * ∏ j, (r:ℂ)^(i j),fun x hx => ?_⟩
  have distR : dist x (R x) < δ := by
    unfold R
    rw [dist_eq_norm_sub,← one_smul ℝ x,smul_smul,mul_one,← sub_smul,norm_smul,
      Real.norm_of_nonneg (sub_nonneg.mpr t.le)]
    apply lt_trans (mul_lt_mul_of_pos_left (b _ hx) (sub_pos.mpr t))
    rw [← lt_div_iff₀ hM]
    linarith
  have l := q _ hx _ (subset_closure (sub hx)) distR
  have m := hs (R x) (mem_image_of_mem R hx)
  have id (i : MultiIndex n) : p019_l30 (p022_l31 f 0) 0 (R x) i =
      (p022_l31 f 0 i * ∏ j, (r:ℂ)^(i j)) * p018_l35 x i := by
    simp [p019_l30,p018_l35,R,Complex.real_smul,mul_pow,Finset.prod_mul_distrib,mul_assoc]
  simp only [id] at m
  rw [← dist_eq_norm_sub]
  exact (dist_triangle _ (f (R x)) _).trans_lt (by linarith)
abbrev UniformBallPolynomials := @p164_l75

lemma mono_regular (i : MultiIndex n) : (fun x => p018_l35 x i) ∈ p165_l15 (UnitBall n) := by
  have d : Differentiable ℂ (fun x => p018_l35 x i) := by unfold p018_l35; fun_prop
  exact ⟨d.differentiableOn,d.continuous.continuousOn⟩

def bulkMono (i : MultiIndex n) : A (UnitBall n) :=
  embed (mono_regular i).1
    (bounded_mem (complete_ball n).1.1 (p039_l08 n).2.1 (mono_regular i).2)

lemma bulkMono_eval (i : MultiIndex n) {x} (hx : x ∈ UnitBall n) :
    rep (bulkMono i) x = p018_l35 x i :=
  rep_embed (complete_ball n).1.1 _ _ hx

-- The same approximation argument works for any finite measure carried
-- on the closed ball, including measures singular to the bulk volume.
lemma poly_L2 {X : Type} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    (ι : X → Space n) (m : ∀ᵐ x ∂μ, ι x ∈ closure (UnitBall n))
    {T : Submodule ℂ (Lp ℂ 2 μ)} (v : MultiIndex n → T)
    (hv : ∀ i, ∀ᵐ x ∂μ, (v i).val x = p018_l35 (ι x) i)
    (a : f ∈ p165_l15 (UnitBall n)) {F : T} (e : ∀ᵐ x ∂μ, F.val x = f (ι x)) :
    F ∈ (Submodule.span ℂ (range v)).topologicalClosure := by
  classical
  change F ∈ closure (↑(Submodule.span ℂ (range v)) : Set T)
  rw [Metric.mem_closure_iff]
  intro ε he
  let M : ℝ := (measureUnivNNReal μ : ℝ) ^ (2:ℝ≥0∞).toReal⁻¹
  have p : 0 ≤ M := by unfold M; positivity
  let δ := ε/(M+1)
  have q : 0 < δ := by unfold δ; positivity
  obtain ⟨s,c,l⟩ := p164_l75 a q
  let G : T := ∑ i ∈ s, c i • v i
  refine ⟨G,Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _
    (Submodule.subset_span (mem_range_self i))),?_⟩
  have r : ∀ᵐ x ∂μ, ∀ i, (c i • (v i).val : Lp ℂ 2 μ) x = c i * p018_l35 (ι x) i := by
    refine ae_all_iff.mpr fun i => ?_
    filter_upwards [Lp.coeFn_smul (c i) (v i).val,hv i] with x h g
    exact h.trans (congrArg (c i * ·) g)
  have b : ‖F.val - G.val‖ ≤ M * δ := by
    apply Lp.norm_le_of_ae_bound q.le
    have u : G.val = ∑ i ∈ s, c i • (v i).val := by simp [G]
    rw [u]
    filter_upwards [m,r,e,Lp.coeFn_sub F.val (∑ i ∈ s, c i • (v i).val),
      Lp.coeFn_fun_finsetSum s (fun i => c i • (v i).val)] with x hx hr he hs ht
    simp only [hs,Pi.sub_apply,he,ht,hr]
    exact (l (ι x) hx).le
  rw [dist_eq_norm_sub]
  apply b.trans_lt
  have h : δ * (M + 1) = ε := div_mul_cancel₀ _ (by positivity)
  nlinarith

theorem exercise_5_2_9_dense (n : ℕ) :
    (Submodule.span ℂ (range (bulkMono (n := n)))).topologicalClosure = ⊤ := by
  have o := (complete_ball n).1.1
  haveI : IsFiniteMeasure (bulk (UnitBall n)) :=
    ⟨by
      simpa [bulk] using (measure_mono (μ := volume) (subset_closure (s := UnitBall n))).trans_lt
        (p039_l08 n).2.1.isCompact_closure.measure_lt_top⟩
  rw [eq_top_iff]
  intro F _
  refine closure_minimal ?_ (Submodule.isClosed_topologicalClosure _) ((exercise_5_2_6 n).1 F)
  rintro G ⟨f,e,c⟩
  have s := ae_restrict_mem (μ := volume) o.measurableSet
  apply poly_L2 id (s.mono (fun _ h => subset_closure h)) bulkMono _
    (show f ∈ p165_l15 (UnitBall n) from ⟨(rep_diff G).congr e.symm,c⟩)
  · filter_upwards [s,rep_ae G] with x hx h using h.symm.trans (e hx)
  intro i
  filter_upwards [s,rep_ae (bulkMono i)] with x hx h using h.symm.trans (bulkMono_eval i hx)
abbrev DenseBulkMonomials := exercise_5_2_9_dense

variable (σ : Measure (Surface (UnitBall n))) [IsFiniteMeasure σ]
def edgeMono (i : MultiIndex n) : H σ := trace σ (p039_l08 n).2.1 (mono_regular i)

lemma edgeMono_eval (i : MultiIndex n) :
    ∀ᵐ x ∂σ, (edgeMono σ i).val x = p018_l35 x.val i :=
  (p165_l17 σ (p039_l08 n).2.1 (mono_regular i)).2.coeFn_toLp

theorem exercise_5_3_1_dense :
    (Submodule.span ℂ (range (edgeMono σ))).topologicalClosure = ⊤ := by
  rw [eq_top_iff]
  intro F _
  change F ∈ closure (↑(Submodule.span ℂ (range (edgeMono σ))) : Set (H σ))
  rw [Metric.mem_closure_iff]
  intro ε he
  obtain ⟨G,hG,t⟩ := Metric.mem_closure_iff.mp
    (show F.val ∈ closure (traces σ : Set (TraceL2 σ)) from F.property) (ε/2) (half_pos he)
  let V : H σ := ⟨G,(traces σ).le_topologicalClosure hG⟩
  obtain ⟨f,a,e⟩ := hG
  have l := poly_L2 Subtype.val (Eventually.of_forall (fun x => frontier_subset_closure x.property))
    (edgeMono σ) (edgeMono_eval σ) a (F := V) e.symm
  obtain ⟨W,u,r⟩ := Metric.mem_closure_iff.mp l (ε/2) (half_pos he)
  change dist F V < ε/2 at t
  exact ⟨W,u,(dist_triangle F V W).trans_lt (by linarith)⟩
abbrev DenseBoundaryMonomials := @exercise_5_3_1_dense

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter05
