import Lebl.TastyBitsOfSeveralComplexVariables.Chapter05.Bergman
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter05.Series
import Mathlib.Analysis.Complex.Schwarz

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter05
open Chapter01 MeasureTheory Filter Set Metric Complex
open scoped InnerProductSpace ComplexConjugate Real Topology ENNReal
variable {n : ℕ} {U : Set (Space n)} {z w : Space n}

def p162_l13 (U : Set (Space n)) := {w : Space n | (fun i => conj (w i)) ∈ U}
abbrev ConjugateDomain := @p162_l13

def point (o : IsOpen U) (z : Space n) : A U := by
  classical
  exact if h : z ∈ U then p162_l06 o h else 0

lemma reproduces (o : IsOpen U) (hz : z ∈ U) (F : A U) :
    ⟪point o z,F⟫_ℂ = rep F z := by
  classical
  rw [point,dif_pos hz,p162_l08]

-- The second argument is the original w, not its reflection.
def p162_l09 (o : IsOpen U) (z w : Space n) := ⟪point o z,point o w⟫_ℂ
abbrev BergmanKernel := @p162_l09

theorem p162_l12 (o : IsOpen U) (z : Space n) (hw : w ∈ U) :
    p162_l09 o z w = conj (rep (point o z) w) := by
  rw [← reproduces o hw,inner_conj_symm]; rfl
abbrev ConjugatedRieszSection := @p162_l12

theorem equation_5_1 (o : IsOpen U) (hz : z ∈ U) (F : A U) :
    rep F z = ∫ w in U, rep F w * p162_l09 o z w := by
  rw [← reproduces o hz F,p160_l48]
  exact setIntegral_congr_fun o.measurableSet fun w hw => by rw [p162_l12 o z hw]
abbrev BergmanReproduction := @equation_5_1

theorem proposition_5_2_2 (o : IsOpen U) :
    (∀ w ∈ U, DifferentiableOn ℂ (fun z => p162_l09 o z w) U) ∧
    (∀ z ∈ U, DifferentiableOn ℂ (fun w => conj (p162_l09 o z w)) U) ∧
    ∀ z ∈ U, ∀ w ∈ U, conj (p162_l09 o z w) = p162_l09 o w z := by
  refine ⟨fun w _ => (rep_diff (point o w)).congr (fun z hz => reproduces o hz _),
    fun z _ => (rep_diff (point o z)).congr (fun w hw => ?_),fun z _ w _ => inner_conj_symm _ _⟩
  rw [p162_l12 o z hw,starRingEnd_self_apply]
abbrev HermitianHolomorphicSections := @proposition_5_2_2

theorem p162_l28 (o : IsOpen U) (hz : z ∈ U) (hw : w ∈ U) :
    p162_l09 o z w = ∫ x in U, p162_l09 o z x * conj (p162_l09 o w x) := by
  rw [p162_l09,p160_l48]
  apply setIntegral_congr_fun o.measurableSet
  intro x hx
  dsimp only; erw [p162_l12 o z hx,p162_l12 o w hx,starRingEnd_self_apply,mul_comm]
abbrev KernelComposition := @p162_l28

lemma point_continuous (o : IsOpen U) : ContinuousOn (point o) U := by
  intro x hx
  obtain ⟨r,p,s⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (o.mem_nhds hx)
  obtain ⟨C,c,b⟩ := lemma_5_2_1 o (isCompact_closedBall x r) s
  suffices ContinuousAt (point o) x from this.continuousWithinAt
  rw [Metric.continuousAt_iff]
  intro ε he
  have lim : Tendsto (fun y => (C+C)/r * dist y x) (𝓝 x) (𝓝 0) := by
    simpa using ((tendsto_id (x := 𝓝 x)).dist (tendsto_const_nhds (x := x))).const_mul ((C+C)/r)
  obtain ⟨δ,q,hδ⟩ := Metric.mem_nhds_iff.mp
    ((lim.eventually (gt_mem_nhds he)).and (ball_mem_nhds x p))
  refine ⟨δ,q,fun y hy => ?_⟩
  obtain ⟨e,ty⟩ := hδ (mem_ball.mpr hy)
  let F := point o y - point o x
  have m : MapsTo (rep F) (ball x r) (closedBall (rep F x) ((C+C)*‖F‖)) := by
    intro y hy
    rw [mem_closedBall,dist_eq_norm_sub,add_mul]
    exact norm_sub_le_of_le (b F y (ball_subset_closedBall hy)) (b F x (mem_closedBall_self p.le))
  have a := dist_le_div_mul_dist_of_mapsTo_ball
    ((rep_diff F).mono (ball_subset_closedBall.trans s)) m ty
  have t : dist (rep F y) (rep F x) = ‖F‖^2 := by
    rw [dist_eq_norm_sub,← reproduces o (s (ball_subset_closedBall ty)),
      ← reproduces o hx,← inner_sub_left]
    change ‖⟪F,F⟫_ℂ‖ = _
    simp [inner_self_eq_norm_sq_to_K]
  rw [t] at a
  rw [dist_eq_norm_sub]
  change ‖F‖ < ε
  by_cases zero : ‖F‖ = 0
  · rwa [zero]
  apply lt_of_le_of_lt _ (show (C+C)/r * dist y x < ε from e)
  apply le_of_mul_le_mul_right _ (lt_of_le_of_ne (norm_nonneg F) (Ne.symm zero))
  convert! a using 1 <;> ring

theorem proposition_5_2_5 {ι : Type*} (o : IsOpen U) (b : HilbertBasis ι ℂ (A U))
    {K : Set (Space n × Space n)} (k : IsCompact K) (s : K ⊆ U ×ˢ U) :
    (∀ z ∈ U, ∀ w ∈ U,
      HasSum (fun i => rep (b i) z * conj (rep (b i) w)) (p162_l09 o z w)) ∧
    TendstoUniformlyOn (fun t : Finset ι => fun p : Space n × Space n =>
      ∑ i ∈ t, rep (b i) p.1 * conj (rep (b i) p.2)) (fun p => p162_l09 o p.1 p.2) atTop K := by
  constructor
  · intro z hz w hw
    simpa only [reproduces o hz,reproduces o hw,p162_l09] using p163_l75 b (point o) z w
  have c := point_continuous o
  have t := p164_l43 b k (c.mono (image_subset_iff.mpr (fun _ h => (s h).1)))
    (c.mono (image_subset_iff.mpr (fun _ h => (s h).2)))
  rw [Metric.tendstoUniformlyOn_iff] at t ⊢
  intro ε he
  filter_upwards [t ε he] with a ha
  intro p hp
  simpa only [p162_l09,reproduces o (s hp).1,reproduces o (s hp).2] using ha p hp
abbrev BergmanBasisExpansion := @proposition_5_2_5

def KernelConditions (U : Set (Space n)) (L : Space n → Space n → ℂ) : Prop :=
  (∀ w ∈ U, ∃ F : A U, EqOn (fun x => L x w) (rep F) U) ∧
  (∀ z ∈ U, ∀ w ∈ U, conj (L z w) = L w z) ∧
  ∀ z ∈ U, ∀ F : A U, rep F z = ∫ w in U, rep F w * L z w

theorem exercise_5_2_5 (o : IsOpen U) :
    KernelConditions U (p162_l09 o) ∧ ∀ L, KernelConditions U L →
      ∀ z ∈ U, ∀ w ∈ U, L z w = p162_l09 o z w := by
  refine ⟨⟨fun w _ => ⟨point o w,fun _ hx => reproduces o hx _⟩,
    (proposition_5_2_2 o).2.2,fun _ hz => equation_5_1 o hz⟩,?_⟩
  rintro L ⟨a,b,c⟩ z hz w hw
  obtain ⟨G,t⟩ := a w hw
  have id (F) : ⟪G,F⟫_ℂ = ⟪point o w,F⟫_ℂ := by
    rw [reproduces o hw,p160_l48,c w hw F]
    apply setIntegral_congr_fun o.measurableSet
    intro x hx
    dsimp only; erw [← t hx,b x hx w hw]
  have eq : G = point o w := by
    apply sub_eq_zero.mp
    apply (inner_self_eq_zero (𝕜 := ℂ)).mp
    rw [inner_sub_left,id,sub_self]
  have e : L z w = rep G z := t hz
  rw [e,eq]
  exact (reproduces o hz (point o w)).symm
abbrev BergmanCharacterization := @exercise_5_2_5

theorem exercise_5_2_4_a (o : IsOpen U) (b : Bornology.IsBounded U) (hz : z ∈ U) :
    ∃ c : ℝ, 0 < c ∧ p162_l09 o z z = c := by
  haveI : IsFiniteMeasure (bulk U) :=
    ⟨by simpa [bulk] using (measure_mono (subset_closure (s := U))).trans_lt b.isCompact_closure.measure_lt_top⟩
  have h : MemLp (fun _ : Space n => (1:ℂ)) 2 (bulk U) := memLp_const 1
  have ne : point o z ≠ 0 := by
    intro e
    have a := (reproduces o hz (embed (differentiableOn_const 1) h)).trans
      (rep_embed o (differentiableOn_const 1) h hz)
    simp [e] at a
  exact ⟨‖point o z‖^2,by positivity,by rw [p162_l09,inner_self_eq_norm_sq_to_K,ofReal_pow]; rfl⟩
abbrev StrictDiagonal := @exercise_5_2_4_a

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter05
