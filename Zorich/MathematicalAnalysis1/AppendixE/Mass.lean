import Zorich.MathematicalAnalysis1.ExaminationTopics.Stieltjes
import Zorich.MathematicalAnalysis1.Chapter06.IntegralProblems
import Mathlib.Analysis.Normed.Operator.Mul

namespace Zorich.MathematicalAnalysis1.AppendixE
noncomputable section
open Set Filter Topology MeasureTheory Chapter06 ExaminationTopics

variable {a b : ℝ}

theorem p598_l16 {I : ℝ → ℝ → ℝ} (h : definition_6_2_1 I a b) (C : ℝ)
    {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    I x y = (I a y + C) - (I a x + C) := by
  linarith [h a (left_mem_Icc.mpr (hx.1.trans hx.2)) x hx y hy]
abbrev AdditivePotentialWithConstant := @p598_l16

theorem p598_l19_obstruction :
    ∃ F : ℝ → ℝ, definition_6_2_1 (fun x y => F y - F x) 0 1 ∧
      F 0 ≠ F 0 - F 0 := by
  exact ⟨fun _ => 1, by intro x _ y _ z _; ring, by norm_num⟩
abbrev ConstantPotentialObstruction := p598_l19_obstruction

theorem p598_l19_corrected (F : ℝ → ℝ) (h : a ≤ b) :
    definition_6_2_1 (fun x y => F y - F x) a b ∧
    (∀ x ∈ Icc a b, F x = (F x - F a) + F a) ∧
    ((∀ x ∈ Icc a b, F x = F x - F a) ↔ F a = 0) := by
  refine ⟨(p395_l39 h).mpr ⟨F, by intros; rfl⟩, fun _ _ => (sub_add_cancel _ _).symm,
    fun e => by simpa using e a (left_mem_Icc.mpr h), ?_⟩
  intro e x _
  simp [e]
abbrev NormalizeEndpointPotential := @p598_l19_corrected

theorem p598_l20 {F : ℝ → ℝ} (h : ¬ ContinuousOn F (Icc a b)) :
    ¬ ContinuousOn (fun x => F x - F a) (Icc a b) ∧
    ¬ ∃ p, Proper p a b ∧ ∀ x ∈ Icc a b, (∫ t in a..x, p t) = F x - F a := by
  have d : ¬ ContinuousOn (fun x => F x - F a) (Icc a b) := by
    intro k
    exact h (by simpa [Pi.add_def] using k.add (continuousOn_const (c := F a)))
  refine ⟨d, ?_⟩
  rintro ⟨p,hp,e⟩
  exact d ((lemma_6_2_3 hp).congr fun x hx => (e x hx).symm)
abbrev DiscontinuousPotentialHasNoDensity := @p598_l20

abbrev p601_l06 := atomStep 0
abbrev HeavisideAtOrigin := p601_l06

theorem p598_l28_obstruction :
    (-1/2 : ℝ) ∈ Icc (-1 : ℝ) 1 ∧ (-1/2 : ℝ) ∉ Ico (1 : ℝ) 0 ∪ Icc 0 1 := by
  norm_num
abbrev MissingNegativeHalf := p598_l28_obstruction

theorem p598_l28_corrected :
    (∀ x ∈ Ico (-1 : ℝ) 0, p601_l06 x - p601_l06 (-1) = 0) ∧
    (∀ x ∈ Icc (0 : ℝ) 1, p601_l06 x - p601_l06 (-1) = 1) := by
  constructor
  · intro x hx; norm_num [p601_l06, atomStep, hx.2.not_ge]
  · intro x hx; norm_num [p601_l06, atomStep, hx.1]
abbrev StringWithCentralBead := p598_l28_corrected

theorem p599_l04 :
    (∀ a b : ℝ, a < 0 → 0 < b → p601_l06 b - p601_l06 a = 1) ∧
    (∀ a b : ℝ, a < b → b < 0 ∨ 0 < a → p601_l06 b - p601_l06 a = 0) := by
  constructor
  · intro a b l r; simp [p601_l06, atomStep, l.not_ge, r.le]
  · rintro a b h (l | r)
    · simp [p601_l06, atomStep, l.not_ge, (h.trans l).not_ge]
    · simp [p601_l06, atomStep, r.le, (r.trans h).le]
abbrev DeltaIntervalMass := p599_l04

def localDensity (x r : ℝ) := (p601_l06 (x+r) - p601_l06 (x-r)) / (2*r)

theorem p598_l29 :
    Tendsto (localDensity 0) (𝓝[>] 0) atTop ∧
    ∀ x : ℝ, x ≠ 0 → Tendsto (localDensity x) (𝓝[>] 0) (𝓝 0) := by
  constructor
  · have h : Tendsto (fun r : ℝ => 2*r) (𝓝[>] 0) (𝓝[>] 0) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨by simpa using (tendsto_nhdsWithin_of_tendsto_nhds
        (show Tendsto (fun r : ℝ => 2*r) (𝓝 0) (𝓝 (2*0)) from
          tendsto_const_nhds.mul tendsto_id) (s := Ioi 0)), ?_⟩
      filter_upwards [self_mem_nhdsWithin] with r hr using mul_pos two_pos (mem_Ioi.mp hr)
    apply (tendsto_inv_nhdsGT_zero.comp h).congr'
    filter_upwards [self_mem_nhdsWithin] with r hr
    have u : 0 < r := hr
    change (2*r)⁻¹ = localDensity 0 r
    rw [localDensity, p599_l04.1 (0-r) (0+r) (by linarith) (by linarith), one_div]
  intro x hx
  apply tendsto_const_nhds.congr'
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds (abs_pos.mpr hx))] with r hr h
  have u : 0 < r := hr
  have v : x+r < 0 ∨ 0 < x-r := by
    rcases lt_or_gt_of_ne hx with l | l
    · rw [abs_of_neg l] at h; left; linarith
    · rw [abs_of_pos l] at h; right; linarith
  rw [localDensity, p599_l04.2 (x-r) (x+r) (by linarith) v, zero_div]
abbrev DensityByShrinkingNeighborhoods := p598_l29

lemma stepDiscontinuous (l : a < 0) (r : 0 ≤ b) :
    ¬ ContinuousWithinAt p601_l06 (Icc a b) 0 := by
  intro h
  obtain ⟨δ,d,H⟩ := Metric.continuousWithinAt_iff.mp h 1 one_pos
  let x := max a (-δ/2)
  have n : x < 0 := max_lt l (by linarith)
  have k := H (show x ∈ Icc a b from ⟨le_max_left _ _,n.le.trans r⟩)
    (by rw [Real.dist_eq, sub_zero, abs_of_neg n]; linarith [show -δ/2 ≤ x from le_max_right _ _])
  norm_num [Real.dist_eq, p601_l06, atomStep, n.not_ge] at k

theorem p599_l11 (l : a < 0) (r : 0 < b) :
    ¬ ∃ p, Proper p a b ∧ ∀ x ∈ Icc a b, (∫ t in a..x, p t) = p601_l06 x - p601_l06 a :=
  (p598_l20 (F := p601_l06) (a := a) (b := b)
    (fun h => stepDiscontinuous l r.le (h 0 ⟨l.le,r.le⟩))).2
abbrev NoOrdinaryDeltaDensity := @p599_l11

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ}

def example_e_1_4_center (m : Fin n → ℝ) (x : Fin n → V) :=
  ∑ i, (m i / ∑ j, m j) • x i
abbrev ParticleCenter := @example_e_1_4_center

theorem example_e_1_4 (m : Fin n → ℝ) (hm : 0 < ∑ i, m i)
    (x v : Fin n → ℝ → V) (acc F : Fin n → V) (t : ℝ)
    (dx : ∀ i u, HasDerivAt (x i) (v i u) u)
    (dv : ∀ i, HasDerivAt (v i) (acc i) t)
    (law : ∀ i, m i • acc i = F i) :
    HasDerivAt (fun u => example_e_1_4_center m (fun i => x i u))
      (example_e_1_4_center m (fun i => v i t)) t ∧
    HasDerivAt (deriv (fun u => example_e_1_4_center m (fun i => x i u)))
      (example_e_1_4_center m acc) t ∧
    (∑ i, m i • acc i) = ∑ i, F i ∧
    (∑ i, m i) • example_e_1_4_center m acc = ∑ i, F i := by
  have vel (u : ℝ) : HasDerivAt (fun y => example_e_1_4_center m (fun i => x i y))
      (example_e_1_4_center m (fun i => v i u)) u :=
    HasDerivAt.fun_sum (u := Finset.univ) (A := fun i => (m i / ∑ j, m j) • x i)
      (A' := fun i => (m i / ∑ j, m j) • v i u) fun i _ => (dx i u).const_smul _
  refine ⟨vel t,?_,Finset.sum_congr rfl fun i _ => law i,?_⟩
  · rw [deriv_eq vel]
    exact HasDerivAt.fun_sum (u := Finset.univ) (A := fun i => (m i / ∑ j, m j) • v i)
      (A' := fun i => (m i / ∑ j, m j) • acc i) fun i _ => (dv i).const_smul _
  unfold example_e_1_4_center
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [smul_smul, mul_div_cancel₀ _ hm.ne', law]
abbrev ResultantParticleMotion := @example_e_1_4

def p599_l57 [CompleteSpace V] [MeasurableSpace V] (D : Set V) (μ : Measure V)
    (_ : IntegrableOn (fun x => x) D μ) (_ : 0 < μ.real D) :=
  (μ.real D, (μ.real D)⁻¹ • ∫ x in D, x ∂μ)
abbrev SpatialBodyMassAndCenter := @p599_l57

def p599_l70 (m : ℝ → ℝ) (a b M c : ℝ) :=
  0 < M ∧ topic_2_1_9 (fun _ => 1) m a b M ∧ topic_2_1_9 id m a b (M*c)
abbrev LinearBodyMassAndCenter := p599_l70

theorem p599_l78 (m : ℝ → ℝ) (h : a < b) (u : m a < m b) (J : ℝ) :
    p599_l70 m a b (m b - m a) (J / (m b - m a)) ↔
      Tendsto (weightedSum id m) (FineFilter a b) (𝓝 J) := by
  have v : ∀ q : Tagged a b, weightedSum (fun _ => 1) m q = m b - m a := by
    intro q; simpa [weightedSum] using telescope q.p m
  have t : topic_2_1_9 (fun _ => 1) m a b (m b - m a) :=
    ⟨h,tendsto_const_nhds.congr (fun q => (v q).symm)⟩
  simp only [p599_l70, sub_pos.mpr u, t, true_and, mul_div_cancel₀ _ (sub_pos.mpr u).ne']
  exact ⟨fun k => k.2, fun k => ⟨h,k⟩⟩
abbrev CenterFromTaggedMoments := @p599_l78

variable {W U : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup U] [NormedSpace ℝ U]

def p599_l92 (B : V →L[ℝ] W →L[ℝ] U) (f : ℝ → V) (g : ℝ → W) (q : Tagged a b) :=
  ∑ i ∈ Finset.range q.p.n, B (f (q.t i)) (g (q.p.x (i+1)) - g (q.p.x i))
abbrev PairedStieltjesSum := @p599_l92

def equation_e_1 (B : V →L[ℝ] W →L[ℝ] U) (f : ℝ → V) (g : ℝ → W) (a b : ℝ) (J : U) :=
  a < b ∧ Tendsto (p599_l92 B f g) (FineFilter a b) (𝓝 J)
abbrev PairedStieltjesIntegral := @equation_e_1

theorem equation_e_1_real (f g : ℝ → ℝ) (J : ℝ) :
    equation_e_1 (ContinuousLinearMap.mul ℝ ℝ) f g a b J ↔ topic_2_1_9 f g a b J := Iff.rfl
abbrev RealStieltjesSpecialization := @equation_e_1_real

theorem p600_l22 (f : ℝ → ℝ) (J : ℝ) :
    topic_2_1_9 f id a b J ↔ a < b ∧ HasRiemann f a b J := by
  rw [p354_l23] <;> rfl
abbrev IdentityIntegrator := @p600_l22

theorem p600_l22_vector (f : ℝ → V) (J : V) :
    equation_e_1 (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] V →L[ℝ] V).flip f id a b J ↔
      a < b ∧ p360_l18 f a b J := Iff.rfl
abbrev VectorIdentityIntegrator := @p600_l22_vector

end
end Zorich.MathematicalAnalysis1.AppendixE
