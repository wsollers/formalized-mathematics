import Lebl.BasicAnalysis2.Chapter11.Fourier

noncomputable section
namespace Lebl.BasicAnalysis2.Chapter11
open Filter Set MeasureTheory
open scoped Topology ComplexConjugate InnerProductSpace

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def p197_l08 (a b : ℝ) (f g : ℝ → ℂ) := ∫ x in a..b, f x*conj (g x)
abbrev IntervalPairing := p197_l08 -- 197:7-17 The first argument is linear; use the reversed order in Hilbert space notation.
def p197_l19 (a b : ℝ) (f : ℝ → ℂ) := Real.sqrt (∫ x in a..b, ‖f x‖^2)
abbrev MeanSquareSize := p197_l19 -- 197:18-30 A seminorm on functions, a norm on almost-everywhere classes.
open Lebl.BasicAnalysis1.Chapter05 in
theorem p197_l17_counterexample :
    ∃ f : ℝ → ℂ, CRI f 0 1 ∧ f 0 ≠ 0 ∧ IntervalPairing 0 1 f f = 0 ∧ MeanSquareSize 0 1 f = 0 := by
  let f := fun t : ℝ => if t = 0 then (1:ℂ) else 0
  have i := lemma_5_2_7 (show (0:ℝ) ≤ 1 by norm_num)
    (continuousOn_const (c := (0:ℝ)))
  have k (v : ℂ → ℝ) (z : v 0 = 0) : RI (fun t => v (f t)) 0 1 :=
    (proposition_5_2_10 i (finite_singleton 0) (fun t ht => by
      simp [f,show t ≠ 0 from ht.2,z])).1
  refine ⟨f,⟨k Complex.re rfl,k Complex.im rfl⟩,by simp [f],?_,?_⟩
  · unfold IntervalPairing p197_l08
    rw [intervalIntegral.integral_congr_Ioo_of_le zero_le_one (g := fun _ => (0:ℂ))
      (fun t ht => by simp [f,ht.1.ne'])]
    simp
  unfold MeanSquareSize p197_l19
  rw [intervalIntegral.integral_congr_Ioo_of_le zero_le_one (g := fun _ => (0:ℝ))
    (fun t ht => by simp [f,ht.1.ne'])]
  simp
abbrev NullPointMass := p197_l17_counterexample -- 197:7-30 An endpoint indicator is a nonzero proper function of zero squared integral.

theorem p197_l17_corrected {α : Type*} [MeasurableSpace α] (μ : Measure α) (u : Lp ℂ 2 μ) :
    (⟪u,u⟫_ℂ = 0 ↔ u = 0) ∧ (‖u‖ = 0 ↔ u = 0) :=
  ⟨inner_self_eq_zero,norm_eq_zero⟩
abbrev PositiveOnClasses := @p197_l17_corrected -- 197:7-30 Taking equivalence classes modulo null sets restores positive definiteness.
theorem remark_11_8_6 {d : ℕ} (z w : EuclideanSpace ℂ (Fin d)) :
    ⟪w,z⟫_ℂ = ∑ i, z i*conj (w i) ∧ ‖z‖^2 = ∑ i, ‖z i‖^2 := by
  constructor
  · simp [PiLp.inner_apply,RCLike.inner_apply,mul_comm]
  · exact EuclideanSpace.norm_sq_eq z
abbrev EuclideanPairing := @remark_11_8_6 -- 197:31-44 Finite-dimensional counterpart of the integral pairing.
abbrev definition_11_8_7 (v : ι → E) := Orthonormal ℂ v
abbrev OrthonormalModes := @definition_11_8_7 -- 197:46-58 Unit vectors with mutually zero pairings.
def p197_l59 (v : ι → E) := ∀ i j, i ≠ j → ⟪v i,v j⟫_ℂ = 0
abbrev OrthogonalModes := @p197_l59 -- 197:59-60 Orthogonality alone omits normalization.
def p198_l04 (v : ι → E) (f : E) (i : ι) := ⟪v i,f⟫_ℂ
abbrev Coordinates := @p198_l04 -- 198:3-17 Coordinates are the pairings with individual modes.
def p198_l18 (v : ι → E) (u : ι → ℂ) (s : Finset ι) := ∑ i ∈ s, u i • v i
abbrev Synthesis := @p198_l18 -- 198:18-24 Partial projection uses a finite linear combination, including the first k indices.

variable (v : ι → E) (h : OrthonormalModes v) (s : Finset ι) (x : E)
include h
theorem p199_l03 (u : ι → ℂ) : ‖Synthesis v u s‖^2 = ∑ i ∈ s, ‖u i‖^2 := by
  apply Complex.ofReal_injective
  have e := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (Synthesis v u s)
  rw [RCLike.ofReal_eq_complex_ofReal] at e
  rw [Complex.ofReal_pow,← e]
  unfold Synthesis p198_l18
  rw [sum_inner,Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [inner_smul_left,h.inner_right_sum u hi]
  simp [Complex.conj_mul',Complex.sq_norm]
  rw [← Complex.ofReal_pow,Complex.sq_norm]
abbrev FiniteEnergy := @p199_l03 -- 199:3-25 A finite synthesis has squared norm equal to its coefficient energy.
theorem p199_l29 (d : ι → ℂ) :
    ‖x-Synthesis v d s‖^2 =
      ‖x-Synthesis v (Coordinates v x) s‖^2+∑ i ∈ s, ‖Coordinates v x i-d i‖^2 := by
  let c := Coordinates v x
  let e := x-Synthesis v c s
  have k (i : ι) (hi : i ∈ s) : ⟪v i,e⟫_ℂ = 0 := by
    unfold e Synthesis p198_l18
    rw [inner_sub_right,h.inner_right_sum c hi]; exact sub_self _
  have z : ⟪Synthesis v (c-d) s,e⟫_ℂ = 0 := by
    rw [Synthesis,p198_l18,sum_inner]
    exact Finset.sum_eq_zero fun i hi => by rw [inner_smul_left,k i hi,mul_zero]
  have b : Synthesis v (c-d) s+e = x-Synthesis v d s := by
    simp only [e,Synthesis,p198_l18,Pi.sub_apply,sub_smul,Finset.sum_sub_distrib]; abel
  have q := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ z
  simp only [← sq,b,p199_l03 v h s,Pi.sub_apply] at q
  exact q.trans (add_comm _ _)
abbrev PythagoreanError := @p199_l29 -- 198:66-199:68 Every coefficient error contributes its squared magnitude to excess loss.
theorem theorem_11_8_8 (d : ι → ℂ) :
    ‖x-Synthesis v (Coordinates v x) s‖^2 ≤ ‖x-Synthesis v d s‖^2 ∧
    (‖x-Synthesis v (Coordinates v x) s‖^2 = ‖x-Synthesis v d s‖^2 ↔
      ∀ i ∈ s, d i = Coordinates v x i) := by
  rw [p199_l29 v h s x d]
  refine ⟨le_add_of_nonneg_right (by positivity),?_⟩
  rw [eq_comm,add_eq_left,Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg _)]
  simp [sub_eq_zero]
  exact forall_congr' fun i => forall_congr' fun _ => eq_comm
abbrev BestFiniteApproximation := @theorem_11_8_8 -- 198:25-199:68 The Fourier truncation uniquely minimizes squared error on the selected coordinates.
theorem p199_l70 : ‖x-Synthesis v (Coordinates v x) s‖^2 =
    ‖x‖^2 - ∑ i ∈ s, ‖Coordinates v x i‖^2 := by
  have t := p199_l29 v h s x (fun _ => 0)
  simp only [Synthesis,p198_l18,zero_smul,Finset.sum_const_zero,sub_zero] at t
  exact eq_sub_of_add_eq t.symm
abbrev ResidualEnergy := @p199_l70 -- 199:70-98 Subtract the captured energy to obtain the residual energy.
theorem theorem_11_8_9 :
    Summable (fun i => ‖Coordinates v x i‖^2) ∧ (∑' i, ‖Coordinates v x i‖^2) ≤ ‖x‖^2 ∧
    Tendsto (Coordinates v x) cofinite (𝓝 0) := by
  have k := h.inner_products_summable x
  refine ⟨k,h.tsum_inner_products_le x,tendsto_zero_iff_norm_tendsto_zero.mpr ?_⟩
  simpa [Coordinates,p198_l04] using k.tendsto_cofinite_zero.sqrt
abbrev BesselAndDecay := @theorem_11_8_9 -- 199:99-123 Bessel bounds all squared coefficients and forces their decay along the cofinite filter.
omit h

theorem p205_l03 {α : Type*} [MeasurableSpace α] (μ : Measure α) (f g : Lp ℂ 2 μ) :
    ⟪g,f⟫_ℂ = (∫ x, f x*conj (g x) ∂μ) ∧
    ‖f‖^2 = ∫ x, ‖f x‖^2 ∂μ := by
  constructor
  · rw [MeasureTheory.L2.inner_def]; simp [RCLike.inner_apply',mul_comm]
  · have e := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) f
    rw [MeasureTheory.L2.inner_def] at e
    simp_rw [inner_self_eq_norm_sq_to_K] at e
    have cast (a : ℝ) : (a : ℂ)^2 = ↑(a^2) := (Complex.ofReal_pow a 2).symm
    simp_rw [RCLike.ofReal_eq_complex_ofReal,cast,integral_complex_ofReal] at e
    exact Complex.ofReal_injective e.symm
abbrev IntegralRealization := @p205_l03 -- 205:3-84 Use restricted length or normalized Haar measure to recover the integral and norm formulas.

variable {a b : ℝ} {f g : ℝ → ℂ}

private theorem properSquareClass (h : CRI f a b) :
    MemLp f 2 (volume.restrict (Ioc a b)) := by
  obtain ⟨l,L,r⟩ := h.1.2.1
  obtain ⟨m,M,i⟩ := h.2.2.1
  have k := (p142_l53 h).1.1.aestronglyMeasurable
  apply (memLp_top_of_bound k (|l|+|L|+(|m|+|M|)) ?_).mono_exponent (by simp)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  have t := Ioc_subset_Icc_self hx
  refine (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add ?_ ?_)
  · exact abs_le.mpr ⟨by linarith [(r x t).1,neg_le_abs l,abs_nonneg L],
      by linarith [(r x t).2,le_abs_self L,abs_nonneg l]⟩
  exact abs_le.mpr ⟨by linarith [(i x t).1,neg_le_abs m,abs_nonneg M],
    by linarith [(i x t).2,le_abs_self M,abs_nonneg m]⟩

private theorem classEnergy (e : a ≤ b) (h : MemLp f 2 (volume.restrict (Ioc a b))) :
    ‖h.toLp f‖^2 = ∫ x in a..b, ‖f x‖^2 := by
  rw [intervalIntegral.integral_of_le e,(p205_l03 _ (h.toLp f) (h.toLp f)).2]
  apply integral_congr_ae
  filter_upwards [h.coeFn_toLp] with x hx using by rw [hx]

theorem exercise_11_8_5 (h : CRI f a b) (k : CRI g a b) :
    ‖IntervalPairing a b f g‖^2 ≤
      (∫ x in a..b, ‖f x‖^2) * (∫ x in a..b, ‖g x‖^2) := by
  have F := properSquareClass h
  have G := properSquareClass k
  have eq : IntervalPairing a b f g = ⟪G.toLp g,F.toLp f⟫_ℂ := by
    rw [IntervalPairing,p197_l08,intervalIntegral.integral_of_le h.1.1,
      (p205_l03 _ (F.toLp f) (G.toLp g)).1]
    apply integral_congr_ae
    filter_upwards [F.coeFn_toLp,G.coeFn_toLp] with x hx hy using by rw [hx,hy]
  rw [eq,← classEnergy h.1.1 F,← classEnergy h.1.1 G,mul_comm,← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) _
abbrev SchwarzSquared := @exercise_11_8_5 -- 206:13-41 The integral pairing agrees with the Hilbert pairing for the two proper functions.

theorem exercise_11_8_6 (h : CRI f a b) (k : CRI g a b) :
    MeanSquareSize a b (f+g) ≤ MeanSquareSize a b f + MeanSquareSize a b g := by
  have F := properSquareClass h
  have G := properSquareClass k
  unfold MeanSquareSize p197_l19
  rw [← classEnergy h.1.1 (F.add G),← classEnergy h.1.1 F,← classEnergy h.1.1 G,
    F.toLp_add G]
  simpa [Real.sqrt_sq (norm_nonneg _)] using norm_add_le (F.toLp f) (G.toLp g)
abbrev L2Triangle := @exercise_11_8_6 -- 206:42-43 Transfer the triangle inequality to mean-square sizes on any closed interval.

end Lebl.BasicAnalysis2.Chapter11
