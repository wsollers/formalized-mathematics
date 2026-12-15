import Bridger.RealAnalysisConstructive.Chapter08.Examples
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.DominatedConvergence

namespace Bridger.RealAnalysisConstructive.Chapter08
noncomputable section
open Real Set Filter Topology MeasureTheory intervalIntegral Chapter05

-- The continuous primitive is a superposition of increasingly rapid packets.
-- Their derivatives converge locally away from zero, not uniformly up to zero.
def window (x : ℝ) := (1+cos x)/2
def weight (n : ℕ) := 1/(n:ℝ)^2
def packet (n : ℕ) (x : ℝ) := weight n * (window x^(n+1)*cos ((n:ℝ)^4*x))
def slope (n : ℕ) (x : ℝ) :=
  weight n * ((((n:ℝ)+1)*window x^n*(-sin x/2))*cos ((n:ℝ)^4*x) +
    window x^(n+1)*(-sin ((n:ℝ)^4*x)*(n:ℝ)^4))
def envelope (x : ℝ) := ∑' n, packet n x
def singular (x : ℝ) := ∑' n, slope n x

lemma windowBounds (x : ℝ) : 0 ≤ window x ∧ window x ≤ 1 := by
  unfold window; constructor <;> linarith [(abs_le.mp (abs_cos_le_one x)).1,cos_le_one x]
lemma weightBounds (n : ℕ) : 0 ≤ weight n ∧ weight n ≤ 1 := by
  refine ⟨by unfold weight; positivity,?_⟩
  cases n with
  | zero => norm_num [weight]
  | succ n =>
    have h : (1:ℝ) ≤ n+1 := by simp
    unfold weight; push_cast
    exact (div_le_iff₀ (by positivity)).mpr (by nlinarith)
lemma weights : Summable weight := Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)
lemma packetBound (n : ℕ) (x : ℝ) : ‖packet n x‖ ≤ weight n := by
  obtain ⟨p,q⟩ := windowBounds x
  rw [Real.norm_eq_abs,packet,abs_mul,abs_of_nonneg (weightBounds n).1,
    abs_mul,abs_of_nonneg (pow_nonneg p _)]
  exact mul_le_of_le_one_right (weightBounds n).1
    ((mul_le_of_le_one_right (pow_nonneg p _) (abs_cos_le_one _)).trans
      (pow_le_one₀ p q))
lemma contEnvelope : Continuous envelope :=
  continuous_tsum (fun n => by unfold packet window; fun_prop) weights packetBound

lemma dPacket (n : ℕ) (x : ℝ) : HasDerivAt (packet n) (slope n x) x := by
  have u : HasDerivAt window (-sin x/2) x := ((hasDerivAt_cos x).const_add 1).div_const 2
  apply (((u.pow (n+1)).mul (dc ((n:ℝ)^4) x)).const_mul (weight n)).congr_deriv
  simp [slope,Pi.pow_apply]

lemma slopeBound (n : ℕ) {y r : ℝ} (h : window y ≤ r) :
    ‖slope n y‖ ≤ ((n:ℝ)+1+(n:ℝ)^4)*r^n := by
  obtain ⟨p,q⟩ := windowBounds y
  have t := pow_le_pow_left₀ p h n
  rw [Real.norm_eq_abs,slope,abs_mul,abs_of_nonneg (weightBounds n).1]
  refine (mul_le_of_le_one_left (abs_nonneg _) (weightBounds n).2).trans
    ((abs_add_le ..).trans ?_)
  rw [abs_mul,abs_mul,abs_mul,abs_mul,abs_mul,abs_of_nonneg (pow_nonneg p n),
    abs_of_nonneg (pow_nonneg p (n+1)),abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)+1),
    abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)^4)]
  have a : |-sin y/2| ≤ 1 := by rw [abs_div,abs_neg]; norm_num; linarith [abs_sin_le_one y]
  have b : |-sin ((n:ℝ)^4*y)| ≤ 1 := by rw [abs_neg]; exact abs_sin_le_one _
  have c : window y^(n+1) ≤ r^n := by
    rw [pow_succ]; exact (mul_le_of_le_one_right (pow_nonneg p _) q).trans t
  have d := p.trans h
  calc
    _ ≤ (((n:ℝ)+1)*r^n*1)*1+r^n*(1*(n:ℝ)^4) := by
      gcongr <;> first | exact a | exact b | exact abs_cos_le_one _ | exact t | exact c
    _ = _ := by ring

lemma envelopeDeriv (x : ℝ) (i : x ∈ Ioc 0 π) :
    HasDerivAt envelope (singular x) x ∧ ContinuousAt singular x := by
  let r := window (x/2)
  have h : ‖r‖ < 1 := by
    rw [Real.norm_eq_abs,abs_of_nonneg (windowBounds _).1]
    have v := cos_lt_cos_of_nonneg_of_le_pi le_rfl (show x/2 ≤ π by linarith [i.2,pi_pos])
      (half_pos i.1)
    rw [cos_zero] at v; unfold window; linarith
  have u : Summable fun n : ℕ => ((n:ℝ)+1+(n:ℝ)^4)*r^n := by
    simpa only [add_mul,pow_one,pow_zero] using
      ((summable_pow_mul_geometric_of_norm_lt_one 1 h).add
        (summable_pow_mul_geometric_of_norm_lt_one 0 h)).add
          (summable_pow_mul_geometric_of_norm_lt_one 4 h)
  let J := Ioo (x/2) (2*π-x/2)
  have j : x ∈ J := ⟨half_lt_self i.1,by linarith [i.2,pi_pos]⟩
  have w (n : ℕ) (y : ℝ) (v : y ∈ J) : ‖slope n y‖ ≤ ((n:ℝ)+1+(n:ℝ)^4)*r^n := by
    apply slopeBound
    have c : cos y ≤ cos (x/2) := by
      rcases le_total y π with t|t
      · exact cos_le_cos_of_nonneg_of_le_pi (half_pos i.1).le t v.1.le
      rw [← cos_two_pi_sub y]
      exact cos_le_cos_of_nonneg_of_le_pi (half_pos i.1).le (by linarith) (by linarith [v.2])
    unfold r window; linarith
  exact ⟨hasDerivAt_tsum_of_isPreconnected u isOpen_Ioo isPreconnected_Ioo
    (fun n y _ => dPacket n y) w j (Summable.of_norm_bounded weights (fun n => packetBound n x)) j,
    (continuousOn_tsum (fun n => by unfold slope window; fun_prop) u w).continuousAt
      (isOpen_Ioo.mem_nhds j)⟩

-- Multiplication by the window replaces each cosine coefficient by a
-- nonnegative weighted average of itself and its two neighbours.
def mass (m : ℕ) (k : ℤ) := ∫ x in 0..π, window x^m*cos (k*x)
lemma massNonneg (m : ℕ) (k : ℤ) : 0 ≤ mass m k := by
  induction m generalizing k with
  | zero =>
    have t := twice (f := fun x => cos (k*x)) (by intro; simp [mul_neg]) (by fun_prop)
    rw [cosInt] at t
    simp only [mass,pow_zero,one_mul]
    split at t <;> linarith [pi_pos]
  | succ m ih =>
    have a (x : ℝ) : window x^(m+1)*cos (k*x) =
        1/2*(window x^m*cos (k*x)) +
        1/4*(window x^m*cos ((↑(k+1):ℝ)*x)+window x^m*cos ((↑(k-1):ℝ)*x)) := by
      rw [pow_succ]; push_cast
      rw [add_mul,sub_mul,one_mul,cos_add,cos_sub]; unfold window; ring
    unfold mass
    simp_rw [a]
    rw [integral_add (Continuous.intervalIntegrable (by unfold window; fun_prop) ..)
      (Continuous.intervalIntegrable (by unfold window; fun_prop) ..),intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul,integral_add (Continuous.intervalIntegrable (by unfold window; fun_prop) ..)
        (Continuous.intervalIntegrable (by unfold window; fun_prop) ..)]
    exact add_nonneg (mul_nonneg (by norm_num) (ih k))
      (mul_nonneg (by norm_num) (add_nonneg (ih (k+1)) (ih (k-1))))

lemma centralMass (n : ℕ) : 1/(2*((n:ℝ)+1)) ≤ mass (n+1) 0 := by
  let b := 1/((n:ℝ)+1)
  have p : 0 < b := by unfold b; positivity
  have q : b ≤ 1 := (div_le_iff₀ (by positivity : 0 < (n:ℝ)+1)).mpr (by simp)
  simp only [mass,Int.cast_zero,zero_mul,cos_zero,mul_one]
  calc
    _ = ∫ _ in (0:ℝ)..b, (1/2:ℝ) := by rw [intervalIntegral.integral_const,smul_eq_mul]; unfold b; field_simp <;> ring
    _ ≤ ∫ x in (0:ℝ)..b, window x^(n+1) := by
      apply integral_mono_on p.le intervalIntegrable_const
        (Continuous.intervalIntegrable (by unfold window; fun_prop) ..)
      intro x i
      have a : 1-x/2 ≤ window x := by
        unfold window; nlinarith [one_sub_sq_div_two_le_cos (x := x),i.1,i.2.trans q]
      have w : ((n:ℝ)+1)*x ≤ 1 := by
        rw [mul_comm]; exact (le_div_iff₀ (by positivity : 0 < (n:ℝ)+1)).mp i.2
      have t := one_add_mul_le_pow (show -2 ≤ window x-1 by linarith [(windowBounds x).1]) (n+1)
      rw [show 1+(window x-1) = window x by ring,Nat.cast_add,Nat.cast_one] at t
      nlinarith [mul_le_mul_of_nonneg_left a (by positivity : 0 ≤ (n:ℝ)+1)]
    _ ≤ _ := integral_mono_interval le_rfl p.le (by linarith [pi_gt_three])
      (ae_of_all _ fun x => pow_nonneg (windowBounds x).1 _)
      (Continuous.intervalIntegrable (by unfold window; fun_prop) ..)

def testedPacket (n : ℕ) (k : ℤ) := ∫ x in 0..π, packet n x*cos (k*x)
lemma packetMass (n : ℕ) (k : ℤ) :
    testedPacket n k = weight n*(1/2*(mass (n+1) ((n:ℤ)^4+k)+mass (n+1) ((n:ℤ)^4-k))) := by
  unfold testedPacket packet mass
  rw [← integral_add (Continuous.intervalIntegrable (by unfold window; fun_prop) ..)
    (Continuous.intervalIntegrable (by unfold window; fun_prop) ..),
    ← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul]
  apply integral_congr; intro x _
  simp only [mul_assoc,p291_l09]
  push_cast
  rw [← add_mul,← sub_mul]; ring

lemma largeMoment (n : ℕ) (p : 0 < n) :
    1/8 ≤ (n:ℝ)^4*(∫ x in 0..π, envelope x*cos ((n:ℝ)^4*x)) := by
  let k := (n:ℤ)^4
  have s : HasSum (fun j => testedPacket j k) (∫ x in 0..π, envelope x*cos (k*x)) := by
    apply intervalIntegral.hasSum_integral_of_dominated_convergence
      (F := fun j x => packet j x*cos (k*x)) (fun j _ => weight j)
    · intro j
      exact (Continuous.intervalIntegrable (by unfold packet window; fun_prop) ..).aestronglyMeasurable_restrict_uIoc
    · intro j; filter_upwards with x _
      rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) (abs_cos_le_one _)).trans
        (packetBound j x)
    · exact ae_of_all _ fun _ _ => weights
    · exact intervalIntegrable_const
    exact ae_of_all _ fun x _ =>
      (Summable.of_norm_bounded weights (fun j => packetBound j x)).hasSum.mul_right _
  have h := s.summable.le_tsum n (fun j _ => by
    rw [packetMass]; exact mul_nonneg (weightBounds _).1
      (mul_nonneg (by norm_num) (add_nonneg (massNonneg ..) (massNonneg ..))))
  rw [s.tsum_eq,packetMass,show (n:ℤ)^4-k = 0 from sub_self _] at h
  have a : (1:ℝ) ≤ n := by exact_mod_cast p
  have v : 0 < (n:ℝ) := by positivity
  have e : (k:ℝ) = (n:ℝ)^4 := by simp [k]
  rw [← e]
  calc
    _ ≤ (k:ℝ)*(weight n*(1/2*(0+1/(2*((n:ℝ)+1))))) := by
      rw [e,weight]; field_simp; nlinarith
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by rw [e]; positivity)
      refine le_trans ?_ h
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (add_le_add (massNonneg ..) (centralMass n)) (by norm_num))
        (weightBounds _).1

lemma singularParts {g g' : ℝ → ℝ} (c : Continuous g) (d : Continuous g')
    (u : ∀ x, HasDerivAt g (g' x) x) :
    Starts (fun x => singular x*g x) 0 π
      (g π*envelope π-g 0*envelope 0-∫ x in 0..π, g' x*envelope x) := by
  have h := d.mul contEnvelope
  have t := (integral_hasDerivAt_left (h.intervalIntegrable 0 π)
    h.stronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt).continuousAt
  have z := tendsto_const_nhds (x := g π*envelope π) (f := 𝓝 (0:ℝ))
  apply (((z.sub ((c.mul contEnvelope).tendsto 0)).sub t.tendsto).mono_left
    nhdsWithin_le_nhds).congr'
  filter_upwards [Ioo_mem_nhdsGT pi_pos] with a i
  have v : ContinuousOn singular (Icc a π) :=
    fun x j => (envelopeDeriv x ⟨i.1.trans_le j.1,j.2⟩).2.continuousWithinAt
  try dsimp only
  rw [areaEq (f := fun x => singular x*g x) i.2.le (v.mul c.continuousOn)]
  have b := integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u := g) (u' := g') (v := envelope) (v' := singular) (a := a) (b := π)
    c.continuousOn contEnvelope.continuousOn (fun x _ => u x)
    (by rw [min_eq_left i.2.le,max_eq_right i.2.le]
        exact fun x j => (envelopeDeriv x ⟨i.1.trans j.1,j.2.le⟩).1)
    (d.intervalIntegrable ..) (v.intervalIntegrable_of_Icc i.2.le)
  simpa only [Pi.mul_apply,mul_comm] using b.symm

lemma singularCell {g g' : ℝ → ℝ} (c : Continuous g) (d : Continuous g')
    (u : ∀ x, HasDerivAt g (g' x) x) :
    RiemannValue (fun x => singular x*g x) 0 π
      (g π*envelope π-g 0*envelope 0-∫ x in 0..π, g' x*envelope x) := by
  let V := g π*envelope π-g 0*envelope 0-∫ x in 0..π, g' x*envelope x
  refine ⟨1,fun n => if n = 0 then 0 else π,fun _ => V,⟨rfl,rfl,?_⟩,?_,by simp [V]⟩
  · intro i h; interval_cases i; exact pi_pos.le
  intro i h; interval_cases i
  exact .inr (.inl ⟨pi_pos,localOfCont ordConnected_Ioc
    (fun x j => ((envelopeDeriv x j).2.mul c.continuousAt).continuousWithinAt),
    singularParts c d u⟩)

set_option maxHeartbeats 800000 in
theorem exercise_8_0_5_counterexample :
    ∃ (f : ℝ → ℝ) (L : ℝ) (M : ℝ → ℝ), RiemannValue f 0 π L ∧
      (∀ w, RiemannValue (fun x => f x*sin (w*x)) 0 π (M w)) ∧
      (∀ n : ℕ, 0 < n → 1/8 ≤ |M ((n:ℝ)^4)|) ∧ ¬ Tendsto M atTop (𝓝 0) := by
  let M (w : ℝ) := sin (w*π)*envelope π-sin (w*0)*envelope 0-
    ∫ x in (0:ℝ)..π, cos (w*x)*w*envelope x
  have b (n : ℕ) (p : 0 < n) : 1/8 ≤ |M ((n:ℝ)^4)| := by
    have e (x : ℝ) : cos ((n:ℝ)^4*x)*(n:ℝ)^4*envelope x =
        (n:ℝ)^4*(envelope x*cos ((n:ℝ)^4*x)) := by ring
    unfold M; simp_rw [e]
    rw [intervalIntegral.integral_const_mul,show sin ((n:ℝ)^4*π) = 0 by
      rw [← Nat.cast_pow,Real.sin_nat_mul_pi]]
    simp only [mul_zero,sin_zero,zero_mul,sub_zero,zero_sub,abs_neg]
    exact (largeMoment n p).trans (le_abs_self _)
  refine ⟨singular,envelope π-envelope 0,M,?_,
    fun w => singularCell (by fun_prop) (by fun_prop) (ds w),b,?_⟩
  · simpa using singularCell (g := fun _ => 1) (g' := fun _ => 0)
      continuous_const continuous_const (fun x => hasDerivAt_const x 1)
  intro h
  have v := h.abs.comp ((tendsto_pow_atTop (by decide : 4 ≠ 0)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ)))
  obtain ⟨n,p,t⟩ := ((eventually_gt_atTop (0:ℕ)).and
    (v.eventually (gt_mem_nhds (by norm_num : |(0:ℝ)| < 1/8)))).exists
  exact (b n p).not_gt t

abbrev ImproperSineObstruction := @exercise_8_0_5_counterexample

end
end Bridger.RealAnalysisConstructive.Chapter08
