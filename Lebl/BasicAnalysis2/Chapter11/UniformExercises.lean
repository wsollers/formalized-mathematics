import Lebl.BasicAnalysis2.Chapter11.Uniform
import Mathlib.Algebra.Order.Round

noncomputable section
namespace Lebl.BasicAnalysis2.Chapter11
open Set Filter
open scoped Topology Real Classical

def ripple (n : ℕ) (x : ℝ) := Real.sin (2^n*x)/2^n
def nodes := {x : ℝ | ∀ᶠ n : ℕ in atTop, Real.cos (2^n*x) = 1}

theorem p152_l04 : Dense nodes := by
  rw [Metric.dense_iff]
  intro x r hr
  obtain ⟨m,hm⟩ := ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).eventually
    (eventually_gt_atTop (π/r))).exists
  let k := round (2^m*x/(2*π))
  refine ⟨k*(2*π)/2^m,?_,?_⟩
  · rw [Metric.mem_ball,Real.dist_eq,abs_sub_comm]
    have b : |2^m*x/(2*π)-k| ≤ 1/2 := abs_sub_round _
    rw [abs_le] at b
    rw [div_lt_iff₀ hr] at hm
    rw [abs_lt]
    have hp := Real.pi_pos
    constructor <;> field_simp at * <;> nlinarith
  · change ∀ᶠ n : ℕ in atTop, _
    filter_upwards [eventually_ge_atTop m] with n hn
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hn
    convert Real.cos_int_mul_two_pi (2^i*k) using 2
    push_cast; rw [pow_add]; field_simp <;> ring
abbrev DenseDyadicPhases := p152_l04 -- 152:4-9 Integer multiples of dyadically divided full turns approximate every real point.

private theorem rippleD (n : ℕ) (x : ℝ) : HasDerivAt (ripple n) (Real.cos (2^n*x)) x := by
  convert! ((Real.hasDerivAt_sin _).comp x ((hasDerivAt_id' x).const_mul (2^n))).div_const (2^n) using 1
  field_simp
private theorem rippleBound (n : ℕ) (x : ℝ) : ‖ripple n x‖ ≤ (1/2 : ℝ)^n := by
  rw [ripple,Real.norm_eq_abs,abs_div,abs_of_pos (by positivity : (0 : ℝ) < 2^n),div_pow,one_pow]
  exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (by positivity)

theorem exercise_11_2_4_a : TendstoUniformly ripple (fun _ => 0) atTop ∧ Dense nodes ∧
    ∀ x ∈ nodes, Tendsto (fun n => deriv (ripple n) x) atTop (𝓝 1) := by
  refine ⟨Metric.tendstoUniformly_iff.mpr fun ε he => ?_,p152_l04,fun x hx =>
    tendsto_const_nhds.congr' ?_⟩
  · filter_upwards [(tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2)
      (by norm_num)).eventually (gt_mem_nhds he)] with n hn x
    simpa using (rippleBound n x).trans_lt hn
  · filter_upwards [show ∀ᶠ n : ℕ in atTop, Real.cos (2^n*x) = 1 from hx] with n h
    rw [(rippleD n x).deriv,h]
abbrev VanishingRipples := exercise_11_2_4_a -- 152:3-6 Uniform decay with derivative limit one on a dense set.

theorem exercise_11_2_4_b :
    let u := fun n => ripple (n+1)
    ∃ f, TendstoUniformly («prefix» u) f atTop ∧ Continuous f ∧ Dense nodes ∧
      ∀ x ∈ nodes, ¬ ∃ l, Tendsto (fun n => deriv («prefix» u n) x) atTop (𝓝 l) := by
  intro u
  have t := tendstoUniformly_tsum_nat ((summable_nat_add_iff 1).mpr
    (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)))
    (f := u) (fun n => rippleBound (n+1))
  refine ⟨_,t,corollary_11_2_8 (F := «prefix» u) (fun n => by unfold «prefix» u ripple; fun_prop) t,
    p152_l04,?_⟩
  rintro x hx ⟨l,h⟩
  have q := (h.comp (tendsto_add_atTop_nat 1)).sub h
  have e (n : ℕ) : deriv («prefix» u (n+1)) x - deriv («prefix» u n) x = deriv (u n) x := by
    have w : «prefix» u (n+1) = «prefix» u n + u n := by funext; simp [«prefix»,Finset.sum_range_succ]
    rw [w,deriv_add (by unfold «prefix» u ripple; fun_prop) (rippleD _ _).differentiableAt,
      add_sub_cancel_left]
  have r := tendsto_nhds_unique (q.congr' (Eventually.of_forall e))
    ((exercise_11_2_4_a.2.2 x hx).comp (tendsto_add_atTop_nat 1))
  simp at r
abbrev DenseDerivativeDivergence := exercise_11_2_4_b -- 152:7-9 The sum starting at frequency two is continuous, but the «prefix» derivatives diverge on the dense set.

abbrev Jet (a b : ℝ) := C(Icc a b,ℂ) × C(Icc a b,ℂ)
def jetSize {a b : ℝ} (j : Jet a b) := ‖j.1‖+‖j.2‖
def isJet {a b : ℝ} (j : Jet a b) :=
  ∃ f : ℝ → ℂ, ∀ x : Icc a b, f x = j.1 x ∧ HasDerivWithinAt f (j.2 x) (Icc a b) x
theorem exercise_11_2_5 {a b : ℝ} (j k : Jet a b) (r : ℂ) :
    0 ≤ jetSize j ∧ (jetSize j = 0 ↔ j = 0) ∧ jetSize (r • j) = ‖r‖ * jetSize j ∧
    jetSize (j+k) ≤ jetSize j + jetSize k ∧
    (isJet j → isJet k → isJet (j+k) ∧ isJet (r • j)) := by
  unfold jetSize
  refine ⟨by positivity,?_,by simp [norm_smul,mul_add],?_,?_⟩
  · simp [add_eq_zero_iff_of_nonneg (norm_nonneg _) (norm_nonneg _),Prod.ext_iff]
  · simp only [Prod.fst_add,Prod.snd_add]
    linarith [norm_add_le j.1 k.1,norm_add_le j.2 k.2]
  rintro ⟨f,h⟩ ⟨g,p⟩
  exact ⟨⟨f+g,fun x => ⟨congrArg₂ (·+·) (h x).1 (p x).1,(h x).2.add (p x).2⟩⟩,
    ⟨fun t => r*f t,fun x => ⟨congrArg (r*·) (h x).1,(h x).2.const_mul r⟩⟩⟩
abbrev FirstJetNorm := @exercise_11_2_5 -- 152:10-12 The sum norm on value and derivative restricts to the linear graph of C¹ differentiation.

def band (n : ℕ) := 1/(n+1 : ℝ)
def stepBand (n : ℕ) (x : ℝ) := if x ∈ Ioo (band (n+1)) (band n) then band n else 0
private theorem falling : StrictAnti band := by
  intro i j e; unfold band
  exact one_div_lt_one_div_of_lt (by positivity) (by exact_mod_cast Nat.succ_lt_succ e)

theorem exercise_11_2_8 : (∃ f, TendstoUniformlyOn («prefix» stepBand) f atTop (Icc 0 1)) ∧
    ¬ Summable (fun n => ⨆ x : Icc (0 : ℝ) 1, |stepBand n x|) := by
  have nz (n : ℕ) : 0 < band n := by unfold band; positivity
  have disj {i j : ℕ} {x : ℝ} (h : stepBand i x ≠ 0) (k : stepBand j x ≠ 0) : i = j := by
    have a : x ∈ Ioo (band (i+1)) (band i) := by contrapose! h; simp [stepBand,h]
    have b : x ∈ Ioo (band (j+1)) (band j) := by contrapose! k; simp [stepBand,k]
    exact le_antisymm (not_lt.mp fun e => (a.2.trans_le (falling.antitone e)).not_ge b.1.le)
      (not_lt.mp fun e => (b.2.trans_le (falling.antitone e)).not_ge a.1.le)
  have B (n : ℕ) (x : ℝ) : |stepBand n x| ≤ band n := by
    unfold stepBand; split <;> simp [abs_of_pos (nz n),(nz n).le]
  constructor
  · suffices ∃ f, TendstoUniformly («prefix» stepBand) f atTop from
      this.imp fun _ h => h.tendstoUniformlyOn
    apply (proposition_11_2_3 _).2 inferInstance
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε he
    obtain ⟨N,t⟩ := (eventually_atTop.1
      (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds he)))
    refine ⟨N,fun n hn m hm x _ => ?_⟩
    by_cases h : ∃ i, stepBand i x ≠ 0
    · obtain ⟨i,hi⟩ := h
      have v (l : ℕ) : «prefix» stepBand l x = if i < l then stepBand i x else 0 := by
        unfold «prefix»
        split
        · rename_i e
          exact Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr e)
            fun j _ ne => by_contra fun hj => ne (disj hj hi)
        · rename_i e
          exact Finset.sum_eq_zero fun j hj => by_contra fun h =>
            e ((disj h hi) ▸ Finset.mem_range.mp hj)
      rw [v,v,Real.dist_eq]
      split_ifs with a b <;> simp only [sub_self,abs_zero,zero_sub,sub_zero,abs_neg]
      · exact he
      · exact (B i x).trans_lt (t i (by omega))
      · exact (B i x).trans_lt (t i (by omega))
      · exact he
    · push_neg at h; simpa [«prefix»,h] using he
  · have v (n : ℕ) : (⨆ x : Icc (0 : ℝ) 1, |stepBand n x|) = band n := by
      obtain ⟨t,l,r⟩ := exists_between (falling (Nat.lt_succ_self n))
      have y : t ∈ Icc (0 : ℝ) 1 := ⟨((nz _).trans l).le,
        r.le.trans ((falling.antitone (Nat.zero_le n)).trans (by norm_num [band]))⟩
      apply le_antisymm (ciSup_le fun x : Icc (0 : ℝ) 1 => B n x)
      simpa [stepBand,l,r,abs_of_pos (nz n)] using
        (le_ciSup (f := fun x : Icc (0 : ℝ) 1 => |stepBand n x|)
          ⟨band n,forall_mem_range.mpr fun x => B n x⟩ ⟨t,y⟩)
    simp_rw [v]
    intro h
    exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).mp (by simpa [band] using h))
abbrev DisjointHarmonicBands := exercise_11_2_8 -- 152:17-31 The disjoint open bands give uniform convergence but harmonic suprema.

theorem exercise_11_2_9 (u : ℕ → ℝ → ℝ) (f : ℝ → ℝ)
    (m : ∀ n, MonotoneOn (u n) (Icc 0 1))
    (t : ∀ x ∈ Icc (0 : ℝ) 1, Tendsto (fun n => «prefix» u n x) atTop (𝓝 (f x))) :
    TendstoUniformlyOn («prefix» u) f atTop (Icc 0 1) := by
  apply UniformCauchySeqOn.tendstoUniformlyOn_of_tendsto _ t
  rw [Metric.uniformCauchySeqOn_iff]
  intro ε he
  obtain ⟨N,a⟩ := Metric.cauchySeq_iff.mp (t 0 (left_mem_Icc.mpr zero_le_one)).cauchySeq ε he
  obtain ⟨M,b⟩ := Metric.cauchySeq_iff.mp (t 1 (right_mem_Icc.mpr zero_le_one)).cauchySeq ε he
  refine ⟨max N M,?_⟩
  intro i hi j hj x hx
  wlog e : j ≤ i generalizing i j
  · rw [dist_comm]; exact this j hj i hi (le_of_not_ge e)
  have l := a i (by omega) j (by omega)
  have r := b i (by omega) j (by omega)
  simp only [«prefix»,Real.dist_eq,← Finset.sum_Ico_eq_sub _ e,abs_lt] at l r ⊢
  exact ⟨l.1.trans_le (Finset.sum_le_sum fun n _ => m n (left_mem_Icc.mpr zero_le_one) hx hx.1),
    lt_of_le_of_lt (Finset.sum_le_sum fun n _ => m n hx (right_mem_Icc.mpr zero_le_one) hx.2) r.2⟩
abbrev MonotoneTermsEndpointTest := exercise_11_2_9 -- 152:32-35 Ordered tail sums range between their endpoint values, even for signed terms.

theorem exercise_11_2_10 (x : ℝ) (h : 0 < x) :
    HasSum (fun n : ℕ => Real.exp (-(n+1 : ℝ)*x)) (Real.exp (-x)*(1-Real.exp (-x))⁻¹) ∧
    DifferentiableAt ℝ (fun t => Real.exp (-t)*(1-Real.exp (-t))⁻¹) x := by
  have k : Real.exp (-x) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  refine ⟨?_,by fun_prop (disch := exact sub_ne_zero.mpr k.ne')⟩
  convert! (hasSum_geometric_of_lt_one (Real.exp_pos _).le k).mul_left (Real.exp (-x)) using 1
  funext n; rw [← Real.exp_nat_mul,← Real.exp_add]; ring_nf
abbrev ExponentialTail := exercise_11_2_10 -- 152:36-41 A geometric sum represents a differentiable function on the positive half-line.

end Lebl.BasicAnalysis2.Chapter11
