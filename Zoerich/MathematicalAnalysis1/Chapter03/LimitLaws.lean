import Zoerich.MathematicalAnalysis1.Chapter03.FunctionLimits
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

namespace Zoerich.MathematicalAnalysis1.Chapter03
noncomputable section
open Filter Topology Set
variable {X : Type*} {L : Filter X} {f g h : X → ℝ} {A B : ℝ}

-- 132:4-23 claim DeletedRefinement | Nonempty tests have a common refinement.
theorem p132_l4 [L.NeBot] {u v : Set X} (hu : u ∈ L) (hv : v ∈ L) :
    u.Nonempty ∧ ∃ w ∈ L, w ⊆ u ∩ v :=
  ⟨Filter.nonempty_of_mem hu,_,inter_mem hu hv,Subset.rfl⟩

-- 132:26-28 definition ConstantGerm | On the entire domain use the principal filter.
abbrev definition_3_2_4 (l : Filter X) (u : X → ℝ) (c : ℝ) := ∀ᶠ x in l, u x = c

-- 132:29-34 definition UltimateBounds | Strict two-sided, upper and lower estimates, local or principal.
def definition_3_2_5 (l : Filter X) (u : X → ℝ) : Prop × Prop × Prop :=
  ((∃ M, ∀ᶠ x in l, |u x| < M), (∃ M, ∀ᶠ x in l, u x < M), (∃ M, ∀ᶠ x in l, M < u x))

abbrev localBound (l : Filter X) (u : X → ℝ) := (definition_3_2_5 l u).1

-- 132:40-41 theorem LimitOfConstantGerm | Equality on one test set fixes the limit.
theorem theorem_3_2_1_a (k : definition_3_2_4 L f A) : Tendsto f L (𝓝 A) :=
  tendsto_const_nhds.congr' (k.mono fun _ h => h.symm)

-- 132:42-42 theorem ConvergenceBounds | A unit error gives a strict local bound.
theorem theorem_3_2_1_b (t : Tendsto f L (𝓝 A)) : localBound L f := by
  refine ⟨|A|+1,?_⟩
  filter_upwards [Metric.tendsto_nhds.mp t 1 one_pos] with x e
  rw [Real.dist_eq] at e
  linarith [abs_sub_abs_le_abs_sub (f x) A]

-- 132:43-133:46 theorem UniqueGermLimit | Disjoint neighborhoods cannot both contain the same eventual image.
theorem theorem_3_2_1_c [L.NeBot] (t : Tendsto f L (𝓝 A)) (s : Tendsto f L (𝓝 B)) :
    A = B := tendsto_nhds_unique t s

def mixedWave (x : ℝ) := Real.sin (1/x)+x*Real.cos (1/x)

-- 132:35-38 example MixedOscillationBounds | Near zero the two summands are bounded; at positive infinity cosine approaches one.
theorem example_3_2_7 : localBound (𝓝[≠] 0) mixedWave ∧
    ¬localBound (𝓟 ({0}ᶜ : Set ℝ)) mixedWave := by
  constructor
  · refine ⟨2,?_⟩
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0:ℝ) one_pos)] with x hx
    have h : |x| < 1 := by simpa [Metric.mem_ball,Real.dist_eq] using hx
    apply (abs_add_le _ _).trans_lt
    rw [abs_mul]
    linarith [Real.abs_sin_le_one (1/x),
      mul_le_of_le_one_right (abs_nonneg x) (Real.abs_cos_le_one (1/x))]
  rintro ⟨M,h⟩
  have u : Tendsto (fun x : ℝ => Real.cos (1/x)) atTop (𝓝 1) := by
    simpa [one_div,Function.comp_def] using Real.continuous_cos.continuousAt.tendsto.comp
      (tendsto_inv_atTop_zero : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0))
  obtain ⟨x,hx,p,r⟩ := ((u.eventually (eventually_gt_nhds (show (1:ℝ)/2 < 1 by norm_num))).and
    ((eventually_gt_atTop 0).and (eventually_gt_atTop (2*(M+1))))).exists
  have v := (eventually_principal.mp h) x (ne_of_gt p)
  unfold mixedWave at v
  nlinarith [(le_abs_self _).trans_lt v,Real.neg_one_le_sin (1/x),
    show 1/2 < Real.cos (1/x) from hx]

-- 132:39-39 example UnboundedIdentity | Local and global boundedness differ even for the identity.
theorem example_3_2_8 : localBound (𝓝[≠] (0:ℝ)) id ∧ ¬localBound (𝓟 (univ : Set ℝ)) id := by
  refine ⟨theorem_3_2_1_b (tendsto_id.mono_left nhdsWithin_le_nhds),?_⟩
  rintro ⟨M,h⟩
  exact (le_abs_self M).not_gt (eventually_principal.mp h M (mem_univ _))

-- 133:48-60 definition CommonDomainOperations | Pointwise formulas, with nonvanishing on the given domain for division.
theorem definition_3_2_6 {E : Set X} (hg : ∀ x ∈ E, g x ≠ 0) {x : X} (hx : x ∈ E) :
    (f+g) x = f x+g x ∧ (f*g) x = f x*g x ∧ (f/g) x = f x/g x ∧ g x ≠ 0 :=
  ⟨rfl,rfl,rfl,hg x hx⟩

-- 133:78-79 definition Infinitesimal | Vanishing along the chosen approach.
abbrev p133_l78 (l : Filter X) (u : X → ℝ) := Tendsto u l (𝓝 0)

-- 134:4-5 proposition VanishingSum | Sum of vanishing functions.
theorem proposition_3_2_2_a (u : p133_l78 L f) (v : p133_l78 L g) :
    p133_l78 L (f+g) := by simpa [p133_l78] using Tendsto.add u v

-- 134:8-10 proposition BoundedTimesVanishing | A strict eventual bound suffices without convergence of the other factor.
theorem proposition_3_2_2_c (u : p133_l78 L f) (v : localBound L g) :
    p133_l78 L (f*g) := by
  obtain ⟨M,hM⟩ := v
  exact u.zero_mul_isBoundedUnder_le ⟨M,show ∀ᶠ x in L, ‖g x‖ ≤ M from
    hM.mono fun x hx => by simpa [Real.norm_eq_abs] using hx.le⟩

-- 134:6-7 proposition VanishingProduct | Apply the bounded-factor case.
theorem proposition_3_2_2_b (u : p133_l78 L f) (v : p133_l78 L g) :
    p133_l78 L (f*g) := proposition_3_2_2_c u (theorem_3_2_1_b v)

-- 135:4-27 remark DeviationForm | The residual is uniquely obtained by subtracting the limit.
theorem remark_3_2_1 : Tendsto f L (𝓝 A) ↔
    ∃ u : X → ℝ, (∀ x, f x = A+u x) ∧ p133_l78 L u := by
  constructor
  · exact fun t => ⟨fun x => f x-A,fun x => by ring,by simpa [p133_l78] using t.sub_const A⟩
  rintro ⟨u,e,t⟩
  simpa [← e] using (show Tendsto (fun x => A+u x) L (𝓝 (A+0)) from tendsto_const_nhds.add t)

-- 133:61-64 theorem FunctionSumLimit | Sum errors add.
theorem theorem_3_2_2_a (t : Tendsto f L (𝓝 A)) (s : Tendsto g L (𝓝 B)) :
    Tendsto (f+g) L (𝓝 (A+B)) := by
  obtain ⟨u,r,p⟩ := remark_3_2_1.mp t
  obtain ⟨v,w,q⟩ := remark_3_2_1.mp s
  exact remark_3_2_1.mpr ⟨u+v,fun x => by simp only [Pi.add_apply,r,w]; ring,
    proposition_3_2_2_a p q⟩

-- 133:65-65 theorem FunctionProductLimit | Product error includes the cross term.
theorem theorem_3_2_2_b (t : Tendsto f L (𝓝 A)) (s : Tendsto g L (𝓝 B)) :
    Tendsto (f*g) L (𝓝 (A*B)) := by
  obtain ⟨u,r,p⟩ := remark_3_2_1.mp t
  obtain ⟨v,w,q⟩ := remark_3_2_1.mp s
  refine remark_3_2_1.mpr ⟨fun x => A*v x+B*u x+u x*v x,
    fun x => by simp only [Pi.mul_apply,r,w]; ring,?_⟩
  simpa [p133_l78] using ((q.const_mul A).add (p.const_mul B)).add (p.mul q)

-- 135:48-61 claim InverseDenominatorBound | A nonzero limiting denominator stays away from zero.
theorem p135_l48 (s : Tendsto g L (𝓝 B)) (b : B ≠ 0) :
    ∀ᶠ x in L, |B|/2 < |g x| ∧ |1/g x| < 2/|B| := by
  filter_upwards [s.abs.eventually (eventually_gt_nhds (half_lt_self (abs_pos.mpr b)))] with x h
  have k : |B|/2 < |g x| := h
  refine ⟨k,?_⟩
  rw [abs_div,abs_one,div_lt_div_iff₀ ((half_pos (abs_pos.mpr b)).trans k) (abs_pos.mpr b)]
  linarith

-- 135:62-80 counterexample QuotientErrorSign | At unit numerator and denominator limit, an upward denominator error decreases the ratio.
theorem p135_l62_obstruction : (1:ℝ)/2-1/1 ≠ 1/2*(1/1)*(1*0+1*1) := by norm_num

-- 135:62-80 correction QuotientError | Subtract the denominator contribution.
theorem p135_l62_corrected {u v : ℝ} (b : B ≠ 0) (k : B+v ≠ 0) :
    (A+u)/(B+v)-A/B = 1/(B+v)*(1/B)*(B*u-A*v) := by field_simp; ring

-- 133:66-68 theorem FunctionQuotientLimit | Retain the domain condition as well as the nonzero limiting value.
theorem theorem_3_2_2_c {E : Set X} (t : Tendsto f L (𝓝 A)) (s : Tendsto g L (𝓝 B))
    (b : B ≠ 0) (_d : ∀ x ∈ E, g x ≠ 0) : Tendsto (f/g) L (𝓝 (A/B)) := t.div s b

-- 133:69-75 claim ArithmeticBySequences | Pull back all three formulas to each admissible sequence.
theorem p133_l69 {u v : ℝ → ℝ} {a : ℝ} {E : Set ℝ} (ha : accum E a)
    (t : Tendsto u (approach E a) (𝓝 A)) (s : Tendsto v (approach E a) (𝓝 B)) :
    Tendsto (u+v) (approach E a) (𝓝 (A+B)) ∧ Tendsto (u*v) (approach E a) (𝓝 (A*B)) ∧
    (B ≠ 0 → Tendsto (u/v) (approach E a) (𝓝 (A/B))) := by
  have r := (proposition_3_2_1 ha).mp t
  have q := (proposition_3_2_1 ha).mp s
  exact ⟨(proposition_3_2_1 ha).mpr fun x d k => (r x d k).add (q x d k),
    (proposition_3_2_1 ha).mpr fun x d k => (r x d k).mul (q x d k),
    fun b => (proposition_3_2_1 ha).mpr fun x d k => (r x d k).div (q x d k) b⟩

-- 136:12-14 theorem EventualStrictComparison | A strict gap separates two germs.
theorem theorem_3_2_3_a (u : Tendsto f L (𝓝 A)) (v : Tendsto g L (𝓝 B)) (k : A < B) :
    ∀ᶠ x in L, f x < g x := u.eventually_lt v k

-- 136:15-17 theorem GermSqueeze | Only eventual order is needed.
theorem theorem_3_2_3_b (u : Tendsto f L (𝓝 A)) (v : Tendsto h L (𝓝 A))
    (r : f ≤ᶠ[L] g) (s : g ≤ᶠ[L] h) : Tendsto g L (𝓝 A) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' u v r s

-- 136:53-61 corollary LimitOrder | Strict and weak comparison against a function or constant give weak limit bounds.
theorem corollary_3_2_3 [L.NeBot] (u : Tendsto f L (𝓝 A)) (v : Tendsto g L (𝓝 B)) :
    ((∀ᶠ x in L, g x < f x) → B ≤ A) ∧ ((∀ᶠ x in L, g x ≤ f x) → B ≤ A) ∧
    ((∀ᶠ x in L, B < f x) → B ≤ A) ∧ ((∀ᶠ x in L, B ≤ f x) → B ≤ A) :=
  ⟨fun k => le_of_tendsto_of_tendsto v u (k.mono fun _ e => e.le),
    le_of_tendsto_of_tendsto v u,fun k => ge_of_tendsto u (k.mono fun _ e => e.le),
    ge_of_tendsto u⟩

open Real
-- 137:4-48 figure SectorComparison | The unit-circle point, projection and scaled arc give the three areas in increasing order.
theorem figure_3_1 {x : ℝ} (p : 0 < x) (q : x < π/2) :
    cos x ^ 2 + sin x ^ 2 = 1 ∧ cos x*(x*cos x)/2 < sin x/2 ∧ sin x/2 < x/2 := by
  have h := Real.lt_tan p q
  rw [tan_eq_sin_div_cos,lt_div_iff₀ (cos_pos_of_mem_Ioo ⟨by linarith,q⟩)] at h
  have c := cos_pos_of_mem_Ioo (show x ∈ Ioo (-(π/2)) (π/2) from ⟨by linarith,q⟩)
  exact ⟨cos_sq_add_sin_sq _,by nlinarith [mul_le_of_le_one_left
    (mul_pos p c).le (cos_le_one x)],by linarith [sin_lt p]⟩

-- 137:20-48 example SineRatioBounds | Extend the positive-angle sector bounds by parity.
theorem example_3_2_9_a {x : ℝ} (p : 0 < |x|) (q : |x| < π/2) :
    cos x ^ 2 < sin x/x ∧ sin x/x < 1 := by
  have r := (figure_3_1 p q).2
  have t : cos |x| ^ 2 < sin |x|/|x| ∧ sin |x|/|x| < 1 := by
    rw [lt_div_iff₀ p,div_lt_iff₀ p]; constructor <;> nlinarith [r.1,r.2]
  rcases le_total 0 x with k|k
  · simpa [abs_of_nonneg k] using t
  simpa [abs_of_nonpos k] using t

-- 137:49-138:8 example GlobalSineBound | Equality in the absolute sine bound occurs exactly at zero.
theorem example_3_2_9_b (x : ℝ) : |sin x| ≤ |x| ∧ (|sin x| = |x| ↔ x = 0) := by
  by_cases h : x = 0
  · simp [h]
  exact ⟨(abs_sin_lt_abs h).le,iff_of_false (abs_sin_lt_abs h).ne h⟩

-- 138:9-15 example SineAtZero | Squeeze the absolute value by the distance to zero.
theorem example_3_2_9_c : Tendsto sin (𝓝[≠] 0) (𝓝 0) := by
  exact Metric.tendsto_nhdsWithin_nhds.mpr fun ε e => ⟨ε,e,fun x _ h => by
    simpa [Real.dist_eq] using (example_3_2_9_b x).1.trans_lt
      (by simpa [Real.dist_eq] using h : |x| < ε)⟩

-- 137:5-138:28 example SineRatioLimit | Squeeze between one minus sine squared and one.
theorem example_3_2_9_d : Tendsto (fun x : ℝ => sin x/x) (𝓝[≠] 0) (𝓝 1) := by
  have h : ∀ᶠ x : ℝ in 𝓝[≠] 0, 1-sin x^2 ≤ sin x/x ∧ sin x/x ≤ 1 := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (Metric.ball_mem_nhds (0:ℝ) (half_pos pi_pos))] with x hx d
    have r := example_3_2_9_a (abs_pos.mpr (show x ≠ 0 from hx))
      (by simpa [Metric.mem_ball,Real.dist_eq] using d)
    exact ⟨by linarith [r.1,sin_sq_add_cos_sq x],r.2.le⟩
  exact theorem_3_2_3_b (by simpa using (tendsto_const_nhds (x := (1:ℝ))).sub
    (example_3_2_9_c.pow 2)) tendsto_const_nhds (h.mono fun _ e => e.1) (h.mono fun _ e => e.2)

abbrev DeletedRefinement := @p132_l4
abbrev ConstantGerm := @definition_3_2_4
abbrev UltimateBounds := @definition_3_2_5
abbrev LimitOfConstantGerm := @theorem_3_2_1_a
abbrev ConvergenceBounds := @theorem_3_2_1_b
abbrev UniqueGermLimit := @theorem_3_2_1_c
abbrev MixedOscillationBounds := @example_3_2_7
abbrev UnboundedIdentity := @example_3_2_8
abbrev CommonDomainOperations := @definition_3_2_6
abbrev Infinitesimal := @p133_l78
abbrev VanishingSum := @proposition_3_2_2_a
abbrev BoundedTimesVanishing := @proposition_3_2_2_c
abbrev VanishingProduct := @proposition_3_2_2_b
abbrev DeviationForm := @remark_3_2_1
abbrev FunctionSumLimit := @theorem_3_2_2_a
abbrev FunctionProductLimit := @theorem_3_2_2_b
abbrev InverseDenominatorBound := @p135_l48
abbrev QuotientErrorSign := @p135_l62_obstruction
abbrev QuotientError := @p135_l62_corrected
abbrev FunctionQuotientLimit := @theorem_3_2_2_c
abbrev ArithmeticBySequences := @p133_l69
abbrev EventualStrictComparison := @theorem_3_2_3_a
abbrev GermSqueeze := @theorem_3_2_3_b
abbrev LimitOrder := @corollary_3_2_3
abbrev SectorComparison := @figure_3_1
abbrev SineRatioBounds := @example_3_2_9_a
abbrev GlobalSineBound := @example_3_2_9_b
abbrev SineAtZero := @example_3_2_9_c
abbrev SineRatioLimit := @example_3_2_9_d

end
end Zoerich.MathematicalAnalysis1.Chapter03
