import Lebl.BasicAnalysis2.Chapter11.Ascoli
import Lebl.BasicAnalysis2.Chapter11.Exponential

noncomputable section
namespace Lebl.BasicAnalysis2.Chapter11
open Filter Set Metric
open scoped Topology Real

private theorem obstruction {X : Type*} [MetricSpace X] [CompactSpace X] (F : ℕ → C(X,ℝ))
    (a : X) (p : ℕ → X) (l : Tendsto p atTop (𝓝 a))
    (b : ∀ᶠ n in atTop, (1:ℝ)/2 ≤ dist (F n (p n)) (F n a)) (s : ℕ → ℕ) (hs : StrictMono s) :
    ¬ UniformEquicontinuous (fun n => F (s n)) ∧
      ¬ ∃ g, TendstoUniformly (fun n => F (s n)) g atTop := by
  have k : ¬ UniformEquicontinuous (fun n => F (s n)) := by
    intro h
    obtain ⟨δ,d,w⟩ := Metric.uniformEquicontinuous_iff.mp h (1/2) (by norm_num)
    obtain ⟨n,hn,u⟩ := (hs.tendsto_atTop.eventually (b.and (l.eventually (ball_mem_nhds _ d)))).exists
    exact hn.not_gt (w _ _ u n)
  exact ⟨k,fun ⟨_,t⟩ => k (proposition_11_6_7 (F := F ∘ s) t)⟩

abbrev Segment := Icc (0:ℝ) 1
def powers (n : ℕ) : C(Segment,ℝ) := ⟨fun x => x.val^n,by fun_prop⟩
theorem example_11_6_3 : CommonBound (fun n => powers n) ∧
    (∀ x : Segment, Tendsto (fun n => powers n x) atTop (𝓝 (if x.val = 1 then 1 else 0))) ∧
    (∀ s : ℕ → ℕ, StrictMono s → ¬ ∃ g, TendstoUniformly (fun n => powers (s n)) g atTop) ∧
    ¬ Continuous (fun x : Segment => if x.val = 1 then (1 : ℝ) else 0) := by
  let g := fun x : Segment => if x.val = 1 then (1 : ℝ) else 0
  have t (x : Segment) : Tendsto (fun n => powers n x) atTop (𝓝 (g x)) := by
    by_cases h : x.val = 1
    · simp only [powers,g,h,ite_true,one_pow,ContinuousMap.coe_mk] <;> simp
    simpa only [powers,g,if_neg h,ContinuousMap.coe_mk] using tendsto_pow_atTop_nhds_zero_of_lt_one x.property.1 (lt_of_le_of_ne x.property.2 h)
  have k : ¬ Continuous g := by
    let y (n : ℕ) : Segment := ⟨1-1/(n+1:ℝ),by
      constructor
      · exact sub_nonneg.mpr (div_le_self zero_le_one (by simp))
      · exact sub_le_self _ (by positivity)⟩
    have l : Tendsto y atTop (𝓝 (⟨1,by simp⟩ : Segment)) :=
      tendsto_subtype_rng.mpr (by simpa [y] using
        (tendsto_const_nhds (x := (1:ℝ))).sub tendsto_one_div_add_atTop_nhds_zero_nat)
    have e (n) : g (y n) = 0 := if_neg (sub_lt_self _ (by positivity : 0 < 1/(n+1:ℝ))).ne
    intro c
    have v := tendsto_nhds_unique ((c.tendsto _).comp l)
      (show Tendsto (g ∘ y) atTop (𝓝 0) by simp [Function.comp_def,e])
    simp [g] at v
  refine ⟨⟨1,fun n x => by simpa [powers,abs_of_nonneg x.property.1] using pow_le_one₀ x.property.1 x.property.2 (n := n)⟩,t,?_,k⟩
  rintro s hs ⟨h,u⟩
  have e : h = g := funext fun x => tendsto_nhds_unique (u.tendsto_at x) ((t x).comp hs.tendsto_atTop)
  exact k (e ▸ u.continuous (Eventually.of_forall fun n => (powers (s n)).continuous).frequently)
abbrev PowersLoseCompactness := example_11_6_3 -- 172:36-38 Pointwise powers approach a discontinuous endpoint indicator, excluding every uniform subsequence.

theorem p175_l96 : ¬ IsCompact (closedBall (0 : C(Segment,ℝ)) 1) ∧
    ¬ UniformEquicontinuous (fun i : closedBall (0 : C(Segment,ℝ)) 1 => (i.val : Segment → ℝ)) := by
  have k : ¬ IsCompact (closedBall (0 : C(Segment,ℝ)) 1) := by
    intro h
    obtain ⟨g,_,s,hs,t⟩ := h.tendsto_subseq (x := powers) fun n => by
      rw [mem_closedBall,dist_zero_right,ContinuousMap.norm_le _ zero_le_one]
      intro x; simp [powers,abs_of_nonneg x.property.1,pow_le_one₀ x.property.1 x.property.2]
    exact example_11_6_3.2.2.1 s hs ⟨g,ContinuousMap.tendsto_iff_tendstoUniformly.mp t⟩
  exact ⟨k,fun h => k (corollary_11_6_10 _ isClosed_closedBall isBounded_closedBall h)⟩
abbrev NoCompactUnitBall := p175_l96 -- 175:95-97 A closed sup ball need not be compact or equicontinuous.

theorem p175_l97 : ¬ IsCompact (closedBall (0 : C(Segment,ℂ)) 1) ∧
    ¬ UniformEquicontinuous (fun i : closedBall (0 : C(Segment,ℂ)) 1 => (i.val : Segment → ℂ)) := by
  let u (n : ℕ) : C(Segment,ℂ) := ⟨fun t => powers n t,Complex.continuous_ofReal.comp (powers n).continuous⟩
  have k : ¬ IsCompact (closedBall (0 : C(Segment,ℂ)) 1) := by
    intro c
    obtain ⟨g,_,s,hs,t⟩ := c.tendsto_subseq (x := u) fun n => by
      rw [mem_closedBall,dist_zero_right,ContinuousMap.norm_le _ zero_le_one]
      intro x
      simp [u,powers,abs_of_nonneg x.property.1,pow_le_one₀ x.property.1 x.property.2]
    have j := Complex.uniformContinuous_re.comp_tendstoUniformly
      (ContinuousMap.tendsto_iff_tendstoUniformly.mp t)
    apply example_11_6_3.2.2.1 s hs
    exact ⟨fun x => (g x).re,by simpa [u,Function.comp_def] using j⟩
  exact ⟨k,fun h => k (corollary_11_6_10 _ isClosed_closedBall isBounded_closedBall h)⟩
abbrev ComplexBallNotCompact := p175_l97 -- 175:96-97 Real parts would convert any uniform subsequence of complexified powers to a forbidden real one.

def crest (n : ℕ) (x : ℝ) := (n:ℝ)^3*x/(1+(n:ℝ)^4*x^2)
theorem example_11_6_4 : (∀ x ∈ Icc (0:ℝ) 1, Tendsto (fun n => crest n x) atTop (𝓝 0)) ∧
    (∀ n : ℕ, 0 < n → IsGreatest ((fun x => |crest n x|) '' Icc 0 1) ((n:ℝ)/2)) ∧
    Tendsto (fun n : ℕ => (n:ℝ)/2) atTop atTop := by
  refine ⟨fun x hx => ?_,fun n hn => ?_,tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num)⟩
  · rcases hx.1.eq_or_lt with rfl|h
    · simp [crest]
    have t : Tendsto (fun n : ℕ => ((n:ℝ)*x)⁻¹) atTop (𝓝 0) :=
      (tendsto_natCast_atTop_atTop.atTop_mul_const h).inv_tendsto_atTop
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds t
    · exact Eventually.of_forall fun n => by unfold crest; positivity
    filter_upwards [eventually_gt_atTop 0] with n hn
    unfold crest; field_simp; nlinarith
  have k : (1:ℝ) ≤ n := by exact_mod_cast hn
  constructor
  · refine ⟨1/(n:ℝ)^2,⟨by positivity,div_le_self zero_le_one (by nlinarith)⟩,?_⟩
    unfold crest; dsimp only; rw [abs_of_nonneg (by positivity)]; field_simp; ring
  rintro _ ⟨x,⟨h,_⟩,rfl⟩
  unfold crest; dsimp only; rw [abs_of_nonneg (by positivity)]; field_simp
  nlinarith [mul_nonneg (by positivity : 0 ≤ (n:ℝ)) (sq_nonneg ((n:ℝ)^2*x-1))]
abbrev GrowingCrests := example_11_6_4 -- 172:39-55 Pointwise decay with a moving maximum of height n/2.

abbrev SymSegment := Icc (-1:ℝ) 1
def pinch (n : ℕ) : C(SymSegment,ℝ) :=
  ⟨fun x => n*x.val/(1+(n*x.val)^2),by fun_prop (disch := first | intro x; positivity | positivity)⟩
theorem exercise_11_6_1 : CommonBound (fun n => pinch n) ∧
    (∀ x, Tendsto (fun n => pinch n x) atTop (𝓝 0)) ∧
    ¬ UniformEquicontinuous (fun i => pinch i) ∧
    ∀ s : ℕ → ℕ, StrictMono s → ¬ ∃ g, TendstoUniformly (fun n => pinch (s n)) g atTop := by
  let p (n : ℕ) : SymSegment := ⟨1/(n+1:ℝ),⟨by linarith [show 0 < 1/(n+1:ℝ) by positivity],
    div_le_self zero_le_one (by simp)⟩⟩
  let a : SymSegment := ⟨0,by norm_num⟩
  have b : ∀ᶠ n in atTop, (1:ℝ)/2 ≤ dist (pinch n (p n)) (pinch n a) + 1/4 := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have h : 1 ≤ (n : ℝ) := by exact_mod_cast hn
    rw [Real.dist_eq,abs_of_nonneg]
    · simp [pinch,p,a]
      field_simp; nlinarith
    simp [pinch,p,a]
    positivity
  have k (s : ℕ → ℕ) (hs : StrictMono s) : ¬ UniformEquicontinuous (fun n => pinch (s n)) := by
    intro e
    obtain ⟨δ,h,u⟩ := Metric.uniformEquicontinuous_iff.mp e (1/4) (by norm_num)
    have t : Tendsto p atTop (𝓝 a) := tendsto_subtype_rng.mpr tendsto_one_div_add_atTop_nhds_zero_nat
    obtain ⟨n,l,r⟩ := (hs.tendsto_atTop.eventually (b.and (t.eventually (ball_mem_nhds _ h)))).exists
    linarith [u _ _ r n]
  refine ⟨⟨1,fun n x => ?_⟩,fun x => ?_,k id strictMono_id,fun s hs ⟨_,t⟩ =>
    k s hs (proposition_11_6_7 (F := pinch ∘ s) t)⟩
  · simp only [pinch,ContinuousMap.coe_mk,Real.norm_eq_abs,abs_div,abs_of_pos (show 0 < 1+(n*x.val)^2 by positivity)]
    rw [div_le_iff₀ (by positivity),abs_le]; constructor <;> nlinarith [sq_nonneg (n*x.val-1),sq_nonneg (n*x.val+1)]
  by_cases z : x.val = 0
  · simp [pinch,z]
  have h := ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const (abs_pos.mpr z)).inv_tendsto_atTop
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ h
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp [pinch,abs_div,abs_mul,abs_of_pos (by positivity : 0 < 1+(n*x.val)^2)]
  field_simp; nlinarith [sq_abs x.val]
abbrev PinchingPeak := exercise_11_6_1 -- 176:71-75 The missing hypothesis is equicontinuity, even after extraction.

def drift (n : ℕ) (x : ℝ) := 1/((x-n)^2+1)
theorem exercise_11_6_2 : CommonBound drift ∧ UniformEquicontinuous drift ∧
    (∀ x, Tendsto (fun n => drift n x) atTop (𝓝 0)) ∧
    (∀ s : ℕ → ℕ, StrictMono s → ¬ ∃ g, TendstoUniformly (drift ∘ s) g atTop) ∧
    ¬ IsCompact (univ : Set ℝ) := by
  have t (x : ℝ) : Tendsto (fun n => drift n x) atTop (𝓝 0) := by
    have h := tendsto_atTop_add_const_right atTop (-x) (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa [drift,one_div,sub_eq_add_neg,← sq,show ∀ y : ℝ, (x + -y)^2 = (y + -x)^2 by intro; ring]
      using! (tendsto_atTop_add_const_right atTop 1 (h.atTop_mul_atTop₀ h)).inv_tendsto_atTop
  refine ⟨⟨1,fun n x => by
    rw [drift,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < 1/((x-n)^2+1))]
    exact div_le_self zero_le_one (by nlinarith [sq_nonneg (x-n)])⟩,?_,t,?_,
      fun c => not_compactSpace_iff.mpr (inferInstance : NoncompactSpace ℝ)
        (isCompact_univ_iff.mp c)⟩
  · refine (p173_l42 _).mpr fun ε he => ⟨ε/2,by positivity,?_⟩
    intro x y h n
    rw [Real.dist_eq] at h
    have k : |(y-n)+(x-n)| ≤ 2*(((x-n)^2+1)*((y-n)^2+1)) := by
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg ((x-n)*(y-n)),sq_nonneg (x-n+1),sq_nonneg (x-n-1),
        sq_nonneg (y-n+1),sq_nonneg (y-n-1)]
    rw [Real.norm_eq_abs,show drift n x-drift n y =
      -(x-y)*((y-n)+(x-n))/(((x-n)^2+1)*((y-n)^2+1)) by unfold drift; field_simp; ring,
      abs_div,abs_mul,abs_neg,abs_of_pos (by positivity : 0 < ((x-n)^2+1)*((y-n)^2+1)),
      div_lt_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_left k (abs_nonneg _)).trans_lt
      (by nlinarith [mul_lt_mul_of_pos_right h (by positivity : 0 < ((x-n)^2+1)*((y-n)^2+1))])
  rintro s hs ⟨g,h⟩
  have z (x) : g x = 0 := tendsto_nhds_unique (h.tendsto_at x) ((t x).comp hs.tendsto_atTop)
  obtain ⟨n,b⟩ := (Metric.tendstoUniformly_iff.mp h 1 zero_lt_one).exists
  simpa [z,drift] using b (s n)
abbrev TranslatingPeak := exercise_11_6_2 -- 176:76-80 The common modulus survives translation but the real domain is not compact.

theorem exercise_11_6_8 (F : ℕ → ℝ → ℝ) (e : UniformEquicontinuous F) (b : CommonBound F)
    (h : ∀ n, Function.Periodic (F n) (2*π)) :
    ∃ g, ∃ s : ℕ → ℕ, StrictMono s ∧ TendstoUniformly (F ∘ s) g atTop := by
  let D := Icc (0:ℝ) (2*π)
  let K (n) : C(D,ℝ) := ⟨fun x => F n x, (e.uniformContinuous n).continuous.comp continuous_subtype_val⟩
  obtain ⟨M,k⟩ := b
  have q : UniformEquicontinuous (fun i => K i) := by
    refine Metric.uniformEquicontinuous_iff.mpr fun ε he => ?_
    obtain ⟨δ,d,w⟩ := Metric.uniformEquicontinuous_iff.mp e ε he
    exact ⟨δ,d,fun x y r => w x y r⟩
  obtain ⟨g,s,hs,u⟩ := (theorem_11_6_9 K (fun x => ⟨M,fun n => k n x⟩) q).2
  have a (x : ℝ) : ∃ y : D, ∀ n, F n x = F n y := by
    obtain ⟨j,w,_⟩ := existsUnique_add_zsmul_mem_Ico (by positivity : 0 < 2*π) x 0
    exact ⟨⟨_,⟨w.1,by simpa using w.2.le⟩⟩,fun n => ((h n).zsmul j x).symm⟩
  choose r hr using a
  refine ⟨g ∘ r,s,hs,Metric.tendstoUniformly_iff.mpr fun ε he => ?_⟩
  filter_upwards [Metric.tendstoUniformly_iff.mp u ε he] with n hn x
  simp only [Function.comp_apply]; rw [hr x]; exact hn (r x)
abbrev OnePeriodExtraction := exercise_11_6_8 -- 177:51-53 Extract on a fundamental interval and use the same period representative for every term.

end Lebl.BasicAnalysis2.Chapter11
