import Rudin.PrinciplesOfMathematicalAnalysis.Chapter07.Continuity
import Rudin.PrinciplesOfMathematicalAnalysis.Chapter06.UnitStep

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter07
open Filter Topology Set
noncomputable section
variable {X Y : Type*} {s : Set X} {a b x : ℝ}

open Real Chapter06

theorem exercise_7_7 :
    TendstoUniformly (fun (n : ℕ) (x : ℝ) => x/(1+n*x^2)) (fun _ => 0) atTop ∧
    (∀ n : ℕ, ∀ x : ℝ, HasDerivAt (fun t : ℝ => t/(1+n*t^2))
      ((1-n*x^2)/(1+n*x^2)^2) x) ∧
    (∀ x : ℝ, Tendsto (fun n : ℕ => (1-n*x^2)/(1+n*x^2)^2) atTop (𝓝 0) ↔ x ≠ 0) ∧
    ∀ x : ℝ, HasDerivAt (fun _ => (0:ℝ)) 0 x := by
  refine ⟨Metric.tendstoUniformly_iff.mpr ?_,?_,?_,fun x => hasDerivAt_const x _⟩
  · intro ε he
    have T := tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
    filter_upwards [T.eventually (eventually_gt_atTop (1/ε))] with n hn x
    change 1/ε < √(n:ℝ) at hn
    have p := (by positivity : 0 < 1/ε).trans hn
    rw [dist_zero_left,Real.norm_eq_abs,abs_div,abs_of_pos (by positivity : 0 < 1+n*x^2)]
    apply lt_of_le_of_lt _ ((div_lt_iff₀ p).mpr (by linarith [(div_lt_iff₀ he).mp hn]) :
      1/√(n:ℝ) < ε)
    rw [div_le_div_iff₀ (by positivity) p]
    have R := sq_nonneg (√(n:ℝ)*|x|-1)
    nlinarith [show (√(n:ℝ)*|x|)^2 = n*x^2 by rw [mul_pow,sq_sqrt (by positivity),sq_abs],
      mul_nonneg p.le (abs_nonneg x)]
  · intro n x
    convert! (hasDerivAt_id' x).div ((((hasDerivAt_id' x).pow 2).const_mul (n:ℝ)).const_add 1)
      (by simp only [Pi.pow_apply]; positivity) using 1
    simp only [Pi.pow_apply]; ring
  intro x
  constructor
  · rintro h rfl; simp at h
  intro h
  have T : Tendsto (fun n : ℕ => 1+n*x^2) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_left zero_le_one)
      (tendsto_natCast_atTop_atTop.atTop_mul_const (sq_pos_of_ne_zero h))
  apply squeeze_zero_norm' _ (tendsto_const_nhds.div_atTop T (a := (1:ℝ)))
  filter_upwards with n
  rw [Real.norm_eq_abs,abs_div,abs_of_pos (by positivity : 0 < (1+n*x^2)^2)]
  field_simp
  exact abs_le.mpr (by constructor <;> nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sq_nonneg x)])
noncomputable abbrev RationalDerivatives := @exercise_7_7

theorem helper_series_continuous [TopologicalSpace X] [NormedAddCommGroup Y] [CompleteSpace Y]
    {u : ℕ → X → Y} {f : X → Y} {z : X}
    (H : UniformSeries u f univ) (C : ∀ n, ContinuousAt (u n) z) : ContinuousAt f z := by
  let v := fun n x => ∑ i ∈ Finset.range n, u i x
  have K (n) : ContinuousAt (v n) z := tendsto_finsetSum _ (fun i _ => (C i).tendsto)
  obtain ⟨y,T,L⟩ := theorem_7_11 (l := 𝓝 z) (A := fun n => v n z)
    univ_mem H (fun n => K n)
  rwa [tendsto_nhds_unique T (definition_7_7_pointwise H z (mem_univ z))] at L
noncomputable abbrev SeriesContinuityAtRegularPoint := @helper_series_continuous

theorem exercise_7_8 (r : ℕ → ℝ) {c : ℕ → ℝ} (H : Summable (fun n => |c n|)) :
    let u := fun n x => c n*UnitStep (x-r n)
    UniformSeries u (fun x => ∑' n, u n x) univ ∧
    ∀ x ∉ range r, ContinuousAt (fun t => ∑' n, u n t) x := by
  intro u
  have T := theorem_7_10 (u := u) (s := univ) H (by
    intro n x _
    unfold u UnitStep definition_6_14
    split <;> simp)
  refine ⟨T,fun x hx => helper_series_continuous T fun n => ?_⟩
  rcases lt_or_gt_of_ne (show x ≠ r n from fun h => hx ⟨n,h.symm⟩) with p|p
  · apply (continuousAt_const (y := (0:ℝ))).congr
    filter_upwards [gt_mem_nhds p] with t ht
    simp [u,UnitStep,definition_6_14,ht.le,ht.not_ge]
  apply (continuousAt_const (y := c n)).congr
  filter_upwards [lt_mem_nhds p] with t ht
  simp [u,UnitStep,definition_6_14,ht.not_ge,ht]
noncomputable abbrev JumpSeries := @exercise_7_8

theorem exercise_7_9 [MetricSpace X] [MetricSpace Y] {u : ℕ → X → Y} {f : X → Y}
    (C : ∀ n, ContinuousOn (u n) s) (T : TendstoUniformlyOn u f atTop s)
    {z : X} (h : z ∈ s) {v : ℕ → X} (V : ∀ n, v n ∈ s) (L : Tendsto v atTop (𝓝 z)) :
    Tendsto (fun n => u n (v n)) atTop (𝓝 (f z)) :=
  T.tendsto_comp (theorem_7_12 C T z h) (tendsto_nhdsWithin_iff.mpr ⟨L,Eventually.of_forall V⟩)
noncomputable abbrev MovingArguments := @exercise_7_9

theorem exercise_7_9_converse :
    ∃ u : ℕ → ℕ → ℝ, (∀ n, Continuous (u n)) ∧
      (∀ x (v : ℕ → ℕ), Tendsto v atTop (𝓝 x) → Tendsto (fun n => u n (v n)) atTop (𝓝 0)) ∧
      ¬TendstoUniformly u (fun _ => 0) atTop := by
  refine ⟨fun n x => if x = n then 1 else 0,fun _ => continuous_of_discreteTopology,?_,?_⟩
  · intro x v V
    apply tendsto_const_nhds.congr'
    filter_upwards [V.eventually (show ∀ᶠ t in 𝓝 x, t = x by simp [nhds_discrete]),eventually_gt_atTop x] with n h hn
    simp [h,hn.ne]
  intro T
  obtain ⟨n,H⟩ := (Metric.tendstoUniformly_iff.mp T 1 zero_lt_one).exists
  simpa using H n
noncomputable abbrev MovingArgumentsConverseFails := @exercise_7_9_converse

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter07
