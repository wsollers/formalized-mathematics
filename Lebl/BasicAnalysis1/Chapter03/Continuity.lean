import Lebl.BasicAnalysis1.Chapter03.LimitExercises
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Algebra.Polynomial

noncomputable section
namespace Lebl.BasicAnalysis1.Chapter03
open Set Filter Real
open scoped Topology
variable {S A B : Set ℝ} {c : ℝ} {f g : ℝ → ℝ}

theorem definition_3_2_1 (_ : c ∈ S) : ContinuousWithinAt f S c ↔
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ ⦃x⦄, x ∈ S → |x-c| < δ → |f x-f c| < ε := by
  simp only [Metric.continuousWithinAt_iff, Real.dist_eq]
abbrev RelativeContinuity := @definition_3_2_1
abbrev p122_l21 (f : ℝ → ℝ) (S : Set ℝ) := ContinuousOn f S
abbrev ContinuousThroughout := p122_l21
def p122_l30 (f : ℝ → ℝ) (S A : Set ℝ) := ∀ c ∈ A, ContinuousWithinAt f S c
abbrev AmbientOn := p122_l30

theorem punctContinuous : ContinuousWithinAt f S c ↔ Limit S f c (f c) :=
  ⟨fun h => h.mono diff_subset,fun h => fillCenter h fun _ => rfl⟩
theorem proposition_3_2_2 (_ : c ∈ S) :
    (¬Cluster S c → ContinuousWithinAt f S c) ∧
    (Cluster S c → (ContinuousWithinAt f S c ↔ Limit S f c (f c))) ∧
    (ContinuousWithinAt f S c ↔ ∀ u : ℕ → ℝ, (∀ n, u n ∈ S) →
      Tendsto u atTop (𝓝 c) → Tendsto (f ∘ u) atTop (𝓝 (f c))) :=
  ⟨fun h => punctContinuous.mpr (exercise_3_1_15 h _ _),fun _ => punctContinuous,withinSeq⟩
abbrev ThreeContinuityTests := @proposition_3_2_2
theorem example_3_2_3 : ContinuousOn (fun x : ℝ => 1/x) (Ioi 0) :=
  continuousOn_const.div continuousOn_id fun x h => (show 0 < x from h).ne'
abbrev PositiveReciprocal := example_3_2_3
theorem p123_l118 : Continuous (fun x : ℝ => x^2) := continuous_id.pow 2
abbrev ContinuousSquare := p123_l118
theorem proposition_3_2_4 (p : Polynomial ℝ) : Continuous (fun x => p.eval x) := p.continuous
abbrev ContinuousPolynomial := proposition_3_2_4
theorem proposition_3_2_5 (m : c ∈ S) (u : ContinuousWithinAt f S c)
    (v : ContinuousWithinAt g S c) :
    ContinuousWithinAt (f+g) S c ∧ ContinuousWithinAt (f-g) S c ∧ ContinuousWithinAt (f*g) S c ∧
    ((∀ x ∈ S, g x ≠ 0) → ContinuousWithinAt (f/g) S c) :=
  ⟨u.add v,u.sub v,u.mul v,fun h => u.div v (h c m)⟩
abbrev ContinuousArithmetic := @proposition_3_2_5
theorem example_3_2_6 : Continuous sin ∧ Continuous cos ∧
    ∀ x y : ℝ, |sin x| ≤ |x| ∧ |sin x| ≤ 1 ∧ |cos x| ≤ 1 ∧
      |sin x-sin y| ≤ |x-y| ∧ |cos x-cos y| ≤ |x-y| :=
  ⟨continuous_sin,continuous_cos,fun x y => ⟨abs_sin_le_abs,abs_sin_le_one x,abs_cos_le_one x,
    abs_sin_sub_sin_le x y,abs_cos_sub_cos_le x y⟩⟩
abbrev TrigonometricEstimates := example_3_2_6
theorem p124_l65 (x c : ℝ) :
    sin x - sin c = 2 * sin ((x-c)/2) * cos ((x+c)/2) ∧
    cos x - cos c = -2 * sin ((x-c)/2) * sin ((x+c)/2) :=
  ⟨sin_sub_sin x c,by rw [cos_sub_cos]; ring⟩
abbrev TrigonometricDifferenceProducts := p124_l65
theorem p125_l07 (m : MapsTo g A B) (v : ContinuousOn g A) (u : ContinuousOn f B) :
    ContinuousOn (f ∘ g) A := u.comp v m
abbrev ComposeThroughout := @p125_l07
theorem proposition_3_2_7 (_ : c ∈ A) (m : MapsTo g A B) (v : ContinuousWithinAt g A c)
    (u : ContinuousWithinAt f B (g c)) : ContinuousWithinAt (f ∘ g) A c := u.comp v m
abbrev ContinuousComposition := @proposition_3_2_7
theorem example_3_2_8 : ContinuousOn (fun x => (wave x)^2) (Ioi 0) ∧
    (fun x : ℝ => 1/x) '' Ioi 0 = Ioi 0 ∧ range sin = Icc (-1) 1 := by
  refine ⟨(continuous_sin.comp_continuousOn example_3_2_3).pow 2,?_,range_sin⟩
  ext x
  constructor
  · rintro ⟨y,h,rfl⟩; exact mem_Ioi.mpr (one_div_pos.mpr (mem_Ioi.mp h))
  · intro h; exact ⟨1/x,mem_Ioi.mpr (one_div_pos.mpr (mem_Ioi.mp h)),by simp⟩
abbrev SquaredReciprocalSine := example_3_2_8
theorem p125_l26 : sin '' Ioi 0 = Icc (-1) 1 := by
  rw [← range_sin]
  refine Subset.antisymm (image_subset_range _ _) ?_
  rintro _ ⟨x,rfl⟩
  obtain ⟨n,h⟩ := ((angleTop x).eventually (eventually_gt_atTop 0)).exists
  exact ⟨_,h,sin_add_nat_mul_two_pi x n⟩
abbrev SineRangeOnPositiveInputs := p125_l26
def p125_l30 (f : ℝ → ℝ) (S : Set ℝ) (c : ℝ) := ¬ContinuousWithinAt f S c
abbrev Discontinuous := p125_l30
theorem proposition_3_2_9 (hc : c ∈ S) {u : ℕ → ℝ} (m : ∀ i, u i ∈ S)
    (t : Tendsto u atTop (𝓝 c)) (bad : ¬Tendsto (f ∘ u) atTop (𝓝 (f c))) :
    Discontinuous f S c := fun h => bad ((proposition_3_2_2 hc).2.2.mp h u m t)
abbrev BadSequentialWitness := @proposition_3_2_9
theorem p125_l42 (v : ℕ → ℝ) (a : ℝ) : ¬Tendsto v atTop (𝓝 a) ↔
    (¬∃ b, Tendsto v atTop (𝓝 b)) ∨ ∃ b, Tendsto v atTop (𝓝 b) ∧ b ≠ a := by
  constructor
  · intro h
    by_cases t : ∃ b, Tendsto v atTop (𝓝 b)
    · obtain ⟨b,u⟩ := t; exact Or.inr ⟨b,u,by rintro rfl; contradiction⟩
    exact Or.inl t
  · rintro (h|⟨b,u,e⟩) t
    · exact h ⟨a,t⟩
    exact e (tendsto_nhds_unique u t)
abbrev WrongOrAbsentLimit := p125_l42

def signStep (x : ℝ) : ℝ := if x < 0 then -1 else 1
theorem stepDiverges : Diverges univ signStep 0 := by
  rintro ⟨l,h⟩
  refine p119_l67.2.2 ⟨(1-l)/2,((tendsto_const_nhds.sub h).div_const 2).congr'
    (Eventually.of_forall fun x => ?_)⟩
  simp only [signStep,jump]; split <;> norm_num
theorem example_3_2_10 : ¬ContinuousAt signStep 0 ∧ signStep 0 = 1 ∧
    (∀ n, signStep (-Chapter02.reciprocal n) = -1 ∧ signStep (Chapter02.reciprocal n) = 1) ∧
    let u := fun n => Chapter02.swing n * Chapter02.reciprocal n
    Tendsto u atTop (𝓝 0) ∧ signStep ∘ u = Chapter02.swing ∧ ¬Chapter02.conv (signStep ∘ u) := by
  have a (n) := one_div_pos.mpr (Chapter02.idxPos n)
  have w : signStep ∘ (fun n => Chapter02.swing n * Chapter02.reciprocal n) = Chapter02.swing := by
    funext n
    have b := a n
    change 0 < Chapter02.reciprocal n at b
    have m : Chapter02.swing n ∈ ({-1,1} : Set ℝ) := (Chapter02.p051_l29 0).1 ▸ mem_range_self n
    rcases m with e|e
    · rw [Function.comp_apply,show Chapter02.swing n = -1 from e]; simp [signStep,b, (Chapter02.idxPos n).not_ge]
    · rw [Function.comp_apply,show Chapter02.swing n = 1 from e]; simp [signStep,b.not_gt,(Chapter02.idxPos n).not_gt]
  refine ⟨fun h => stepDiverges ⟨_,h.continuousWithinAt⟩,by simp [signStep],
    fun n => ⟨if_pos (neg_lt_zero.mpr (a n)),if_neg (a n).not_gt⟩,?_,w,by rw [w]; exact Chapter02.example_2_1_5⟩
  refine Metric.tendsto_nhds.mpr fun ε e =>
    (Metric.tendsto_nhds.mp Chapter02.example_2_1_4 ε e).mono fun n hn => ?_
  simpa [Real.dist_eq,abs_mul] using hn
abbrev JumpSequenceTraces := example_3_2_10

open Classical in
def dirichlet (x : ℝ) := if x ∈ rationals then (1 : ℝ) else 0
theorem p126_l21_corrected (c : ℝ) :
    ∃ u : ℕ → ℝ, (∀ n, Irrational (u n)) ∧ Tendsto u atTop (𝓝 c) := by
  apply (mem_closure_iff_seq_limit (s := {x | Irrational x})).mp
  refine Metric.mem_closure_iff.mpr fun ε e => ?_
  obtain ⟨x,hx,u,v⟩ := exists_irrational_btwn (lt_add_of_pos_right c e)
  exact ⟨x,hx,by rw [Real.dist_eq,abs_lt]; constructor <;> linarith⟩
abbrev IrrationalApproximation := p126_l21_corrected
theorem p126_l24_corrected (c : ℝ) :
    ∃ u : ℕ → ℝ, (∀ n, u n ∈ rationals) ∧ Tendsto u atTop (𝓝 c) := by
  obtain ⟨u,m,t⟩ := proposition_3_1_2.mp (p113_l21 c)
  exact ⟨u,fun n => (m n).1,t⟩
abbrev RationalApproximation := p126_l24_corrected
theorem outsideApprox (h : 1 < c) : ¬∃ u : ℕ → ℝ, (∀ n, u n ∈ Ioo 0 1) ∧
    Tendsto u atTop (𝓝 c) := by
  rintro ⟨u,m,t⟩
  exact h.not_ge (le_of_tendsto t (Eventually.of_forall fun n => (m n).2.le))
theorem p126_l21_counterexample : (2 : ℝ) ∈ rationals ∧
    ¬∃ u : ℕ → ℝ, (∀ n, u n ∈ Ioo 0 1 ∧ Irrational (u n)) ∧ Tendsto u atTop (𝓝 2) :=
  ⟨⟨2,by norm_num⟩,fun ⟨u,m,t⟩ => outsideApprox (by norm_num : (1:ℝ)<2) ⟨u,fun i => (m i).1,t⟩⟩
abbrev RationalCenterOutOfRange := p126_l21_counterexample
theorem p126_l24_counterexample : ∃ c, Irrational c ∧
    ¬∃ u : ℕ → ℝ, (∀ n, u n ∈ Ioo 0 1 ∧ u n ∈ rationals) ∧ Tendsto u atTop (𝓝 c) := by
  obtain ⟨x,i,h,_⟩ := exists_irrational_btwn (by norm_num : (1:ℝ)<2)
  exact ⟨x,i,fun ⟨u,m,t⟩ => outsideApprox h ⟨u,fun n => (m n).1,t⟩⟩
abbrev IrrationalCenterOutOfRange := p126_l24_counterexample
theorem example_3_2_11 (c : ℝ) : ¬ContinuousAt dirichlet c := by
  intro h
  obtain ⟨u,m,t⟩ := p126_l21_corrected c
  obtain ⟨v,n,r⟩ := p126_l24_corrected c
  have z : dirichlet c = 0 := tendsto_nhds_unique (h.tendsto.comp t)
    (tendsto_const_nhds.congr' (Eventually.of_forall fun i => (if_neg (m i)).symm))
  have o : dirichlet c = 1 := tendsto_nhds_unique (h.tendsto.comp r)
    (tendsto_const_nhds.congr' (Eventually.of_forall fun i => (if_pos (n i)).symm))
  exact zero_ne_one (z.symm.trans o)
abbrev DirichletNowhereContinuous := example_3_2_11

open Classical in
def popcorn (x : ℝ) : ℝ := if h : x ∈ rationals then 1 / (h.choose.den : ℝ) else 0
theorem popcorn_rat (q : ℚ) : popcorn q = 1/(q.den : ℝ) := by
  have h : (q : ℝ) ∈ rationals := mem_range_self q
  rw [popcorn,dif_pos h,show h.choose = q from Rat.cast_injective h.choose_spec]

def smallDen (N : ℕ) := {x : ℝ | ∃ q : ℚ, (q : ℝ) = x ∧ q.den < N}
theorem boundedSmallDen (N M : ℕ) : (Ioo (-(M : ℝ)) M ∩ smallDen N).Finite := by
  apply (((finite_Icc (-((M : ℤ) * N)) ((M : ℤ) * N)).prod (finite_Iio N)).image
    (fun p : ℤ × ℕ => (p.1 : ℝ) / p.2)).subset
  rintro _ ⟨⟨u,v⟩,q,rfl,k⟩
  have d : 0 < (q.den : ℝ) := by exact_mod_cast q.den_pos
  rw [Rat.cast_def] at u v
  have a := (lt_div_iff₀ d).mp u
  have b := (div_lt_iff₀ d).mp v
  have w := mul_le_mul_of_nonneg_left (show (q.den : ℝ) ≤ N by exact_mod_cast k.le)
    (Nat.cast_nonneg M : 0 ≤ (M : ℝ))
  have lo : -((M : ℝ) * N) ≤ q.num := by linarith
  have hi : (q.num : ℝ) ≤ M * (N : ℝ) := b.le.trans w
  exact ⟨(q.num,q.den),⟨⟨by exact_mod_cast lo,by exact_mod_cast hi⟩,k⟩,(Rat.cast_def q).symm⟩
theorem p126_l51 (N : ℕ) : (Ioo 0 1 ∩ smallDen N).Finite := by
  apply (boundedSmallDen N 1).subset
  intro x m
  exact ⟨⟨by norm_num; linarith [m.1.1],by simpa using m.1.2⟩,m.2⟩
abbrev FiniteTallSpikes := p126_l51
theorem p126_l52 {u : ℕ → ℝ} (t : Tendsto u atTop (𝓝 c)) {y : ℝ} (e : y ≠ c) :
    {n | u n = y}.Finite := by
  obtain ⟨N,k⟩ := eventually_atTop.mp (t.eventually (eventually_ne_nhds e.symm))
  exact (finite_Iio N).subset fun n hn => lt_of_not_ge fun l => k n l hn
abbrev FiniteVisitsAwayFromLimit := @p126_l52
theorem popcornLimit (c : ℝ) : Limit S popcorn c 0 := by
  refine Metric.tendsto_nhds.mpr fun ε e => ?_
  obtain ⟨N,n⟩ := exists_nat_gt (1/ε)
  obtain ⟨M,b⟩ := exists_nat_gt |c|
  have w := Ioo_mem_nhds (abs_lt.mp b).1 (abs_lt.mp b).2
  have s := ((boundedSmallDen N M).sdiff (t := {c})).isClosed.isOpen_compl.mem_nhds (show c ∈
    ((Ioo (-(M : ℝ)) M ∩ smallDen N) \ {c})ᶜ by simp)
  filter_upwards [mem_nhdsWithin_of_mem_nhds w,mem_nhdsWithin_of_mem_nhds s,
    self_mem_nhdsWithin] with x wx hx m
  rw [Real.dist_eq,sub_zero]
  by_cases h : x ∈ rationals
  · obtain ⟨q,rfl⟩ := h
    have d : 0 < (q.den : ℝ) := by exact_mod_cast q.den_pos
    have k : N ≤ q.den := le_of_not_gt fun v => hx ⟨⟨wx,q,rfl,v⟩,m.2⟩
    rw [popcorn_rat,abs_of_pos (one_div_pos.mpr d),div_lt_iff₀ d,mul_comm]
    exact (div_lt_iff₀ e).mp (n.trans_le (by exact_mod_cast k))
  simpa [popcorn,h] using e
theorem popcornAtCluster (m : Cluster S c) : ContinuousWithinAt popcorn S c ↔ Irrational c := by
  rw [punctContinuous]
  constructor
  · rintro h ⟨q,rfl⟩
    have z := proposition_3_1_4 m h (popcornLimit _)
    rw [popcorn_rat] at z
    exact (one_div_pos.mpr (show 0 < (q.den : ℝ) by exact_mod_cast q.den_pos)).ne' z
  · intro h
    rw [show popcorn c = 0 from dif_neg h]
    exact popcornLimit _
theorem example_3_2_12 (m : c ∈ Ioo 0 1) :
    ContinuousWithinAt popcorn (Ioo 0 1) c ↔ Irrational c :=
  popcornAtCluster (clusterIoo zero_lt_one (Ioo_subset_Icc_self m))
abbrev PopcornContinuitySet := @example_3_2_12
theorem p126_l27 : ∃ f : ℝ → ℝ, ∀ x, ContinuousAt f x ↔ Irrational x :=
  ⟨popcorn,fun x => (continuousWithinAt_univ popcorn x).symm.trans (popcornAtCluster (clusterReal x))⟩
abbrev IrrationalContinuityLocus := p126_l27

def spike (x : ℝ) : ℝ := if x = 0 then 1 else 0
theorem spikeLimit : Limit univ spike 0 0 := tendsto_const_nhds.congr'
  (eventually_mem_nhdsWithin.mono fun x hx => (if_neg (show x ≠ 0 from hx.2)).symm)
theorem spikeAt : ContinuousAt spike c ↔ c ≠ 0 := by
  constructor
  · rintro h rfl
    have := proposition_3_1_4 (clusterReal 0) h.continuousWithinAt spikeLimit
    simp [spike] at this
  · intro h
    rw [ContinuousAt,show spike c = 0 from if_neg h]
    exact tendsto_const_nhds.congr' ((eventually_ne_nhds h).mono fun _ hx => (if_neg hx).symm)
theorem example_3_2_13 : Limit univ spike 0 0 ∧ (∀ x, ContinuousAt spike x ↔ x ≠ 0) ∧
    Continuous (Function.update spike 0 0) ∧ Diverges univ signStep 0 ∧
    ∀ y, ¬ContinuousAt (Function.update signStep 0 y) 0 := by
  refine ⟨spikeLimit,fun _ => spikeAt,?_,stepDiverges,?_⟩
  · have e : Function.update spike 0 0 = fun _ => 0 := by
      funext x; by_cases h : x = 0 <;> simp [h,spike]
    rw [e]; exact continuous_const
  · intro y h
    exact stepDiverges ⟨_,(p114_l15 (f := Function.update signStep 0 y)
      (fun _ hx => Function.update_of_ne hx.2 _ _)).mp h.continuousWithinAt⟩
abbrev RemovableVersusJump := example_3_2_13
theorem p127_l22 : ContinuousOn spike {0} ∧ ¬AmbientOn spike univ {0} ∧
    ContinuousOn spike {0}ᶜ ∧ AmbientOn spike univ {0}ᶜ := by
  refine ⟨continuousOn_singleton spike 0,fun h => ?_,fun _ hx => (spikeAt.mpr hx).continuousWithinAt,
    fun _ hx => (spikeAt.mpr hx).continuousWithinAt⟩
  exact spikeAt.mp ((continuousWithinAt_univ spike 0).mp (h 0 rfl)) rfl
abbrev RestrictionVersusAmbient := p127_l22

end Lebl.BasicAnalysis1.Chapter03
