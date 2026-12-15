import Tao.Analysis1.Chapter10.Differentiation
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod

noncomputable section
namespace Tao.Analysis1.Chapter10
open Chapter09 Set Filter
open scoped Topology

variable {X Y : Set ℝ} {f g : ℝ → ℝ} {x y L M : ℝ}

-- 272:6-32 and 274:16-23. Limit algebra on the deleted domain.
theorem theorem_10_1_13_a (m : x ∈ X) (c : Cluster X x)
    (h : ∃ a, ∀ y ∈ X, f y = a) : HasSlope X f x 0 := by
  obtain ⟨a,h⟩ := h
  exact ⟨m,valueEq c fun y k => by simp [h x m,h y k.1]⟩
abbrev ConstantSlope := @theorem_10_1_13_a

theorem theorem_10_1_13_b (m : x ∈ X) (c : Cluster X x)
    (h : ∀ y ∈ X, f y = y) : HasSlope X f x 1 :=
  ⟨m,valueEq c fun y k => by rw [h y k.1,h x m,div_self (sub_ne_zero.mpr k.2)]⟩
abbrev IdentitySlope := @theorem_10_1_13_b

theorem theorem_10_1_13_c (h : HasSlope X f x L) (k : HasSlope X g x M) :
    HasSlope X (fun t => f t + g t) x (L+M) := by
  refine ⟨h.1,(definition_9_3_6_iff h.2.1).mpr ?_⟩
  apply (valueT (proposition_9_3_14_add h.2 k.2)).congr'
  exact Eventually.of_forall fun t => by simp only [Pi.add_apply,div_eq_mul_inv]; ring
abbrev SumSlope := @theorem_10_1_13_c

theorem exercise_10_1_4_hint (a b c d : ℝ) :
    a*b-c*d = a*b-a*d+a*d-c*d ∧ a*b-a*d+a*d-c*d = a*(b-d)+(a-c)*d := by
  constructor <;> ring
abbrev IntermediateProduct := exercise_10_1_4_hint

theorem theorem_10_1_13_d (h : HasSlope X f x L) (k : HasSlope X g x M) :
    HasSlope X (fun t => f t * g t) x (L*g x+f x*M) := by
  have u := proposition_9_3_14_mul (exercise_10_1_3_hint h) k.2
  have v := proposition_9_3_14_mul h.2
    (valueEq (f := fun _ => g x) (L := g x) h.2.1 fun _ _ => rfl)
  refine ⟨h.1,(definition_9_3_6_iff h.2.1).mpr ?_⟩
  apply (valueT (proposition_9_3_14_add v u)).congr'
  refine Eventually.of_forall fun t => ?_
  have r := exercise_10_1_4_hint (f t) (g t) (f x) (g x)
  simp only [Pi.add_apply,Pi.mul_apply,r.1.trans r.2,div_eq_mul_inv]
  ring
abbrev ProductSlope := @theorem_10_1_13_d

theorem theorem_10_1_13_e (h : HasSlope X f x L) (a : ℝ) :
    HasSlope X (fun t => a*f t) x (a*L) := by
  have k : HasSlope X (fun _ => a) x 0 :=
    theorem_10_1_13_a h.1 h.2.1 ⟨a,fun _ _ => rfl⟩
  simpa using theorem_10_1_13_d k h
abbrev ScaleSlope := @theorem_10_1_13_e

theorem theorem_10_1_13_f (h : HasSlope X f x L) (k : HasSlope X g x M) :
    HasSlope X (fun t => f t - g t) x (L-M) := by
  simpa [sub_eq_add_neg] using theorem_10_1_13_c h (theorem_10_1_13_e k (-1))
abbrev DifferenceSlope := @theorem_10_1_13_f

theorem theorem_10_1_13_g (k : HasSlope X g x M) (p : ∀ t ∈ X, g t ≠ 0) :
    HasSlope X (fun t => 1/g t) x (-M/g x^2) := by
  have n := p x k.1
  have u := proposition_9_3_14_mul (exercise_10_1_3_hint k)
    (valueEq (f := fun _ => g x) (L := g x) k.2.1 fun _ _ => rfl)
  have v := proposition_9_3_14_div (proposition_9_3_14_scale k.2 (-1)) u
    (fun _ m => mul_ne_zero (p _ m.1) n) (mul_ne_zero n n)
  rw [neg_one_mul,← sq] at v
  refine ⟨k.1,(definition_9_3_6_iff k.2.1).mpr ?_⟩
  apply (valueT v).congr'
  filter_upwards [eventually_mem_nhdsWithin] with t m
  have a := p t m.1
  have b : t-x ≠ 0 := sub_ne_zero.mpr m.2
  simp only [Pi.div_apply,Pi.mul_apply,Pi.smul_apply,smul_eq_mul]
  field_simp <;> ring
abbrev ReciprocalSlope := @theorem_10_1_13_g

theorem theorem_10_1_13_h (h : HasSlope X f x L) (k : HasSlope X g x M)
    (p : ∀ t ∈ X, g t ≠ 0) :
    HasSlope X (fun t => f t / g t) x ((L*g x-f x*M)/g x^2) := by
  have n := p x k.1
  have d := theorem_10_1_13_d h (theorem_10_1_13_g k p)
  rw [show L*(1/g x)+f x*(-M/g x^2) = (L*g x-f x*M)/g x^2 by field_simp <;> ring] at d
  simpa only [div_eq_mul_inv,one_mul] using d
abbrev QuotientSlope := @theorem_10_1_13_h

abbrev exercise_10_1_4_a := @theorem_10_1_13_a
abbrev ConstantRuleProof := @exercise_10_1_4_a
abbrev exercise_10_1_4_b := @theorem_10_1_13_b
abbrev IdentityRuleProof := @exercise_10_1_4_b
abbrev exercise_10_1_4_c := @theorem_10_1_13_c
abbrev SumRuleProof := @exercise_10_1_4_c
abbrev exercise_10_1_4_d := @theorem_10_1_13_d
abbrev ProductRuleProof := @exercise_10_1_4_d
abbrev exercise_10_1_4_e := @theorem_10_1_13_e
abbrev ScalingRuleProof := @exercise_10_1_4_e
abbrev exercise_10_1_4_f := @theorem_10_1_13_f
abbrev DifferenceRuleProof := @exercise_10_1_4_f
abbrev exercise_10_1_4_g := @theorem_10_1_13_g
abbrev ReciprocalRuleProof := @exercise_10_1_4_g
abbrev exercise_10_1_4_h := @theorem_10_1_13_h
abbrev QuotientRuleProof := @exercise_10_1_4_h

theorem p273_l10 {a : ℝ} (m : x ∈ (univ \ {a})) : Cluster (univ \ {a}) x := by
  rcases lt_or_gt_of_ne (show x ≠ a from m.2) with l|l
  · exact clusterOfSide (.inl ⟨a,l,fun _ p => ⟨mem_univ _,p.2.ne⟩⟩)
  · exact clusterOfSide (.inr ⟨a,l,fun _ p => ⟨mem_univ _,p.1.ne'⟩⟩)
abbrev DeletedLineCluster := @p273_l10

theorem p273_l06 (m : x ∈ (univ \ {(1:ℝ)})) :
    HasSlope (univ \ {1}) (fun t => (t-2)/(t-1)) x (1/(x-1)^2) := by
  have c := p273_l10 m
  have k (a : ℝ) : HasSlope (univ \ {1}) (fun t => t-a) x 1 := by
    simpa using theorem_10_1_13_f (theorem_10_1_13_b (f := id) m c fun _ _ => rfl)
      (theorem_10_1_13_a (f := fun _ => a) m c ⟨a,fun _ _ => rfl⟩)
  have h := theorem_10_1_13_h (k 2) (k 1) (fun _ p => sub_ne_zero.mpr p.2)
  rwa [show 1*(x-1)-(x-2)*1 = 1 by ring] at h
abbrev LinearFractionSlope := @p273_l06

-- Filling the missing outer slope at y gives a genuine relative limit, even on
-- streams on which the inner function returns to y infinitely often.
theorem exercise_10_1_7_hint (k : HasSlope Y g y M) :
    ∃ s : ℝ → ℝ, HasValue Y s y M ∧ ∀ z, g z-g y = s z*(z-y) := by
  let s := fun z => if z = y then M else (g z-g y)/(z-y)
  refine ⟨s,(p238_l35 (adheres k.1)).mpr ?_,fun z => ?_⟩
  · intro e p
    obtain ⟨d,q,r⟩ := (proposition_10_1_7 k.1 k.2.1).mp k e p
    refine ⟨d,q,fun z u v => ?_⟩
    rcases eq_or_ne z y with h|h
    · simp [s,h,p.le]
    · simpa [s,h] using ((exercise_10_1_2_hint g y z M e).2 h).mp (r z u v.le)
  · rcases eq_or_ne z y with h|h
    · simp [h]
    · simp [s,h,div_mul_cancel₀ _ (sub_ne_zero.mpr h)]
abbrev FilledOuterSecant := @exercise_10_1_7_hint

theorem theorem_10_1_15 (a : MapsTo f X Y) (b : f x = y)
    (h : HasSlope X f x L) (k : HasSlope Y g y M) : HasSlope X (g ∘ f) x (M*L) := by
  obtain ⟨s,t,r⟩ := exercise_10_1_7_hint k
  subst y
  have u : Tendsto f (𝓝[X \ {x}] x) (𝓝[Y] (f x)) :=
    tendsto_nhdsWithin_iff.mpr ⟨valueT (exercise_10_1_3_hint h),
      eventually_mem_nhdsWithin.mono fun _ p => a p.1⟩
  refine ⟨h.1,(definition_9_3_6_iff h.2.1).mpr ?_⟩
  apply (((valueT t).comp u).mul (valueT h.2)).congr'
  exact Eventually.of_forall fun z => by simp only [Function.comp_apply,r,mul_div_assoc]
abbrev RelativeChainRule := @theorem_10_1_15
abbrev exercise_10_1_7 := @theorem_10_1_15
abbrev CompositionProof := @exercise_10_1_7

theorem exercise_10_1_7_stream (a : MapsTo f X Y) (b : f x = y)
    (h : HasSlope X f x L) (k : HasSlope Y g y M)
    (u : ℕ → ℝ) (m : ∀ i, u i ∈ X \ {x}) (t : Tendsto u atTop (𝓝 x)) :
    Tendsto (fun i => (g (f (u i))-g y)/(u i-x)) atTop (𝓝 (M*L)) ∧
    (L ≠ 0 → ∀ᶠ i in atTop, f (u i) ≠ y) ∧
    (L = 0 → Tendsto (fun i => (g (f (u i))-g y)/(u i-x)) atTop (𝓝 0)) := by
  subst y
  obtain ⟨s,v,w⟩ := exercise_10_1_7_hint k
  have c := remark_9_4_8 h.1 (proposition_10_1_10 ⟨_,h⟩) u (fun i => (m i).1) t
  have d := remark_9_3_10 v (f ∘ u) (fun i => a (m i).1) c
  have r : Tendsto (fun i => (g (f (u i))-g (f x))/(u i-x)) atTop (𝓝 (M*L)) := by
    apply (d.mul (remark_9_3_10 h.2 u m t)).congr
    intro i
    simp only [Function.comp_apply,w,mul_div_assoc]
  refine ⟨r,fun n => ?_,fun e => by simpa [e] using r⟩
  filter_upwards [(remark_9_3_10 h.2 u m t).eventually (isOpen_ne.mem_nhds n)] with i p
  intro eq
  exact (show (f (u i)-f x)/(u i-x) ≠ 0 from p) (by simp [eq])
abbrev ChainStreamZeroCase := @exercise_10_1_7_stream

theorem example_10_1_16 (m : x ∈ (univ \ {(1:ℝ)})) :
    HasSlope (univ \ {1}) (fun t => ((t-2)/(t-1))^2) x
      (2*((x-2)/(x-1))*(1/(x-1)^2)) :=
  theorem_10_1_15 (fun _ _ => mem_univ _) rfl (p273_l06 m) (example_10_1_3 _)
abbrev SquaredFractionSlope := @example_10_1_16

-- 273:45-54. The two partials come from restricting the total derivative to axes.
theorem remark_10_1_17 {F : ℝ × ℝ → ℝ} {A : (ℝ × ℝ) →L[ℝ] ℝ}
    (h : HasFDerivAt F A (f x,g x)) (p : HasDerivAt f L x) (q : HasDerivAt g M x) :
    HasDerivAt (fun t => F (t,g x)) (A (1,0)) (f x) ∧
    HasDerivAt (fun t => F (f x,t)) (A (0,1)) (g x) ∧
    HasDerivAt (fun t => F (f t,g t)) (A (1,0)*L+A (0,1)*M) x := by
  refine ⟨h.comp_hasDerivAt (f x) ((hasDerivAt_id' (f x)).prodMk (hasDerivAt_const (f x) (g x))),
    h.comp_hasDerivAt (g x) ((hasDerivAt_const (g x) (f x)).prodMk (hasDerivAt_id' (g x))),?_⟩
  apply (h.comp_hasDerivAt x (p.prodMk q)).congr_deriv
  rw [show (L,M) = L • ((1,0) : ℝ × ℝ) + M • ((0,1) : ℝ × ℝ) by ext <;> simp,
    map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  ring
abbrev TwoCoordinateChain := @remark_10_1_17

-- 274:24-29. Natural subtraction makes the zero-degree formula total.
theorem exercise_10_1_5_hint (n : ℕ) (x : ℝ) :
    HasSlope univ (fun t => t^n) x ((n:ℝ)*x^(n-1)) := by
  induction n with
  | zero =>
    simpa using theorem_10_1_13_a (f := fun _ => 1) (mem_univ x)
      (punctureAdheres x) ⟨1,fun _ _ => rfl⟩
  | succ n ih =>
    have h := theorem_10_1_13_d ih (wholeD.mpr (hasDerivAt_id' x))
    simp only [pow_succ,Nat.succ_sub_one,Nat.cast_succ]
    convert h using 1
    cases n with
    | zero => simp
    | succ n => simp only [Nat.succ_sub_one,pow_succ]; ring
abbrev PowerSlopeInduction := exercise_10_1_5_hint

theorem exercise_10_1_5 (n : ℕ) :
    DomainDifferentiable univ (fun t => t^n) ∧
    ∀ x, HasSlope univ (fun t => t^n) x ((n:ℝ)*x^(n-1)) :=
  ⟨fun x _ _ => ⟨_,exercise_10_1_5_hint n x⟩,exercise_10_1_5_hint n⟩
abbrev NaturalPowerSlope := exercise_10_1_5

theorem exercise_10_1_6_hint (n : ℕ) (m : x ∈ (univ \ {(0:ℝ)})) :
    HasSlope (univ \ {0}) (fun t => 1/t^(n+1)) x (-(((n+1:ℕ):ℝ)*x^n)/(x^(n+1))^2) := by
  have k := exercise_10_1_1 (exercise_10_1_5_hint (n+1) x) (subset_univ _) m (p273_l10 m)
  exact theorem_10_1_13_g k (fun _ p => pow_ne_zero _ p.2)
abbrev InvertedNaturalPower := @exercise_10_1_6_hint

theorem exercise_10_1_6_corrected (n : ℤ) (hn : n < 0) :
    DomainDifferentiable (univ \ {0}) (fun t => t^n) ∧
    ∀ x ∈ (univ \ {(0:ℝ)}), HasSlope (univ \ {0}) (fun t => t^n) x ((n:ℝ)*x^(n-1)) := by
  suffices k : ∀ x ∈ (univ \ {(0:ℝ)}), HasSlope (univ \ {0}) (fun t => t^n) x ((n:ℝ)*x^(n-1)) from
    ⟨fun t m _ => ⟨_,k t m⟩,k⟩
  intro x m
  have ne : x ≠ 0 := m.2
  cases n with
  | ofNat i => exact (Int.not_lt.mpr (Int.ofNat_nonneg i) hn).elim
  | negSucc i =>
    rw [zpow_sub₀ ne,zpow_one]
    simp only [zpow_negSucc]
    have k := exercise_10_1_6_hint i m
    simp only [one_div] at k
    convert k using 1
    simp only [Int.cast_negSucc,Nat.cast_add,Nat.cast_one,pow_succ]
    field_simp <;> ring
abbrev NegativePowerSlope := exercise_10_1_6_corrected

theorem exercise_10_1_6_counterexample :
    ¬∃ g : ℝ → ℝ, (∀ x ≠ 0, g x = x^(-1:ℤ)) ∧ DomainDifferentiable univ g := by
  rintro ⟨g,e,h⟩
  have t : ContinuousAt (fun x => g x*x) 0 :=
    (continuousOn_univ.mp (corollary_10_1_12 h)).continuousAt.mul continuousAt_id
  have v : HasValue (univ \ {0}) (fun x => g x*x) 0 1 :=
    valueEq (punctureAdheres _) fun y m => by rw [e y m.2,zpow_neg_one,inv_mul_cancel₀ m.2]
  have r := corollary_9_3_13 v ((definition_9_3_6_iff v.1).mpr t.continuousWithinAt)
  norm_num at r
abbrev ReciprocalHasNoSmoothFilling := exercise_10_1_6_counterexample

end Tao.Analysis1.Chapter10
