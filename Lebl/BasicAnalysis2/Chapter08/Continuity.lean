import Lebl.BasicAnalysis2.Chapter08.Applications
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz

noncomputable section
namespace Lebl.BasicAnalysis2.Chapter08
open Set Filter Metric Asymptotics
open scoped Topology RealInnerProductSpace
variable {n m : ℕ} {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem lemma_8_4_1_counterexample :
    ContinuousOn (fun _ : ℝ => (0 : E 1)) (Icc 0 0) ∧
    (∀ x ∈ Ioo (0:ℝ) 0, DifferentiableAt ℝ (fun _ : ℝ => (0 : E 1)) x) ∧
    ¬∃ x : ℝ, x ∈ Ioo (0:ℝ) 0 := by
  exact ⟨continuousOn_const,fun _ _ => differentiableAt_const _,by simp⟩
abbrev SingletonHasNoInteriorWitness := lemma_8_4_1_counterexample -- 46:9-22 Constant data on a singleton cannot supply an interior evaluation point.

theorem lemma_8_4_1_corrected {a b : ℝ} (hab : a < b) (φ : ℝ → E n) (c : ContinuousOn φ (Icc a b))
    (d : ∀ t ∈ Ioo a b, DifferentiableAt ℝ φ t) :
    ∃ t ∈ Ioo a b, ‖φ b-φ a‖ ≤ (b-a)*‖deriv φ t‖ := by
  let w := φ b-φ a
  obtain ⟨t,ht,e⟩ := exists_hasDerivAt_eq_slope (fun t => ⟪w,φ t⟫)
    (fun t => ⟪w,deriv φ t⟫) hab (continuousOn_const.inner c) (fun t ht => by
      simpa using (hasDerivAt_const t w).inner ℝ (d t ht).hasDerivAt)
  refine ⟨t,ht,?_⟩
  rw [← inner_sub_right,real_inner_self_eq_norm_sq,eq_div_iff (sub_ne_zero.mpr hab.ne')] at e
  change ‖w‖ ≤ _
  have hb := (le_abs_self _).trans (theorem_8_2_2 w (deriv φ t)).1
  by_cases hw : w = 0
  · rw [hw,norm_zero]; exact mul_nonneg (sub_nonneg.mpr hab.le) (norm_nonneg _)
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hw)
  nlinarith [mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr hab.le)]
abbrev VectorMeanInequality := @lemma_8_4_1_corrected -- 46:8-73 Project onto the endpoint displacement and apply the scalar mean value theorem on a nondegenerate interval.

theorem proposition_8_4_2 {U : Set V} (h : Convex ℝ U) {f : V → W} {M : ℝ}
    (d : ∀ x ∈ U, DifferentiableAt ℝ f x) (b : ∀ x ∈ U, ‖fderiv ℝ f x‖ ≤ M)
    {p q : V} (hp : p ∈ U) (hq : q ∈ U) : ‖f p-f q‖ ≤ M*‖p-q‖ :=
  h.norm_image_sub_le_of_norm_fderiv_le d b hq hp
abbrev BoundedDerivativeLipschitz := @proposition_8_4_2 -- 46:74-129 The uniform derivative bound controls every chord in a convex domain.

abbrev corollary_8_4_4 := @IsOpen.exists_is_const_of_fderiv_eq_zero
abbrev ConnectedZeroDerivative := @corollary_8_4_4 -- 47:48-70 A vanishing derivative forces constancy on an open preconnected domain.

theorem p047_l64 {U : Set V} (hu : IsOpen U) {f : V → W}
    (d : ∀ x ∈ U, DifferentiableAt ℝ f x) (e : ∀ x ∈ U, fderiv ℝ f x = 0) (c : W) :
    IsOpen {x ∈ U | f x = c} := by
  rw [Metric.isOpen_iff]
  rintro x ⟨hx,rfl⟩
  obtain ⟨δ,hδ,b⟩ := Metric.mem_nhds_iff.mp (hu.mem_nhds hx)
  refine ⟨δ,hδ,fun y hy => ⟨b hy,?_⟩⟩
  have h := proposition_8_4_2 (convex_ball x δ) (fun z hz => d z (b hz))
    (M := 0) (fun z hz => by rw [e z (b hz),norm_zero]) hy (mem_ball_self hδ)
  rw [zero_mul] at h
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h (norm_nonneg _)))
abbrev OpenFibersOfFlatMap := @p047_l64 -- 47:51-64 Without connectedness the map is still locally constant, so every fiber is open.

theorem definition_8_4_5 {U : Set V} (hu : IsOpen U) {f : V → W} :
    ContDiffOn ℝ 1 f U ↔ DifferentiableOn ℝ f U ∧ ContinuousOn (fderiv ℝ f) U := by
  simpa [contDiffOn_zero] using
    (contDiffOn_succ_iff_fderiv_of_isOpen (𝕜 := ℝ) (f := f) (n := 0) hu)
abbrev ContinuouslyDifferentiable := @definition_8_4_5 -- 48:5-6 On open sets continuous differentiability means continuity of the operator-valued derivative.

theorem alongLine {f : V → W} {x v : V} {t : ℝ} {a : W}
    (h : HasLineDerivAt ℝ f a (x+t • v) v) : HasDerivAt (fun s : ℝ => f (x+s • v)) a t := by
  unfold HasLineDerivAt at h
  have k := h.scomp_of_eq t (show HasDerivAt (fun r : ℝ => r-t) 1 t by simpa using (hasDerivAt_id' t).sub_const t)
    (by simp)
  simpa [Function.comp_def,sub_smul,add_assoc] using k

private theorem partialSumBound (s : Finset (Fin n)) (h : E n) :
    ‖∑ i ∈ s, h i • axis i‖ ≤ s.card * ‖h‖ := by
  refine (norm_sum_le _ _).trans ?_
  convert Finset.sum_le_sum (s := s) (fun i _ =>
    show ‖h i • axis i‖ ≤ ‖h‖ by simpa [axis,norm_smul] using coordinateBound h i) using 1
  simp

-- A rectangular staircase uses at most n segments. The slightly enlarged ball
-- avoids having to arrange the coordinates in any particular order.
theorem staircase {f : E n → ℝ} (x h : E n) (M : ℝ) (hm : 0 ≤ M)
    (b : ∀ y : E n, ‖y-x‖ ≤ (n+1:ℝ)*‖h‖ → ∀ i, ∃ a, HasPartial f a y i ∧ |a| ≤ M) :
    |f (x+h)-f x| ≤ n*(M*‖h‖) := by
  suffices k : ∀ s : Finset (Fin n),
      |f (x+∑ i ∈ s, h i • axis i)-f x| ≤ s.card*(M*‖h‖) by
    simpa [p012_l38] using k Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    let z := x+∑ j ∈ s, h j • axis j
    let v := h i • axis i
    have hv : ‖v‖ ≤ ‖h‖ := by simpa [v,axis,norm_smul] using coordinateBound h i
    have hz : ‖z-x‖ ≤ n*‖h‖ := by
      simp only [z,add_sub_cancel_left]
      exact (partialSumBound s h).trans (mul_le_mul_of_nonneg_right
        (by exact_mod_cast (show s.card ≤ n by simpa using Finset.card_le_univ s)) (norm_nonneg _))
    have aux (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
        ∃ a, HasDerivAt (fun r : ℝ => f (z+r • v)) a t ∧ ‖a‖ ≤ M*‖h‖ := by
      have he : ‖z+t • v-x‖ ≤ (n+1:ℝ)*‖h‖ := by
        rw [add_sub_right_comm,add_mul,one_mul]
        refine (norm_add_le _ _).trans (add_le_add hz ?_)
        rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
        exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hv
      obtain ⟨a,da,ha⟩ := b _ he i
      refine ⟨_,alongLine (da.smul (h i)),?_⟩
      rw [norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,mul_comm]
      exact mul_le_mul ha (coordinateBound h i) (abs_nonneg _) hm
    have e : |f (z+v)-f z| ≤ M*‖h‖ := by
      have q := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_deriv_le
        (f := fun r : ℝ => f (z+r • v)) (𝕜 := ℝ)
        (fun t ht => (aux t ht).choose_spec.1.differentiableAt)
        (fun t ht => by rw [(aux t ht).choose_spec.1.deriv]; exact (aux t ht).choose_spec.2)
        (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
      simpa using q
    rw [Finset.sum_insert hi,Finset.card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,
      add_mul,one_mul,add_comm (h i • axis i),← add_assoc]
    exact (abs_sub_le _ (f z) _).trans (by rw [add_comm]; exact add_le_add ih e)

def GoodPartials (f : E n → ℝ) (U : Set (E n)) :=
  ∀ i, (∀ x ∈ U, HasPartial f (part f x i) x i) ∧ ContinuousOn (fun x => part f x i) U

theorem scalarCriterion {U : Set (E n)} (hu : IsOpen U) {f : E n → ℝ} :
    ContDiffOn ℝ 1 f U ↔ GoodPartials f U := by
  rw [definition_8_4_5 hu]
  constructor
  · rintro ⟨d,c⟩ i
    have k (x) (hx : x ∈ U) := (d.differentiableAt (hu.mem_nhds hx)).hasFDerivAt.hasLineDerivAt (axis i)
    exact ⟨fun x hx => by rw [part,(k x hx).lineDeriv]; exact k x hx,
      (c.clm_apply (continuousOn_const (c := axis i))).congr fun x hx => (k x hx).lineDeriv⟩
  intro hp
  let A (x : E n) := ∑ i, part f x i • coord i
  have de (x) (hx : x ∈ U) : HasFDerivAt f (A x) x := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero,isLittleO_iff]
    intro ε hε
    let η := ε/(n+1:ℝ)
    have hη : 0 < η := by unfold η; positivity
    have close : ∀ᶠ y in 𝓝 x, y ∈ U ∧ ∀ i, |part f y i-part f x i| < η := by
      refine (eventually_mem_set.mpr (hu.mem_nhds hx)).and (eventually_all.mpr fun i => ?_)
      simpa [Metric.mem_ball,Real.dist_eq] using
        ((hp i).2.continuousAt (hu.mem_nhds hx)).tendsto.eventually (ball_mem_nhds _ hη)
    obtain ⟨δ,hδ,hc⟩ := Metric.mem_nhds_iff.mp close
    filter_upwards [ball_mem_nhds (0:E n) (show 0 < δ/(n+1:ℝ) by positivity)] with h hh
    rw [mem_ball,dist_zero_right,lt_div_iff₀ (by positivity)] at hh
    let r := fun y => f y-A x y
    have k := staircase (f := r) x h η hη.le (by
      intro y hy i
      obtain ⟨hyu,he⟩ := hc (show y ∈ ball x δ by rw [mem_ball,dist_eq_norm]; nlinarith)
      have e : A x (axis i) = part f x i := by
        simp [A,ContinuousLinearMap.sum_apply,coord,axis,EuclideanSpace.single_apply]
      have q := ((hp i).1 y hyu)
      have l := (A x).hasFDerivAt.hasLineDerivAt (x := y) (axis i)
      rw [e] at l
      exact ⟨_,HasDerivAt.sub q l,(he i).le⟩)
    rw [Real.norm_eq_abs,show f (x+h)-f x-A x h = r (x+h)-r x by unfold r; rw [map_add]; ring]
    refine k.trans ?_
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    unfold η
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith
  refine ⟨fun x hx => (de x hx).differentiableAt.differentiableWithinAt,?_⟩
  have c : ContinuousOn A U := continuousOn_finsetSum _ fun i _ => (hp i).2.smul continuousOn_const
  exact c.congr fun x hx => (de x hx).fderiv

theorem proposition_8_4_6 {U : Set (E n)} (hu : IsOpen U) {f : E n → E m} :
    ContDiffOn ℝ 1 f U ↔ ∀ j, GoodPartials (fun x => f x j) U := by
  rw [contDiffOn_piLp]
  exact forall_congr' fun _ => scalarCriterion hu
abbrev ContinuousPartialCriterion := @proposition_8_4_6 -- 48:7-49:70 Continuous component partials suffice by estimating a coordinate staircase in the linearization error.

theorem p040_l90 {U : Set (E n)} (hu : IsOpen U) {f : E n → E m}
    (h : DifferentiableOn ℝ f U) :
    ContinuousOn (fderiv ℝ f) U ↔
    ∀ i j, ContinuousOn (fun x => part (fun z => f z i) x j) U := by
  constructor
  · intro c i j
    exact ((proposition_8_4_6 hu).mp ((definition_8_4_5 hu).mpr ⟨h,c⟩) i j).2
  intro k
  refine ((definition_8_4_5 hu).mp ((proposition_8_4_6 hu).mpr ?_)).2
  intro i j
  refine ⟨fun x hx => ?_,k i j⟩
  have d := proposition_8_3_9 (h.differentiableAt (hu.mem_nhds hx)).hasFDerivAt i j
  rw [part,d.lineDeriv]; exact d
abbrev ContinuousDerivativeEntries := @p040_l90 -- 40:87-92 Given total differentiability, continuity of the derivative is equivalent to continuity of every component partial.

theorem exercise_8_4_9 {U : Set (E 1)} (hu : IsOpen U) {f : E 1 → E m}
    (h : ∀ j, GoodPartials (fun x => f x j) U) : ContDiffOn ℝ 1 f U := by
  rw [contDiffOn_piLp]
  exact fun j => (scalarCriterion hu).mpr (h j)
abbrev OneInputManyOutputs := @exercise_8_4_9 -- 50:106-108 With one input the scalar estimate has a single edge for each output coordinate.

def polynomialValue {ι : Type*} [Fintype ι] (a : ι → ℝ) (k : ι → Fin n → ℕ)
    (x : E n) := ∑ i, a i * ∏ j, (x j)^(k i j)
theorem corollary_8_4_7 {ι : Type*} [Fintype ι] (a : ι → ℝ) (k : ι → Fin n → ℕ) :
    ContDiff ℝ 1 (polynomialValue a k) := by
  unfold polynomialValue
  exact ContDiff.sum fun i _ => contDiff_const.mul (contDiff_prod fun j _ =>
    (coord j).contDiff.pow _)
abbrev SmoothPolynomial := @corollary_8_4_7 -- 49:71-103 Finite sums of coordinate monomials have a continuous derivative.

theorem p049_l91 {ι : Type*} [Fintype ι] (a : ι → ℝ) (k : ι → Fin n → ℕ)
    (x : E n) (j : Fin n) :
    HasPartial (polynomialValue a k)
      (polynomialValue (fun i => a i*(k i j:ℝ))
        (fun i l => if l = j then k i l - 1 else k i l) x) x j := by
  unfold HasPartial definition_8_3_8 HasLineDerivAt polynomialValue
  apply HasDerivAt.fun_sum
  intro i _
  let P := ∏ l ∈ Finset.univ.erase j, x l ^ k i l
  have e (t : ℝ) :
      ∏ l, (x+t • axis j) l ^ k i l = (x j+t)^k i j * P := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
    congr 1
    · simp [axis]
    apply Finset.prod_congr rfl
    intro l hl
    simp [axis,EuclideanSpace.single_apply,(Finset.mem_erase.mp hl).1,
      (Finset.mem_erase.mp hl).1.symm]
  have q : ∏ l, x l ^ (if l = j then k i l - 1 else k i l) = x j^(k i j-1)*P := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
    congr 1
    · simp
    apply Finset.prod_congr rfl
    intro l hl; simp [(Finset.mem_erase.mp hl).1]
  simp_rw [e,q]
  convert! ((((hasDerivAt_id' (0:ℝ)).const_add (x j)).pow (k i j)).mul_const P).const_mul (a i) using 1
  simp; ring
abbrev DifferentiateMonomials := @p049_l91 -- 49:83-101 Lower the selected exponent, multiplying its coefficient by the old exponent, including the zero case.

theorem exercise_8_4_5 {f : E 2 → ℝ} {M : ℝ}
    (b : ∀ z i, ∃ a, HasPartial f a z i ∧ |a| ≤ M) : Continuous f := by
  have hm := (abs_nonneg _).trans (b 0 0).choose_spec.2
  apply continuous_iff_continuousAt.mpr
  intro x
  rw [Metric.continuousAt_iff]
  intro ε he
  refine ⟨ε/(2*M+1),by positivity,fun y hy => ?_⟩
  rw [dist_eq_norm,lt_div_iff₀ (by positivity)] at hy
  have k := staircase (f := f) x (y-x) M hm (fun z _ i => b z i)
  rw [add_sub_cancel] at k
  rw [Real.dist_eq]
  exact k.trans_lt (by norm_num; nlinarith [norm_nonneg (y-x)])
abbrev UniformPartialBound := @exercise_8_4_5 -- 50:72-89 Bounded partials control the two legs of a coordinate staircase without any total derivative assumption.

theorem exercise_8_4_7 {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a : ι → ℝ) (k : ι → Fin n → ℕ) (b : κ → ℝ) (l : κ → Fin n → ℕ) :
    ContDiffOn ℝ 1 (fun x => polynomialValue a k x / polynomialValue b l x)
      {x | polynomialValue b l x ≠ 0} :=
  (corollary_8_4_7 a k).contDiffOn.div (corollary_8_4_7 b l).contDiffOn (fun _ h => h)
abbrev RegularRationalFunction := @exercise_8_4_7 -- 50:101-103 The denominator zero set is removed before forming the smooth quotient.

theorem exercise_8_4_8 {f g : E n → ℝ} (d : Differentiable ℝ f) (e : Differentiable ℝ g)
    (h : ∀ x, fderiv ℝ f x = fderiv ℝ g x) (h₀ : f 0 = g 0) : f = g := by
  ext x
  have k := is_const_of_fderiv_eq_zero (d.sub e) (fun x => by rw [fderiv_sub (d x) (e x),h,sub_self]) x 0
  simpa [h₀,sub_eq_zero] using k
abbrev MatchedDifferentials := @exercise_8_4_8 -- 50:104-105 Subtract and fix the constant by the given value at zero.

theorem exercise_8_4_10 {U K : Set (E n)} {f : E n → E m} {M : ℝ}
    (hu : IsOpen U) (d : ∀ x ∈ U, DifferentiableAt ℝ f x) (b : ∀ x ∈ U, ‖fderiv ℝ f x‖ ≤ M)
    (kc : IsCompact K) (s : K ⊆ U) : ∃ C ≥ M, ∀ x ∈ K, ∀ y ∈ K, ‖f x-f y‖ ≤ C*‖x-y‖ := by
  have l : LocallyLipschitzOn K f := by
    intro x hx
    obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp (hu.mem_nhds (s hx))
    refine ⟨M.toNNReal,ball x r,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hr),?_⟩
    apply LipschitzOnWith.of_dist_le_mul
    intro y hy z hz
    rw [dist_eq_norm,dist_eq_norm]
    exact (proposition_8_4_2 (convex_ball x r) (fun _ ht => d _ (h ht))
      (fun _ ht => b _ (h ht)) hy hz).trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) (norm_nonneg _))
  obtain ⟨c,h⟩ := l.exists_lipschitzOnWith_of_compact kc
  refine ⟨max M (c:ℝ),le_max_left _ _,fun x hx y hy => ?_⟩
  simpa [dist_eq_norm] using (h.dist_le_mul x hx y hy).trans
    (mul_le_mul_of_nonneg_right (le_max_right M (c:ℝ)) dist_nonneg)
abbrev CompactLipschitz := @exercise_8_4_10 -- 50:109-123 Apply the local convex bound on balls then use compactness, allowing an enlarged constant.

end Lebl.BasicAnalysis2.Chapter08
