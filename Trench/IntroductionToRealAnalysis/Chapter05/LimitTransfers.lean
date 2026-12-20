import Trench.IntroductionToRealAnalysis.Chapter05.RelativeLimits
import Trench.IntroductionToRealAnalysis.Chapter02.ContinuousMaps

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter05
open Set Filter Real Metric
open scoped Topology
variable {n : ℕ} {D S : Set (E n)} {x : E n} {f g : E n → ℝ}
variable {F : Filter (E n)} {a b L : ℝ}

theorem transfer_5_2_2_1_5 (p : 0 < a) :
    definition_5_2_1 D f x L ↔ AccPt x (𝓟 D) ∧
      ∀ ε > 0, ∃ δ > 0, ∀ y ∈ D, y ≠ x → ‖y-x‖ < δ → |f y-L| < a*ε := by
  rw [p312_l59]
  refine and_congr_right fun _ => ⟨fun h ε e => h _ (mul_pos p e),fun h ε e => ?_⟩
  simpa only [mul_div_cancel₀ _ p.ne'] using h _ (div_pos e p)

theorem transfer_5_2_2_1_8 [F.NeBot] (u : Tendsto f F (𝓝 L)) :
    ((∀ᶠ y in F, 0 ≤ f y) → 0 ≤ L) ∧
    (Tendsto g F (𝓝 b) → f ≤ᶠ[F] g → L ≤ b) :=
  ⟨le_of_tendsto_of_tendsto tendsto_const_nhds u,
    fun v => le_of_tendsto_of_tendsto u v⟩

theorem transfer_5_2_2_1_9_a (u : Tendsto f F (𝓝 L)) :
    ∃ B, ∀ᶠ y in F, |f y| ≤ B :=
  ⟨|L|+1,(u.abs.eventually (gt_mem_nhds (lt_add_one _))).mono fun _ h => h.le⟩

theorem transfer_5_2_2_1_9_b (i : Fin n)
    (u : Tendsto f (𝓝[D ∩ {y | y i < x i}] x) (𝓝 L)) :
    ∃ B, ∀ᶠ y in 𝓝[D ∩ {y | y i < x i}] x, |f y| ≤ B :=
  transfer_5_2_2_1_9_a u

theorem transfer_5_2_2_1_9_c (i : Fin n)
    (u : Tendsto f (𝓝[D ∩ {y | x i < y i}] x) (𝓝 L)) :
    ∃ B, ∀ᶠ y in 𝓝[D ∩ {y | x i < y i}] x, |f y| ≤ B :=
  transfer_5_2_2_1_9_a u

theorem transfer_5_2_2_1_10_a (h : Tendsto f F (𝓝 L)) (k : ℕ) :
    Tendsto (fun y => f y ^ k) F (𝓝 (L^k)) := by
  induction k with
  | zero => simp only [pow_zero]; exact tendsto_const_nhds
  | succ k ih => simpa only [pow_succ] using ih.mul h

theorem transfer_5_2_2_1_10_b (h : definition_5_2_1 D f x L) (k : ℕ) :
    definition_5_2_1 D (fun y => f y^k) x (L^k) := by
  rw [p312_l59] at h ⊢
  refine ⟨h.1,?_⟩
  induction k with
  | zero => exact fun ε e => ⟨1,one_pos,fun _ _ _ _ => by simpa using e⟩
  | succ k ih =>
    intro ε e
    let K := |L|+1+|L^k|
    have p : 0 < K := by unfold K; positivity
    have q := div_pos e p
    obtain ⟨r,hr,u⟩ := h.2 _ (lt_min one_pos q)
    obtain ⟨s,hs,v⟩ := ih _ q
    refine ⟨min r s,lt_min hr hs,fun y hy ne d => ?_⟩
    have m := lt_min_iff.mp (u y hy ne (lt_min_iff.mp d).1)
    have b : |f y| < |L|+1 := by linarith [abs_sub_abs_le_abs_sub (f y) L]
    have c := v y hy ne (lt_min_iff.mp d).2
    rw [pow_succ,pow_succ,show f y^k*f y-L^k*L =
      (f y^k-L^k)*f y + L^k*(f y-L) by ring]
    refine (abs_add_le _ _).trans_lt ?_
    rw [abs_mul,abs_mul]
    have a := mul_lt_mul_of_le_of_lt_of_nonneg_of_pos c.le b (abs_nonneg _) q
    refine (add_lt_add_of_lt_of_le a (mul_le_mul_of_nonneg_left m.2.le (abs_nonneg _))).trans_eq ?_
    calc
      _ = ε/K*K := by unfold K; ring
      _ = ε := div_mul_cancel₀ _ p.ne'

theorem transfer_5_2_2_1_11 (h : Tendsto f F (𝓝 L)) (p : 0 < L) :
    (∀ᶠ y in F, 0 < f y) ∧ Tendsto (fun y => √(f y)) F (𝓝 (√L)) :=
  ⟨h.eventually (lt_mem_nhds p),h.sqrt⟩

theorem transfer_5_2_2_1_26_a (p : 0 < a)
    (h : ∀ T ∈ F, ∃ y ∈ T, ∃ z ∈ T, a ≤ |f y-f z|) :
    ¬∃ b, Tendsto f F (𝓝 b) := by
  rintro ⟨b,v⟩
  obtain ⟨y,hy,z,hz,t⟩ := h _ (v.eventually (ball_mem_nhds _ (half_pos p)))
  simp only [mem_setOf_eq,mem_ball,Real.dist_eq] at hy hz
  linarith [abs_sub_le (f y) b (f z),abs_sub_comm b (f z)]

abbrev transfer_5_2_2_1_26_b := @transfer_5_2_2_1_26_a

theorem transfer_5_2_2_1_28 {u v : E n → EReal} {s t : EReal}
    (p : Tendsto u F (𝓝 s)) (q : Tendsto v F (𝓝 t)) (a : s ≠ ⊤ ∨ t ≠ ⊥)
    (b : s ≠ ⊥ ∨ t ≠ ⊤) : Tendsto (u+v) F (𝓝 (s+t)) :=
  (EReal.continuousAt_add (p := (s,t)) a b).tendsto.comp (p.prodMk_nhds q)

abbrev transfer_5_2_2_1_29 := @EReal.Tendsto.mul

theorem transfer_5_2_2_1_33 (h : Sᶜ ∈ F) (e : EqOn f g Sᶜ) (t : Tendsto f F (𝓝 L)) :
    Tendsto g F (𝓝 L) := t.congr' (eventuallyEq_of_mem h fun _ hx => e hx)

theorem transfer_5_2_2_2_8 (d : D ∈ 𝓝 x) (h : (f '' D).Finite) :
    ContinuousAt f x ↔ ∀ᶠ y in 𝓝 x, f y = f x := by
  constructor
  · intro t
    have s := (h.diff (t := {f x})).isClosed.isOpen_compl.mem_nhds
      (show f x ∈ (f '' D \ {f x})ᶜ by simp)
    filter_upwards [d,t s] with y hy a
    exact Classical.byContradiction fun ne => a ⟨mem_image_of_mem _ hy,ne⟩
  · exact fun t => tendsto_const_nhds.congr' (EventuallyEq.symm t)

theorem transfer_5_2_2_2_9 (S : Set (E n)) (x : E n) :
    ContinuousAt (S.indicator fun _ => (1:ℝ)) x ↔ x ∈ interior S ∪ interior Sᶜ := by
  classical
  have h : (S.indicator (fun _ => (1:ℝ)) '' univ).Finite := by
    apply (show ({0,1} : Set ℝ).Finite by simp).subset
    rintro _ ⟨y,_,rfl⟩; by_cases e : y ∈ S <;> simp [e]
  rw [transfer_5_2_2_2_8 univ_mem h,mem_union,mem_interior_iff_mem_nhds,mem_interior_iff_mem_nhds]
  by_cases e : x ∈ S
  · simp [e,Set.indicator,show Sᶜ ∉ 𝓝 x from fun t => mem_of_mem_nhds t e,Filter.Eventually]
  · simp [e,Set.indicator,show S ∉ 𝓝 x from fun t => e (mem_of_mem_nhds t),Filter.Eventually]; rfl

theorem transfer_5_2_2_2_10 (u : ContinuousOn f D) (v : ContinuousOn g D) (h : S ⊆ D)
    (k : D ⊆ closure S) (e : EqOn f g S) : EqOn f g D :=
  e.of_subset_closure u v h k

theorem transfer_5_2_2_2_15_a (u : ContinuousAt f x) (p : a < f x) :
    ∀ᶠ y in 𝓝 x, a < f y := u.eventually (lt_mem_nhds p)

theorem transfer_5_2_2_2_15_b (u : ContinuousAt f x) (p : f x < a) :
    ∀ᶠ y in 𝓝 x, f y < a := u.eventually (gt_mem_nhds p)

theorem transfer_5_2_2_2_15_c (u : ContinuousAt f x) (p : x ∈ closure S)
    (h : ∀ y ∈ S, f y ≤ a) : f x ≤ a := by
  haveI := mem_closure_iff_nhdsWithin_neBot.mp p
  exact le_of_tendsto (u.continuousWithinAt (s := S)).tendsto
    (eventually_mem_nhdsWithin.mono h)

theorem transfer_5_2_2_2_15_d (u : ContinuousWithinAt f D x) :
    (a < f x → ∀ᶠ y in 𝓝[D] x, a < f y) ∧ (f x < a → ∀ᶠ y in 𝓝[D] x, f y < a) ∧
    (x ∈ closure (S ∩ D) → (∀ y ∈ S, f y ≤ a) → f x ≤ a) := by
  refine ⟨fun p => u.eventually (lt_mem_nhds p),fun p => u.eventually (gt_mem_nhds p),?_⟩
  intro p h
  haveI := mem_closure_iff_nhdsWithin_neBot.mp p
  exact le_of_tendsto (u.mono inter_subset_right).tendsto
    (eventually_mem_nhdsWithin.mono fun _ m => h _ m.1)

theorem transfer_5_2_2_2_16 [NeZero n] (f : E n → ℝ) (x : E n) :
    (ContinuousAt f x → ContinuousAt (fun y => |f y|) x) ∧
    ∃ g : E n → ℝ, ContinuousAt (fun y => |g y|) x ∧ ¬ContinuousAt g x := by
  classical
  let g := fun y : E n => if y = x then (1:ℝ) else -1
  refine ⟨fun h => h.abs,g,?_,fun h => ?_⟩
  · have e : (fun y => |g y|) = fun _ => 1 := by funext y; unfold g; split <;> simp
    rw [e]; exact continuousAt_const
  · obtain ⟨y,ne,hy⟩ := ((eventually_mem_set.mpr self_mem_nhdsWithin).and
      (h.continuousWithinAt (s := {x}ᶜ) |>.eventually (lt_mem_nhds
        (show 0 < g x by simp [g])))).exists
    norm_num [g,show y ≠ x from ne] at hy

theorem transfer_5_2_2_2_20_a (u : ContinuousAt f x) (v : ContinuousAt g x) :
    ContinuousAt (fun y => max (f y) (g y)) x := u.sup v

abbrev transfer_5_2_2_2_20_b := @ContinuousAt.finset_sup'_apply

abbrev transfer_5_2_2_2_29 := @UniformContinuousOn.comp

theorem transfer_5_2_2_2_30_a {ι : Type*} [Finite ι] (U : ι → Set (E n))
    (p : ∀ i j, i ≠ j → ∃ r > 0, ∀ x ∈ U i, ∀ y ∈ U j, r ≤ dist x y)
    (h : ∀ i, UniformContinuousOn f (U i)) : UniformContinuousOn f (⋃ i, U i) := by
  refine Metric.uniformContinuousOn_iff.mpr fun ε e => ?_
  have pair (i j : ι) : ∀ᶠ δ in 𝓝[>] (0:ℝ),
      ∀ x ∈ U i, ∀ y ∈ U j, dist x y < δ → dist (f x) (f y) < ε := by
    by_cases ne : i = j
    · subst j
      obtain ⟨r,a,b⟩ := Metric.uniformContinuousOn_iff.mp (h i) ε e
      filter_upwards [Ioo_mem_nhdsGT a] with δ hd
      exact fun _ hx _ hy t => b _ hx _ hy (t.trans hd.2)
    obtain ⟨r,a,b⟩ := p i j ne
    filter_upwards [Ioo_mem_nhdsGT a] with δ hd
    exact fun _ hx _ hy t => False.elim ((b _ hx _ hy).not_gt (t.trans hd.2))
  obtain ⟨δ,d,m⟩ := (eventually_mem_nhdsWithin.and
    (eventually_all.mpr fun i => eventually_all.mpr (pair i))).exists
  refine ⟨δ,d,fun x hx y hy => ?_⟩
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx
  obtain ⟨j,hj⟩ := mem_iUnion.mp hy
  exact m i j x hi y hj

theorem transfer_5_2_2_2_30_b (i : Fin n) :
    let A := {x : E n | x i < 0}
    let B := {x : E n | 0 < x i}
    let f := fun x : E n => if x i < 0 then (0:ℝ) else 1
    IsOpen A ∧ IsOpen B ∧ Disjoint A B ∧ UniformContinuousOn f A ∧ UniformContinuousOn f B ∧
      ¬UniformContinuousOn f (A ∪ B) := by
  intro A B f
  refine ⟨isOpen_lt (coord i) continuous_const,isOpen_lt continuous_const (coord i),
    disjoint_left.mpr fun x a b => (show x i < 0 from a).not_gt b,?_,?_,?_⟩
  · exact (uniformContinuous_const (b := (0:ℝ))).uniformContinuousOn.congr
      (fun _ h => (if_pos h).symm)
  · exact (uniformContinuous_const (b := (1:ℝ))).uniformContinuousOn.congr
      (fun _ h => (if_neg (not_lt_of_ge (le_of_lt h))).symm)
  intro k
  obtain ⟨δ,hδ,u⟩ := Metric.uniformContinuousOn_iff.mp k 1 one_pos
  let y : E n := EuclideanSpace.single i (δ/4)
  have q : 0 < y i := by simp [y]; positivity
  have d : dist (-y) y < δ := by
    rw [dist_eq_norm,show -y-y = -(y+y) by abel,norm_neg,← two_smul ℝ,norm_smul]
    simp [y,abs_of_pos hδ]; linarith
  have := u (-y) (Or.inl (by simpa [A] using q)) y (Or.inr q) d
  simp [f,q,q.not_gt] at this

abbrev RescaleEuclideanTolerances := @transfer_5_2_2_1_5 -- 324:26-28
abbrev OrderOnAnyNontrivialApproach := @transfer_5_2_2_1_8 -- 324:26-28
abbrev BoundedNearAnyFiniteLimit := @transfer_5_2_2_1_9_a -- 324:26-28
abbrev BoundedOnTheNegativeSideOfACut := @transfer_5_2_2_1_9_b -- 324:26-28
abbrev BoundedOnThePositiveSideOfACut := @transfer_5_2_2_1_9_c -- 324:26-28
abbrev PowersByMultiplicationAlongAFilter := @transfer_5_2_2_1_10_a -- 324:26-28
abbrev PowersByExplicitRadiusInduction := @transfer_5_2_2_1_10_b -- 324:26-28
abbrev SquareRootOfAPositiveLimit := @transfer_5_2_2_1_11 -- 324:26-28
abbrev OscillationExcludesFiniteEuclideanLimits := @transfer_5_2_2_1_26_a -- 324:26-28
abbrev OscillationOnSidesAndOutsideLargeBalls := @transfer_5_2_2_1_26_b -- 324:26-28
abbrev ExtendedSumAlongVectorApproaches := @transfer_5_2_2_1_28 -- 324:26-28
abbrev ExtendedProductAlongVectorApproaches := @transfer_5_2_2_1_29 -- 324:26-28
abbrev ChangesOffTheApproachFilter := @transfer_5_2_2_1_33 -- 324:26-28
abbrev LocallyFiniteValuesForceConstancy := @transfer_5_2_2_2_8 -- 324:26-28
abbrev ContinuityOffTheIndicatorFrontier := @transfer_5_2_2_2_9 -- 324:26-28
abbrev AgreementOnADensePart := @transfer_5_2_2_2_10 -- 324:26-28
abbrev StrictLowerBoundNearAVector := @transfer_5_2_2_2_15_a -- 324:26-28
abbrev StrictUpperBoundNearAVector := @transfer_5_2_2_2_15_b -- 324:26-28
abbrev UpperBoundAtAClosurePoint := @transfer_5_2_2_2_15_c -- 324:26-28
abbrev RelativeBoundsAndRelativeAccumulation := @transfer_5_2_2_2_15_d -- 324:26-28
abbrev ASignJumpInvisibleToTheModulus := @transfer_5_2_2_2_16 -- 324:26-28
abbrev TwoContinuousFunctionsHaveContinuousMaximum := @transfer_5_2_2_2_20_a -- 324:26-28
abbrev ContinuousMaximumOverFiniteFamilies := @transfer_5_2_2_2_20_b -- 324:26-28
abbrev ComposeUniformlyContinuousMaps := @transfer_5_2_2_2_29 -- 324:26-28
abbrev UniformGluingAcrossPositiveGaps := @transfer_5_2_2_2_30_a -- 324:26-28
abbrev OpenHalfSpacesNeedNotGlue := @transfer_5_2_2_2_30_b -- 324:26-28

end Trench.IntroductionToRealAnalysis.Chapter05
