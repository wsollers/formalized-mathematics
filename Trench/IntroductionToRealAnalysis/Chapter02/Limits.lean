import Trench.IntroductionToRealAnalysis.Chapter02.Functions
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-! §2.1. Germs require their whole source filter, not just a nonempty trace. -/
namespace Trench.IntroductionToRealAnalysis.Chapter02
noncomputable section
open Set Real Filter Topology
variable {f g : ℝ → ℝ} {a b c L M : ℝ} {F : Filter ℝ}

def Approaches (D : Set ℝ) (f : ℝ → ℝ) (F G : Filter ℝ) :=
  D ∈ F ∧ Tendsto f F G

-- @43:3-13 DeletedLimitWithDomain
abbrev definition_2_1_2 (D : Set ℝ) (f : ℝ → ℝ) (c L : ℝ) :=
  Approaches D f (𝓝[≠] c) (𝓝 L)

def RadiusTest (f : ℝ → ℝ) (c L : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ ⦃x : ℝ⦄, x ≠ c → |x-c| < δ → |f x-L| < ε

-- @43:5-13 DeletedRadiusCriterion
theorem p043_l05 : Tendsto f (𝓝[≠] c) (𝓝 L) ↔ RadiusTest f c L := by
  simp only [RadiusTest,Metric.tendsto_nhdsWithin_nhds,Real.dist_eq,mem_compl_iff,
    mem_singleton_iff,Ne]

-- @43:15-26 LinearLimit
theorem example_2_1_5 (a c : ℝ) : Tendsto (fun x => a*x) (𝓝[≠] c) (𝓝 (a*c)) :=
  tendsto_const_nhds.mul (tendsto_id.mono_left nhdsWithin_le_nhds)

-- @43:27-28 PuncturedValueIrrelevant
theorem p043_l27 (h : ∀ x, x ≠ c → f x = g x) :
    Tendsto f (𝓝[≠] c) (𝓝 L) ↔ Tendsto g (𝓝[≠] c) (𝓝 L) :=
  tendsto_congr' (eventually_mem_nhdsWithin.mono fun x hx => h x hx)

-- @44:4-11 LimitUniqueness
theorem theorem_2_1_3 [F.NeBot] (u : Tendsto f F (𝓝 L)) (v : Tendsto f F (𝓝 M)) :
    L = M := tendsto_nhds_unique u v

-- @44:35-62 LimitArithmetic
theorem theorem_2_1_4 (u : Tendsto f F (𝓝 L)) (v : Tendsto g F (𝓝 M)) :
    Tendsto (f+g) F (𝓝 (L+M)) ∧ Tendsto (f-g) F (𝓝 (L-M)) ∧
    Tendsto (f*g) F (𝓝 (L*M)) ∧ (M ≠ 0 → Tendsto (f/g) F (𝓝 (L/M))) :=
  ⟨u.add v,u.sub v,u.mul v,fun h => u.div v h⟩

-- @45:28-39 EventualHalfDenominator
theorem p045_l28 (v : Tendsto g F (𝓝 M)) (h : M ≠ 0) :
    ∀ᶠ x in F, |M|/2 < |g x| :=
  v.abs.eventually (lt_mem_nhds (half_lt_self (abs_pos.mpr h)))

theorem approach (c : ℝ) : Tendsto (fun x => x) (𝓝[≠] c) (𝓝 c) :=
  tendsto_id.mono_left nhdsWithin_le_nhds

-- @46:34-41 QuotientAndProductAtTwo
theorem example_2_1_7 :
    Tendsto (fun x : ℝ => (9-x^2)/(x+1)) (𝓝[≠] 2) (𝓝 (5/3)) ∧
    Tendsto (fun x : ℝ => (9-x^2)*(x+1)) (𝓝[≠] 2) (𝓝 15) := by
  have u := theorem_2_1_4 ((tendsto_const_nhds (x := (9:ℝ))).sub ((approach 2).pow 2))
    ((approach 2).add_const 1)
  norm_num at u
  exact ⟨u.2.2.2,u.2.2.1⟩

-- @47:36-46 LeftLimitWithDomain
abbrev definition_2_1_5_a (D : Set ℝ) (f : ℝ → ℝ) (c L : ℝ) :=
  Approaches D f (𝓝[<] c) (𝓝 L)

-- @48:3-12 RightLimitWithDomain
abbrev definition_2_1_5_b (D : Set ℝ) (f : ℝ → ℝ) (c L : ℝ) :=
  Approaches D f (𝓝[>] c) (𝓝 L)

-- @49:29-34 MatchingSideLimits
theorem theorem_2_1_6 {α : Type*} {h : ℝ → α} {G : Filter α} :
    Tendsto h (𝓝[≠] c) G ↔ Tendsto h (𝓝[<] c) G ∧ Tendsto h (𝓝[>] c) G := by
  rw [← nhdsLT_sup_nhdsGT, tendsto_sup]

-- @49:43-50 UpperTailLimitWithDomain
abbrev definition_2_1_7 (D : Set ℝ) (f : ℝ → ℝ) (L : ℝ) :=
  Approaches D f atTop (𝓝 L)

-- @51:26-36 LeftPositiveEscape
abbrev definition_2_1_8 (D : Set ℝ) (f : ℝ → ℝ) (c : ℝ) := Approaches D f (𝓝[<] c) atTop

-- @52:3-11 FiniteOrInfiniteLimit
def p052_l03 (f : ℝ → ℝ) (F : Filter ℝ) :=
  (∃ l, Tendsto f F (𝓝 l)) ∨ Tendsto f F atTop ∨ Tendsto f F atBot

-- @58:19-20 PolynomialRadiusAtOne
theorem exercise_2_1_4_a : RadiusTest (fun x => x^2+2*x+1) 1 4 := by
  intro ε h
  refine ⟨min 1 (ε/5), by positivity, fun x _ hx => ?_⟩
  rw [lt_min_iff,abs_lt] at hx
  rw [show x^2+2*x+1-4 = (x-1)*(x+3) by ring,abs_mul]
  have h' := mul_le_mul_of_nonneg_left (show |x+3| ≤ 5 by rw [abs_le]; constructor <;> linarith)
    (abs_nonneg (x-1))
  linarith

-- @58:21-23 CubicDifferenceRadius
theorem exercise_2_1_4_b : RadiusTest (fun x => (x^3-8)/(x-2)) 2 12 := by
  intro ε h
  refine ⟨min 1 (ε/7),by positivity,fun x e hx => ?_⟩
  rw [lt_min_iff] at hx
  have w := abs_lt.mp hx.1
  rw [show (x^3-8)/(x-2)-12 = (x-2)*(x+4) by field_simp [sub_ne_zero.mpr e]; ring,abs_mul]
  nlinarith [abs_nonneg (x-2),show |x+4| < 7 by rw [abs_lt]; constructor <;> linarith]

-- @58:24-27 ReciprocalRadiusAtZero
theorem exercise_2_1_4_c : RadiusTest (fun x => 1/(x^2-1)) 0 (-1) := by
  intro ε h
  refine ⟨min (1/2) (ε/2),by positivity,fun x _ hx => ?_⟩
  rw [sub_zero,lt_min_iff] at hx
  have m : x^2 ≤ |x| := by nlinarith [sq_abs x,abs_nonneg x]
  have p : 0 < 1-x^2 := by linarith
  rw [show 1/(x^2-1)- -1 = -(x^2/(1-x^2)) by rw [← neg_sub 1 (x^2)]; field_simp; ring,abs_neg,
    abs_of_nonneg (by positivity : 0 ≤ x^2/(1-x^2)),div_lt_iff₀ p]
  nlinarith

-- @58:28-29 SquareRootRadiusAtFour
theorem exercise_2_1_4_d : RadiusTest sqrt 4 2 := by
  intro ε h
  refine ⟨min 4 ε,by positivity,fun x _ hx => ?_⟩
  rw [lt_min_iff] at hx
  have e := sq_sqrt (show 0 ≤ x by linarith [(abs_lt.mp hx.1).1])
  have k := hx.2
  rw [show x-4 = (√x-2)*(√x+2) by nlinarith,abs_mul,abs_of_pos (by positivity : 0 < √x+2)] at k
  nlinarith [sqrt_nonneg x,abs_nonneg (√x-2)]

-- @58:30-33 CancelledCubicRadius
theorem exercise_2_1_4_e : RadiusTest (fun x => (x^3-1)/((x-1)*(x-2))+x) 1 (-2) := by
  intro ε h
  refine ⟨min (1/2) (ε/12),by positivity,fun x e hx => ?_⟩
  rw [lt_min_iff] at hx
  have w := abs_lt.mp hx.1
  have p : x-2 < 0 := by linarith
  rw [show (x^3-1)/((x-1)*(x-2))+x- -2 = (x-1)*(2*x+3)/(x-2) by
    field_simp [sub_ne_zero.mpr e,p.ne]; ring,abs_div,abs_mul,abs_of_neg p,
    div_lt_iff₀ (by linarith),abs_of_pos (show 0 < 2*x+3 by linarith)]
  nlinarith [abs_nonneg (x-1)]

-- @58:34-38 RescaledTolerance
theorem exercise_2_1_5 {K : ℝ} (h : 0 < K) : RadiusTest f c L ↔
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ ⦃x : ℝ⦄, x ≠ c → |x-c| < δ → |f x-L| < K*ε := by
  refine ⟨fun t ε p => t _ (mul_pos h p),fun t ε p => ?_⟩
  simpa [mul_div_cancel₀ _ h.ne'] using t _ (div_pos p h)

-- @44:27-33 InvarianceUnderPositiveErrorScaling
abbrev p044_l27 := @exercise_2_1_5

-- @58:42-45 QuadraticOverCubicAtTwo
theorem exercise_2_1_6_a :
    Tendsto (fun x : ℝ => (x^2+2*x+3)/(2*x^3+1)) (𝓝[≠] 2) (𝓝 (11/17)) := by
  have h := approach 2
  have t := theorem_2_1_4 (((h.pow 2).add (h.const_mul 2)).add_const 3)
    (((h.pow 3).const_mul 2).add_const 1)
  convert t.2.2.2 (by norm_num) using 2 <;> norm_num

-- @58:46-52 DifferenceOfReciprocals
theorem exercise_2_1_6_b :
    Tendsto (fun x : ℝ => 1/(x+1)-1/(x-1)) (𝓝[≠] 2) (𝓝 (-2/3)) := by
  have h := approach 2
  convert (theorem_2_1_4 ((h.add_const 1).inv₀ (by norm_num))
    ((h.sub_const 1).inv₀ (by norm_num))).2.1 using 2 <;> norm_num [one_div]

-- @58:53-56 CancelledLinearFactor
theorem exercise_2_1_6_c :
    Tendsto (fun x : ℝ => (x-1)/(x^3+x^2-2*x)) (𝓝[≠] 1) (𝓝 (1/3)) := by
  have h := approach 1
  have t := (theorem_2_1_4 h (h.add_const 2)).2.2.1.inv₀ (by norm_num)
  norm_num at t
  refine t.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [show x^3+x^2-2*x = (x-1)*(x*(x+2)) by ring,
    show (x-1)/( (x-1)*(x*(x+2))) = 1 / (x*(x+2)) by
      simpa using mul_div_mul_left (1:ℝ) (x*(x+2)) (sub_ne_zero.mpr (show x ≠ 1 from hx))]
  simp

-- @58:57-60 EighthOverFourthDifferences
theorem exercise_2_1_6_d :
    Tendsto (fun x : ℝ => (x^8-1)/(x^4-1)) (𝓝[≠] 1) (𝓝 2) := by
  have h := (theorem_2_1_4 ((approach 1).pow 4) (tendsto_const_nhds (x := (1:ℝ)))).1
  norm_num at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (lt_mem_nhds (by norm_num : (0:ℝ) < 1))] with x hx hp
  have ne := sub_ne_zero.mpr (show x ≠ 1 from hx)
  have p : 0 < x := hp
  simp only [Pi.add_apply]
  rw [show x^4-1 = (x-1)*(x+1)*(x^2+1) by ring]
  field_simp
  ring

-- @58:81-88 LeftLimitOrderAndPositivity
theorem exercise_2_1_8 [F.NeBot] (u : Tendsto f F (𝓝 L)) :
    ((∀ᶠ x in F, 0 ≤ f x) → 0 ≤ L) ∧
    (∀ {g : ℝ → ℝ} {M : ℝ}, Tendsto g F (𝓝 M) → f ≤ᶠ[F] g → L ≤ M) := by
  have pos {w : ℝ → ℝ} {b : ℝ} (t : Tendsto w F (𝓝 b)) (h : ∀ᶠ x in F, 0 ≤ w x) :
      0 ≤ b := le_of_tendsto_of_tendsto tendsto_const_nhds t h
  exact ⟨pos u,fun v h => sub_nonneg.mp (pos (v.sub u) (h.mono fun _ e => sub_nonneg.mpr e))⟩

theorem localBound (h : Tendsto f F (𝓝 L)) : ∃ B : ℝ, ∀ᶠ x in F, |f x| ≤ B :=
  ⟨|L|+1,(h.abs.eventually (gt_mem_nhds (show |L| < |L|+1 by linarith))).mono
    fun _ hx => le_of_lt hx⟩

-- @59:4-8 DeletedLocalBound
theorem exercise_2_1_9_a (h : Tendsto f (𝓝[≠] c) (𝓝 L)) :
    ∃ B : ℝ, ∀ᶠ x in 𝓝[≠] c, |f x| ≤ B := localBound h

-- @59:9-10 LeftLocalBound
theorem exercise_2_1_9_b (h : Tendsto f (𝓝[<] c) (𝓝 L)) :
    ∃ B : ℝ, ∀ᶠ x in 𝓝[<] c, |f x| ≤ B := localBound h

-- @59:11-12 RightLocalBound
theorem exercise_2_1_9_c (h : Tendsto f (𝓝[>] c) (𝓝 L)) :
    ∃ B : ℝ, ∀ᶠ x in 𝓝[>] c, |f x| ≤ B := localBound h

-- @59:13-16 PowerLimitByInduction
theorem exercise_2_1_10_a (h : Tendsto f F (𝓝 L)) (n : ℕ) :
    Tendsto (fun x => f x ^ n) F (𝓝 (L^n)) := by
  induction n with
  | zero => simp; exact tendsto_const_nhds
  | succ n ih => simpa only [pow_succ,Pi.mul_def] using (theorem_2_1_4 ih h).2.2.1

-- @59:13-16 PowerLimitByRadius
theorem exercise_2_1_10_b (h : RadiusTest f c L) (n : ℕ) :
    RadiusTest (fun x => f x ^ n) c (L^n) := by
  induction n with
  | zero => intro ε e; exact ⟨1,one_pos,fun _ _ _ => by simpa⟩
  | succ n ih =>
    intro ε e
    let K := |L|+|L^n|+1
    have kp : 0 < K := by unfold K; positivity
    obtain ⟨r,p,u⟩ := h _ (lt_min one_pos (div_pos e kp))
    obtain ⟨s,q,v⟩ := ih _ (div_pos e kp)
    refine ⟨min r s,lt_min p q,fun x hx d => ?_⟩
    have hu := lt_min_iff.mp (u hx (lt_min_iff.mp d).1)
    have hv : |f x ^ n-L^n| < ε/K := v hx (lt_min_iff.mp d).2
    have a : |f x| < |L|+1 := by linarith [abs_sub_abs_le_abs_sub (f x) L]
    dsimp only
    rw [pow_succ,pow_succ,show f x^n*f x-L^n*L =
      (f x^n-L^n)*f x+L^n*(f x-L) by ring]
    refine (abs_add_le _ _).trans_lt ?_
    rw [abs_mul,abs_mul,← div_mul_cancel₀ ε kp.ne']
    apply lt_of_lt_of_eq (add_lt_add_of_lt_of_le
      (mul_lt_mul_of_le_of_lt_of_nonneg_of_pos hv.le a (abs_nonneg _) (div_pos e kp))
      (mul_le_mul_of_nonneg_left hu.2.le (abs_nonneg _)))
    unfold K; ring

-- @59:17-22 PositiveRootLimit
theorem exercise_2_1_11 (h : Tendsto f F (𝓝 L)) (p : 0 < L) :
    (∀ᶠ x in F, 0 < f x) ∧ Tendsto (fun x => √(f x)) F (𝓝 (√L)) :=
  ⟨h.eventually (lt_mem_nhds p),h.sqrt⟩

-- @59:23-24 JoinTwoSides
abbrev exercise_2_1_12 := @theorem_2_1_6

-- @59:26-27 SideUniqueness
theorem exercise_2_1_13_a (u : Tendsto f (𝓝[<] c) (𝓝 L))
    (v : Tendsto f (𝓝[<] c) (𝓝 M)) : L = M := by
  by_contra h
  have e := half_pos (dist_pos.mpr h)
  obtain ⟨r,hr,p⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp (Metric.tendsto_nhds.mp u _ e)
  obtain ⟨s,hs,q⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp (Metric.tendsto_nhds.mp v _ e)
  obtain ⟨x,hx,k⟩ := exists_between (max_lt (mem_Iio.mp hr) (mem_Iio.mp hs))
  have a : dist (f x) L < dist L M/2 := p ⟨(max_lt_iff.mp hx).1,k⟩
  have b : dist (f x) M < dist L M/2 := q ⟨(max_lt_iff.mp hx).2,k⟩
  linarith [dist_triangle_left L M (f x)]

-- @59:28-29 SideArithmetic
theorem exercise_2_1_13_b (u : Tendsto f (𝓝[<] c) (𝓝 L)) (v : Tendsto g (𝓝[<] c) (𝓝 M)) :
    Tendsto (f+g) (𝓝[<] c) (𝓝 (L+M)) ∧ Tendsto (f-g) (𝓝[<] c) (𝓝 (L-M)) ∧
    Tendsto (f*g) (𝓝[<] c) (𝓝 (L*M)) ∧
    (M ≠ 0 → Tendsto (f/g) (𝓝[<] c) (𝓝 (L/M))) :=
  theorem_2_1_4 u v

-- @59:30-31 LowerTailLimitWithDomain
abbrev exercise_2_1_14 (D : Set ℝ) (f : ℝ → ℝ) (L : ℝ) := Approaches D f atBot (𝓝 L)

-- @59:46-48 TailUniquenessAndArithmetic
theorem exercise_2_1_16 [F.NeBot] (u : Tendsto f F (𝓝 L)) (v : Tendsto g F (𝓝 M)) :
    (∀ b, Tendsto f F (𝓝 b) → L = b) ∧
    Tendsto (f+g) F (𝓝 (L+M)) ∧ Tendsto (f-g) F (𝓝 (L-M)) ∧
    Tendsto (f*g) F (𝓝 (L*M)) ∧ (M ≠ 0 → Tendsto (f/g) F (𝓝 (L/M))) :=
  ⟨fun _ => theorem_2_1_3 u,theorem_2_1_4 u v⟩

-- @59:72-74 LeftNegativeEscape
abbrev exercise_2_1_19_a (D : Set ℝ) (f : ℝ → ℝ) (c : ℝ) := Approaches D f (𝓝[<] c) atBot

-- @59:75-77 RightPositiveEscape
abbrev exercise_2_1_19_b (D : Set ℝ) (f : ℝ → ℝ) (c : ℝ) := Approaches D f (𝓝[>] c) atTop

-- @59:78-80 RightNegativeEscape
abbrev exercise_2_1_19_c (D : Set ℝ) (f : ℝ → ℝ) (c : ℝ) := Approaches D f (𝓝[>] c) atBot

-- @60:5-6 DeletedPositiveEscape
abbrev exercise_2_1_21_a (D : Set ℝ) (f : ℝ → ℝ) (c : ℝ) := Approaches D f (𝓝[≠] c) atTop

-- @60:7-8 DeletedNegativeEscape
abbrev exercise_2_1_21_b (D : Set ℝ) (f : ℝ → ℝ) (c : ℝ) := Approaches D f (𝓝[≠] c) atBot

-- @60:30-31 UpperTailPositiveEscape
abbrev exercise_2_1_23_a (D : Set ℝ) (f : ℝ → ℝ) := Approaches D f atTop atTop

-- @60:32-34 LowerTailNegativeEscape
abbrev exercise_2_1_23_b (D : Set ℝ) (f : ℝ → ℝ) := Approaches D f atBot atBot

-- @60:53-56 CompositionAtInfinity
theorem exercise_2_1_25 {G : Filter ℝ} (u : Tendsto f atTop G) (v : Tendsto g atTop atTop) :
    Tendsto (f ∘ g) atTop G := u.comp v

-- @60:57-60 TwoPointObstruction
theorem exercise_2_1_26_a {ε : ℝ} (p : 0 < ε)
    (h : ∀ S ∈ F, ∃ x ∈ S, ∃ y ∈ S, ε ≤ |f x-f y|) : ¬ ∃ l, Tendsto f F (𝓝 l) := by
  rintro ⟨l,t⟩
  obtain ⟨x,hx,y,hy,e⟩ := h {z | dist (f z) l < ε/2} (Metric.tendsto_nhds.mp t _ (half_pos p))
  simp only [mem_setOf_eq,Real.dist_eq] at hx hy
  linarith [abs_sub_le (f x) l (f y),abs_sub_comm l (f y)]

-- @60:61-71 OneSidedAndTailObstruction
abbrev exercise_2_1_26_b := @exercise_2_1_26_a

-- @60:72-75 JoinExtendedLimits
abbrev exercise_2_1_27 := @theorem_2_1_6

-- @60:76-81 ExtendedLimitSum
theorem exercise_2_1_28 {u v : ℝ → EReal} {s t : EReal}
    (p : Tendsto u F (𝓝 s)) (q : Tendsto v F (𝓝 t)) (a : s ≠ ⊤ ∨ t ≠ ⊥)
    (b : s ≠ ⊥ ∨ t ≠ ⊤) : Tendsto (u+v) F (𝓝 (s+t)) :=
  (EReal.continuousAt_add (p := (s,t)) a b).tendsto.comp (p.prodMk_nhds q)

-- @52:12-17 ExtendedLimitDifference
theorem p052_l12 {u v : ℝ → EReal} {s t : EReal}
    (p : Tendsto u F (𝓝 s)) (q : Tendsto v F (𝓝 t)) (a : s ≠ ⊤ ∨ t ≠ ⊤)
    (b : s ≠ ⊥ ∨ t ≠ ⊥) : Tendsto (fun x => u x-v x) F (𝓝 (s-t)) := by
  have h := exercise_2_1_28 p q.neg (by simpa [Ne,EReal.neg_eq_bot_iff] using a)
    (by simpa [Ne,EReal.neg_eq_top_iff] using b)
  simpa only [sub_eq_add_neg, Pi.add_apply, Pi.neg_apply] using! h

-- @61:3-7 ExtendedLimitProduct
abbrev exercise_2_1_29 := @EReal.Tendsto.mul

-- @61:50-53 ChangeAwayFromAccumulation
theorem exercise_2_1_33 {S : Set ℝ} (h : Sᶜ ∈ 𝓝[≠] c) (e : EqOn f g Sᶜ)
    (t : Tendsto f (𝓝[≠] c) (𝓝 L)) : Tendsto g (𝓝[≠] c) (𝓝 L) :=
  t.congr' (eventuallyEq_of_mem h fun _ hx => e hx)

abbrev DeletedLimitWithDomain := @definition_2_1_2
abbrev DeletedRadiusCriterion := @p043_l05
abbrev LinearLimit := @example_2_1_5
abbrev PuncturedValueIrrelevant := @p043_l27
abbrev LimitUniqueness := @theorem_2_1_3
abbrev LimitArithmetic := @theorem_2_1_4
abbrev EventualHalfDenominator := @p045_l28
abbrev QuotientAndProductAtTwo := @example_2_1_7
abbrev LeftLimitWithDomain := @definition_2_1_5_a
abbrev RightLimitWithDomain := @definition_2_1_5_b
abbrev MatchingSideLimits := @theorem_2_1_6
abbrev UpperTailLimitWithDomain := @definition_2_1_7
abbrev LeftPositiveEscape := @definition_2_1_8
abbrev FiniteOrInfiniteLimit := @p052_l03
abbrev PolynomialRadiusAtOne := @exercise_2_1_4_a
abbrev CubicDifferenceRadius := @exercise_2_1_4_b
abbrev ReciprocalRadiusAtZero := @exercise_2_1_4_c
abbrev SquareRootRadiusAtFour := @exercise_2_1_4_d
abbrev CancelledCubicRadius := @exercise_2_1_4_e
abbrev RescaledTolerance := @exercise_2_1_5
abbrev InvarianceUnderPositiveErrorScaling := @p044_l27
abbrev QuadraticOverCubicAtTwo := @exercise_2_1_6_a
abbrev DifferenceOfReciprocals := @exercise_2_1_6_b
abbrev CancelledLinearFactor := @exercise_2_1_6_c
abbrev EighthOverFourthDifferences := @exercise_2_1_6_d
abbrev LeftLimitOrderAndPositivity := @exercise_2_1_8
abbrev DeletedLocalBound := @exercise_2_1_9_a
abbrev LeftLocalBound := @exercise_2_1_9_b
abbrev RightLocalBound := @exercise_2_1_9_c
abbrev PowerLimitByInduction := @exercise_2_1_10_a
abbrev PowerLimitByRadius := @exercise_2_1_10_b
abbrev PositiveRootLimit := @exercise_2_1_11
abbrev JoinTwoSides := @exercise_2_1_12
abbrev SideUniqueness := @exercise_2_1_13_a
abbrev SideArithmetic := @exercise_2_1_13_b
abbrev LowerTailLimitWithDomain := @exercise_2_1_14
abbrev TailUniquenessAndArithmetic := @exercise_2_1_16
abbrev LeftNegativeEscape := @exercise_2_1_19_a
abbrev RightPositiveEscape := @exercise_2_1_19_b
abbrev RightNegativeEscape := @exercise_2_1_19_c
abbrev DeletedPositiveEscape := @exercise_2_1_21_a
abbrev DeletedNegativeEscape := @exercise_2_1_21_b
abbrev UpperTailPositiveEscape := @exercise_2_1_23_a
abbrev LowerTailNegativeEscape := @exercise_2_1_23_b
abbrev CompositionAtInfinity := @exercise_2_1_25
abbrev TwoPointObstruction := @exercise_2_1_26_a
abbrev OneSidedAndTailObstruction := @exercise_2_1_26_b
abbrev JoinExtendedLimits := @exercise_2_1_27
abbrev ExtendedLimitSum := @exercise_2_1_28
abbrev ExtendedLimitDifference := @p052_l12
abbrev ExtendedLimitProduct := @exercise_2_1_29
abbrev ChangeAwayFromAccumulation := @exercise_2_1_33

end
end Trench.IntroductionToRealAnalysis.Chapter02
