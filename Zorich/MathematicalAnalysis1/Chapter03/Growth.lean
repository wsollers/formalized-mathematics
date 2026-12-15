import Zorich.MathematicalAnalysis1.Chapter03.Endpoints
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

namespace Zorich.MathematicalAnalysis1.Chapter03
noncomputable section
open Filter Topology Set Real Asymptotics
variable {X : Type*} {L : Filter X} {f g h : X → ℝ}

-- 157:38-45 claim PrimeCountDiverges | Finite counting to the integer part gives an unbounded increasing count.
theorem p157_l38 : Tendsto (fun x : ℝ => (Nat.primeCounting ⌊x⌋₊ : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp (Nat.tendsto_primeCounting.comp tendsto_nat_floor_atTop)

-- 158:26-34 definition Ultimately | Relation on one common base member, independent of off-domain extensions.
theorem definition_3_2_18 (B : FilterBasis X) (P : X → Prop) :
    (∀ᶠ x in B.filter, P x) ↔ ∃ U ∈ B, ∀ x ∈ U, P x := B.hasBasis.eventually_iff

-- 158:35-38 definition LittleOh | The multiplier description remains equivalent even with infinitely many zeros.
theorem definition_3_2_19 : f =o[L] g ↔ ∃ u : X → ℝ, Tendsto u L (𝓝 0) ∧ f =ᶠ[L] u*g :=
  isLittleO_iff_exists_eq_mul

-- 158:39-39 example SquareAtZero | A vanishing linear multiplier.
theorem example_3_2_24 : (fun x : ℝ => x^2) =o[𝓝[≠] 0] id :=
  definition_3_2_19.mpr ⟨id,tendsto_id.mono_left nhdsWithin_le_nhds,.of_forall fun x => sq x⟩

-- 158:40-43 example SquareAtInfinity | The comparison is reversed at either end.
theorem example_3_2_25 : id =o[infinityBase] (fun x : ℝ => x^2) :=
  definition_3_2_19.mpr ⟨_,(tendsto_nhdsWithin_iff.mp farInv).1,
    farNe.mono fun x p => by simp only [Pi.mul_apply,id]; field_simp⟩

-- 158:44-46 claim LittleOhOne | Little-oh of one is ordinary vanishing.
theorem p158_l44 : f =o[L] (1 : X → ℝ) ↔ Tendsto f L (𝓝 0) := by
  constructor
  · intro k; simpa using k.tendsto_div_nhds_zero
  exact fun t => definition_3_2_19.mpr ⟨f,t,by simp⟩

-- 158:47-48 definition HigherInfinitesimal | The first function vanishes faster than an infinitesimal second one.
def definition_3_2_20 (l : Filter X) (u v : X → ℝ) := u =o[l] v ∧ Tendsto v l (𝓝 0)

-- 159:4-6 example InverseSquareOrder | An extra reciprocal factor at infinity.
theorem example_3_2_26 : definition_3_2_20 infinityBase (fun x => 1/x^2) (fun x => 1/x) := by
  have t := (tendsto_nhdsWithin_iff.mp farInv).1
  exact ⟨definition_3_2_19.mpr ⟨_,t,.of_forall fun x => by simp [sq,div_mul_div_comm]⟩,t⟩

-- 159:7-8 definition InfiniteFunction | Escape in magnitude, without fixing a sign.
abbrev definition_3_2_21 (l : Filter X) (u : X → ℝ) := Tendsto u l infinityBase

-- 159:9-10 definition HigherInfinity | Both functions must escape, with the smaller little-oh of the larger.
def definition_3_2_22 (l : Filter X) (u v : X → ℝ) :=
  definition_3_2_21 l u ∧ definition_3_2_21 l v ∧ u =o[l] v

lemma farSquare : Tendsto (fun x : ℝ => x^2) infinityBase infinityBase := by
  apply tendsto_def.mpr
  intro U u
  obtain ⟨c,k⟩ := infinityTest.mp (show ∀ᶠ x in infinityBase, x ∈ U from u)
  apply infinityTest.mpr
  refine ⟨max c 1,fun x p => k _ ?_⟩
  rw [abs_pow]
  obtain ⟨r,s⟩ := max_lt_iff.mp p
  nlinarith

-- 159:11-20 example TwoHigherInfinities | Reciprocal powers at zero, ordinary powers at infinity.
theorem example_3_2_27 : definition_3_2_22 (𝓝[≠] 0) (fun x => 1/x) (fun x => 1/x^2) ∧
    definition_3_2_22 infinityBase id (fun x => x^2) := by
  refine ⟨⟨reciprocalFar,by simpa [Function.comp_def,div_pow] using farSquare.comp reciprocalFar,?_⟩,
    tendsto_id,farSquare,example_3_2_25⟩
  refine definition_3_2_19.mpr ⟨id,tendsto_id.mono_left nhdsWithin_le_nhds,?_⟩
  filter_upwards [self_mem_nhdsWithin] with x hx
  have k : x ≠ 0 := hx
  simp only [Pi.mul_apply,id]; field_simp

-- 159:21-63 example ExponentialBeatsIntegerPowers | Include zero and negative integer exponents.
theorem example_3_2_28 {a : ℝ} (p : 1 < a) (n : ℤ) :
    (fun x : ℝ => x^n) =o[atTop] (fun x => a^x) ∧
    Tendsto (fun x : ℝ => x^n/a^x) atTop (𝓝 0) := by
  have h := isLittleO_zpow_exp_pos_mul_atTop n (log_pos p)
  simpa [Real.rpow_def_of_pos (show 0 < a by linarith)] using And.intro h h.tendsto_div_nhds_zero

-- 159:64-77 example ExponentialBeatsRealPowers | Super-polynomial growth for every real exponent.
theorem example_3_2_29 {a : ℝ} (p : 1 < a) (r : ℝ) :
    (fun x : ℝ => x^r) =o[atTop] (fun x => a^x) ∧
    Tendsto (fun x : ℝ => x^r/a^x) atTop (𝓝 0) := by
  have h := isLittleO_rpow_exp_pos_mul_atTop r (log_pos p)
  simpa [Real.rpow_def_of_pos (show 0 < a by linarith)] using And.intro h h.tendsto_div_nhds_zero

-- 160:11-21 counterexample WrongSubstitutionSide | The printed negation sends positive arguments to the wrong half-line.
theorem p160_l11_obstruction (t : ℝ) (p : 0 < t) : -1/t < 0 := div_neg_of_neg_of_pos (by norm_num) p

-- 160:4-21 correction ExponentialFlatness | Positive reciprocal substitution gives flatness at the right endpoint.
theorem example_3_2_30 {a : ℝ} (p : 1 < a) (r : ℝ) :
    (fun x : ℝ => a^(-1/x)) =o[𝓝[>] 0] (fun x => x^r) ∧
    Tendsto (fun x : ℝ => a^(-1/x)/x^r) (𝓝[>] 0) (𝓝 0) := by
  have t : Tendsto (fun x : ℝ => a^(-1/x)/x^r) (𝓝[>] 0) (𝓝 0) := by
    apply ((example_3_2_29 p r).2.comp tendsto_inv_nhdsGT_zero).congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    have q : 0 < x := hx
    simp only [Function.comp_apply,neg_div,one_div,Real.rpow_neg (by linarith : 0 ≤ a),
      Real.inv_rpow q.le,div_eq_mul_inv,mul_comm]
    simp [Real.rpow_neg (by linarith : 0 ≤ a)]
  exact ⟨(isLittleO_iff_tendsto' (by
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact fun e => ((rpow_pos_of_pos hx r).ne' e).elim)).mpr t,t⟩

-- 160:22-61 example PowersBeatLogs | Every positive real power dominates each admissible logarithm.
theorem example_3_2_31 (a : ℝ) {r : ℝ} (p : 0 < r) :
    logb a =o[atTop] (fun x => x^r) ∧ Tendsto (fun x : ℝ => logb a x/x^r) atTop (𝓝 0) := by
  have h : logb a =o[atTop] (fun x => x^r) := by
    change (fun x => log x / log a) =o[atTop] _
    simpa [Real.logb,div_eq_mul_inv,mul_comm] using (isLittleO_log_rpow_atTop p).const_mul_left (log a)⁻¹
  exact ⟨h,h.tendsto_div_nhds_zero⟩

-- 160:62-79 example VanishingPowerLog | Positive power times log tends to zero from the right.
theorem example_3_2_32 (a : ℝ) {r : ℝ} (p : 0 < r) :
    (fun x : ℝ => x^r*logb a x) =o[𝓝[>] 0] (1 : ℝ → ℝ) := by
  apply p158_l44.mpr
  have h := ((example_3_2_31 a p).2.comp tendsto_inv_nhdsGT_zero).neg
  rw [neg_zero] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  simp [Real.inv_rpow (show 0 ≤ x from le_of_lt hx),logb_inv,div_eq_mul_inv,mul_comm]

-- 160:80-82 definition BigOh | Convert the bounded-factor characterization, allowing zeros.
theorem definition_3_2_23 : f =O[L] g ↔ ∃ u : X → ℝ, localBound L u ∧ f =ᶠ[L] u*g := by
  rw [isBigO_iff_exists_eq_mul]
  refine exists_congr fun u => and_congr_left fun _ => ?_
  constructor
  · rintro ⟨c,t⟩
    have v : ∀ᶠ x in L, ‖u x‖ ≤ c := t
    exact ⟨c+1,v.mono fun x hx => by rw [Real.norm_eq_abs] at hx; linarith⟩
  rintro ⟨c,t⟩
  exact ⟨c,show ∀ᶠ x in L, ‖u x‖ ≤ c from t.mono fun x hx => by simpa using hx.le⟩

-- 161:4-4 claim BigOhOne | Big-oh of one is eventual boundedness.
theorem p161_l04 : f =O[L] (1 : X → ℝ) ↔ localBound L f := by
  rw [definition_3_2_23]
  simp only [mul_one]
  constructor
  · rintro ⟨u,⟨M,t⟩,w⟩
    refine ⟨M,?_⟩
    filter_upwards [t,w] with x p h; rwa [h]
  exact fun k => ⟨f,k,.rfl⟩

-- 161:5-6 example LinearEnvelope | The reciprocal plus sine coefficient is eventually bounded by two.
theorem example_3_2_33 : (fun x : ℝ => (1/x+sin x)*x) =O[infinityBase] id := by
  refine definition_3_2_23.mpr ⟨fun x => 1/x+sin x,⟨2,?_⟩,.rfl⟩
  apply infinityTest.mpr
  refine ⟨1,fun x h => ?_⟩
  have t : |1/x| < 1 := by rw [abs_div,abs_one,div_lt_iff₀ (by linarith)]; linarith
  linarith [abs_add_le (1/x) (sin x),abs_sin_le_one x]

-- 161:7-8 definition ComparableGrowth | Same order means mutual domination.
abbrev definition_3_2_24 (l : Filter X) (u v : X → ℝ) := u =O[l] v ∧ v =O[l] u

-- 161:11-30 claim ComparableBounds | Simultaneous upper and positive lower constants, reversible by reciprocal scaling.
theorem p161_l11 : definition_3_2_24 L f g ↔ ∃ a > 0, ∃ b > 0,
    ∀ᶠ x in L, a*|g x| ≤ |f x| ∧ |f x| ≤ b*|g x| := by
  constructor
  · rintro ⟨k,t⟩
    obtain ⟨b,q,u⟩ := k.exists_pos
    obtain ⟨c,p,v⟩ := t.exists_pos
    refine ⟨c⁻¹,by positivity,b,q,?_⟩
    filter_upwards [u.bound,v.bound] with x l r
    simpa [inv_mul_le_iff₀ p] using And.intro r l
  rintro ⟨a,p,b,q,h⟩
  refine ⟨IsBigO.of_bound b ?_,IsBigO.of_bound a⁻¹ ?_⟩
  · exact h.mono fun _ u => by simpa using u.2
  filter_upwards [h] with x v
  rw [Real.norm_eq_abs,Real.norm_eq_abs,le_inv_mul_iff₀ p]
  exact v.1

-- 161:9-10 example OscillatingOrders | A shift by two stays comparable; the shift by one vanishes on an unbounded progression.
theorem example_3_2_34 :
    definition_3_2_24 infinityBase (fun x => (2+sin x)*x) id ∧
    ¬definition_3_2_24 infinityBase (fun x => (1+sin x)*x) id := by
  refine ⟨p161_l11.mpr ⟨1,one_pos,3,by norm_num,.of_forall fun x => ?_⟩,?_⟩
  · have v := neg_one_le_sin x
    rw [id,abs_mul,abs_of_pos (by linarith : 0 < 2+sin x)]
    exact ⟨mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _),
      mul_le_mul_of_nonneg_right (by linarith [sin_le_one x]) (abs_nonneg _)⟩
  intro h
  obtain ⟨a,p,b,_,w⟩ := p161_l11.mp h
  obtain ⟨c,hc⟩ := infinityTest.mp w
  have t : Tendsto (fun n : ℕ => -(π/2)+n*(2*π)) atTop atTop :=
    tendsto_atTop_add_const_left _ _ (tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity))
  obtain ⟨n,r⟩ := (t.eventually (eventually_gt_atTop (max c 0))).exists
  obtain ⟨u,v⟩ := max_lt_iff.mp r
  have bad := (hc _ (u.trans_le (le_abs_self _))).1
  simp [Real.sin_add_nat_mul_two_pi,abs_of_pos v] at bad
  exact (mul_pos p v).not_ge bad

-- 161:31-36 definition AsymptoticEquivalence | The multiplier tends to one; no division at zeros is required.
theorem definition_3_2_25 : f ~[L] g ↔ ∃ u : X → ℝ, Tendsto u L (𝓝 1) ∧ f =ᶠ[L] u*g :=
  by simpa only [exists_prop] using (isEquivalent_iff_exists_eq_mul (u := f) (v := g) (l := L))

-- 161:37-81 claim EquivalenceLaws | Reflexive, symmetric and transitive on germs.
theorem p161_l37 (l : Filter X) : Equivalence (fun u v : X → ℝ => u ~[l] v) :=
  ⟨fun _ => .refl,fun k => k.symm,fun u v => u.trans v⟩

-- 162:4-11 claim EquivalenceError | The difference is little-oh and the absolute relative error vanishes.
theorem p162_l04 : f ~[L] g ↔ (f-g) =o[L] g ∧
    Tendsto (fun x => |(f x-g x)/g x|) L (𝓝 0) :=
  ⟨fun k => ⟨k.isLittleO,by simpa using k.isLittleO.tendsto_div_nhds_zero.abs⟩,fun k => k.1⟩

-- 162:12-23 example RelativeNotAbsolute | The absolute difference escapes despite a vanishing reciprocal relative error.
theorem example_3_2_35 : (fun x : ℝ => x^2+x) ~[infinityBase] (fun x => x^2) ∧
    Tendsto (fun x : ℝ => |(x^2+x)-x^2|) infinityBase atTop ∧
    ∀ x : ℝ, |((x^2+x)-x^2)/x^2| = 1/|x| := by
  refine ⟨?_,?_,?_⟩
  · apply isEquivalent_of_tendsto_one
    have t := (tendsto_nhdsWithin_iff.mp farInv).1.const_add 1
    rw [add_zero] at t
    exact t.congr' (farNe.mono fun x h => by simp only [Pi.div_apply]; field_simp <;> ring)
  · apply tendsto_atTop.mpr
    intro c; exact infinityTest.mpr ⟨c,fun x k => by simpa using k.le⟩
  intro x
  by_cases k : x = 0
  · simp [k]
  rw [add_sub_cancel_left,abs_div,abs_pow]; field_simp

-- 158:12-22 claim QuadraticAtInfinity | The oscillatory summand does not change quadratic leading growth.
theorem p158_l12 : (fun x : ℝ => x^2+x+wave x) ~[infinityBase] (fun x => x^2) := by
  have t := (tendsto_nhdsWithin_iff.mp farInv).1
  have u : Tendsto (fun x : ℝ => (1/x)^2*wave x) infinityBase (𝓝 0) :=
    proposition_3_2_2_c (by simpa [p133_l78] using t.pow 2)
      ⟨2,.of_forall fun x => (abs_sin_le_one _).trans_lt (by norm_num)⟩
  apply isEquivalent_of_tendsto_one
  have v := (t.const_add 1).add u
  simp only [add_zero] at v
  exact v.congr' (farNe.mono fun x h => by simp only [Pi.div_apply]; field_simp <;> ring)

-- 158:16-22 counterexample OscillationRelativeFailure | The wave has arbitrarily small positive zeros where the polynomial is nonzero.
theorem p158_l16_obstruction : ¬ ((fun x : ℝ => x^2+x+wave x) ~[𝓝[≠] 0] wave) := by
  intro h
  obtain ⟨u,_,e⟩ := h.exists_eq_mul
  obtain ⟨n,k⟩ := ((probeLimit 0).eventually e).exists
  have p : 0 < probe 0 n := by have := rank_pos n; unfold probe; positivity
  simp only [Pi.mul_apply,waveValue (show -π ≤ 0 by linarith [pi_pos]),sin_zero,mul_zero] at k
  nlinarith

-- 158:16-22 correction OscillationAbsoluteError | The additive discrepancy does vanish at zero.
theorem p158_l16_corrected : Tendsto (fun x : ℝ => x^2+x+wave x-wave x) (𝓝[≠] 0) (𝓝 0) := by
  have t : Tendsto id (𝓝[≠] (0:ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  simpa using (t.pow 2).add t

-- 162:24-34 claim PrimeLawForm | The little-oh formulation and relative statement of the prime number law coincide.
theorem example_3_2_36_form :
    ((fun x : ℝ => (Nat.primeCounting ⌊x⌋₊ : ℝ)) ~[atTop] (fun x => x/log x)) ↔
    Tendsto (fun x : ℝ => (Nat.primeCounting ⌊x⌋₊ : ℝ)/(x/log x)) atTop (𝓝 1) := by
  apply isEquivalent_iff_tendsto_one
  filter_upwards [eventually_gt_atTop (1:ℝ)] with x p
  exact (div_pos (by linarith) (log_pos p)).ne'

abbrev PrimeCountDiverges := @p157_l38
abbrev Ultimately := @definition_3_2_18
abbrev LittleOh := @definition_3_2_19
abbrev SquareAtZero := @example_3_2_24
abbrev SquareAtInfinity := @example_3_2_25
abbrev LittleOhOne := @p158_l44
abbrev HigherInfinitesimal := @definition_3_2_20
abbrev InverseSquareOrder := @example_3_2_26
abbrev InfiniteFunction := @definition_3_2_21
abbrev HigherInfinity := @definition_3_2_22
abbrev TwoHigherInfinities := @example_3_2_27
abbrev ExponentialBeatsIntegerPowers := @example_3_2_28
abbrev ExponentialBeatsRealPowers := @example_3_2_29
abbrev WrongSubstitutionSide := @p160_l11_obstruction
abbrev ExponentialFlatness := @example_3_2_30
abbrev PowersBeatLogs := @example_3_2_31
abbrev VanishingPowerLog := @example_3_2_32
abbrev BigOh := @definition_3_2_23
abbrev BigOhOne := @p161_l04
abbrev LinearEnvelope := @example_3_2_33
abbrev ComparableGrowth := @definition_3_2_24
abbrev ComparableBounds := @p161_l11
abbrev OscillatingOrders := @example_3_2_34
abbrev AsymptoticEquivalence := @definition_3_2_25
abbrev EquivalenceLaws := @p161_l37
abbrev EquivalenceError := @p162_l04
abbrev RelativeNotAbsolute := @example_3_2_35
abbrev QuadraticAtInfinity := @p158_l12
abbrev OscillationRelativeFailure := @p158_l16_obstruction
abbrev OscillationAbsoluteError := @p158_l16_corrected
abbrev PrimeLawForm := @example_3_2_36_form

end
end Zorich.MathematicalAnalysis1.Chapter03
