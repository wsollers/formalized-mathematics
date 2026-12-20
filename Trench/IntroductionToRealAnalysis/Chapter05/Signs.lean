import Trench.IntroductionToRealAnalysis.Chapter05.Taylor

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter05
open Set Filter Metric Real
open scoped Topology
open Lebl.BasicAnalysis2.Chapter08 (axis part HasPartial)
variable {n k : ℕ} {f : E n → ℝ} {x : E n}

def p362_l55 (k : ℕ) (p : E n → ℝ) :=
  0 < k ∧ ∃ a : (Fin n → ℕ) → ℝ,
    (∃ r ∈ Finset.univ.piAntidiag k, a r ≠ 0) ∧
    ∀ v, p v = ∑ r ∈ Finset.univ.piAntidiag k, a r * ∏ i, v i ^ r i

def p363_l06 (p : E n → ℝ) : Prop := (∀ v, 0 ≤ p v) ∨ ∀ v, p v ≤ 0

def p363_l07 (p : E n → ℝ) := ∀ v, v ≠ 0 → 0 < p v

abbrev positiveForm (p : E n → ℝ) := p363_l07 p

theorem p363_l08 (p : E n → ℝ) :
    (positiveForm (-p) ↔ ∀ v, v ≠ 0 → p v < 0) ∧
    ((∀ v, 0 ≤ (-p) v) ↔ ∀ v, p v ≤ 0) := by
  simp [positiveForm,p363_l07]

theorem scales (k : ℕ) (f : E n → ℝ) (x v : E n) (t : ℝ) :
    definition_5_4_7 k f x (t • v) = t^k * definition_5_4_7 k f x v := by
  induction k generalizing f with
  | zero => simp [definition_5_4_7]
  | succ k ih =>
    simp only [definition_5_4_7,ih,PiLp.smul_apply,smul_eq_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _; ring

theorem continuousForm (k : ℕ) (f : E n → ℝ) (x : E n) :
    Continuous (definition_5_4_7 k f x) := by
  induction k generalizing f with
  | zero => simp [definition_5_4_7,continuous_const]
  | succ k ih =>
    change Continuous (fun v => ∑ i, definition_5_4_7 k (slice f i) x v * v i)
    exact continuous_finsetSum _ fun i _ => (ih _).mul (by fun_prop)

theorem p363_l05 {p : E n → ℝ} (h : 0 < k)
    (s : ∀ v (t : ℝ), p (t • v) = t^k*p v) (a : ∃ v, p v ≠ 0) :
    p 0 = 0 ∧ (∀ v, p (-v) = (-1:ℝ)^k*p v) ∧ (Odd k → ¬p363_l06 p) := by
  obtain ⟨v,hv⟩ := a
  have r (u) : p (-u) = (-1:ℝ)^k*p u := by simpa using s u (-1)
  refine ⟨by simpa [zero_pow h.ne'] using s v 0,r,?_⟩
  intro o w
  have e := r v; rw [o.neg_one_pow] at e
  rcases w with l|l <;> exact hv (by linarith [l v,l (-v)])

theorem example_5_4_10 :
    let p := fun z : E 3 => z 0^2+z 1^2+z 2^2+z 0*z 1+z 0*z 2+z 1*z 2
    let q := fun z : E 3 => z 0^2+z 1^2+z 2^2+2*z 0*z 1
    let r := fun z : E 3 => z 0^2-z 1^2+z 2^2
    positiveForm p ∧ (∀ z, z ≠ 0 → -p z < 0) ∧ (∀ z, 0 ≤ q z ∧ -q z ≤ 0) ∧
      q !₂[1,-1,0] = 0 ∧ ¬p363_l06 r := by
  intro p q r
  have a : positiveForm p := by
    intro z hz
    have h := sq_pos_of_pos (norm_pos_iff.mpr hz)
    rw [sq3] at h
    unfold p; nlinarith [sq_nonneg (z 0+z 1+z 2)]
  refine ⟨a,fun _ h => neg_lt_zero.mpr (a _ h),fun z => ?_,by norm_num [q,Matrix.cons_val_two],?_⟩
  · unfold q; constructor <;> nlinarith [sq_nonneg (z 0+z 1)]
  · rintro (h|h)
    · have := h !₂[0,1,0]; norm_num [r,Matrix.cons_val_two] at this
    · have := h !₂[1,0,0]; norm_num [r,Matrix.cons_val_two] at this

theorem p363_l29_counterexample :
    (fun z : E 3 => z 0^2-z 1^2+z 2^2) !₂[0,1,0] = -1 := by norm_num [Matrix.cons_val_two]

abbrev p363_l35 := @IsLocalExtr.fderiv_eq_zero

theorem exercise_5_4_19 [NeZero n] {p : E n → ℝ} (hk : 0 < k) (c : Continuous p)
    (s : ∀ v (t : ℝ), p (t • v) = t^k*p v) (h : positiveForm p) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ v, ρ*‖v‖^k ≤ p v := by
  have a : (sphere (0:E n) 1).Nonempty := ⟨axis 0,by simp [axis,mem_sphere]⟩
  obtain ⟨v,hv,m⟩ := (isCompact_sphere (0:E n) 1).exists_isMinOn a c.continuousOn
  refine ⟨p v,h v (by intro e; simp [e,mem_sphere] at hv),fun z => ?_⟩
  by_cases e : z = 0
  · simpa [e,zero_pow hk.ne'] using (s z 0).ge
  have q := norm_pos_iff.mpr e
  have r : ‖z‖⁻¹ • z ∈ sphere (0:E n) 1 := by
    simp [mem_sphere,norm_smul,abs_of_pos q,q.ne']
  have b := mul_le_mul_of_nonneg_left (m r) (pow_nonneg q.le k)
  rw [← s (‖z‖⁻¹ • z),smul_inv_smul₀ q.ne',mul_comm] at b
  exact b

def leading (f : E n → ℝ) (k : ℕ) (x : E n) (v : E n) :=
  definition_5_4_7 k f x v / (k.factorial:ℝ)

def Peano (f : E n → ℝ) (p : E n → ℝ) (k : ℕ) (x : E n) :=
  Tendsto (fun y => (f y-f x-p (y-x))/‖y-x‖^k) (𝓝[≠] x) (𝓝 0)

theorem p364_l25 [NeZero n] (h : ∀ᶠ z in 𝓝 x, through k f z)
    (c : leaves (fun g => ContinuousAt g x) (k+1) f)
    (v : ∀ j, 0 < j → j ≤ k → ∀ u, definition_5_4_7 j f x u = 0) :
    Peano f (leading f (k+1) x) (k+1) x := by
  have a (y) : p361_l57 f (k+1) x y = f x+leading f (k+1) x (y-x) := by
    rw [p361_l57,Finset.sum_range_succ,Finset.sum_range_succ']
    rw [Finset.sum_eq_zero (fun i hi => by
      rw [v (i+1) (by omega) (Finset.mem_range.mp hi),zero_div])]
    simp [definition_5_4_7,leading]
  simpa only [Peano,a,sub_add_eq_sub_sub] using theorem_5_4_9 h c

theorem p364_l35 {p : E n → ℝ} (hk : 0 < k) (e : Peano f p k x)
    (s : ∀ v (t : ℝ), p (t • v) = t^k*p v) (u : E n) :
    Tendsto (fun t : ℝ => (f (x+t • u)-f x)/t^k) (𝓝[≠] 0) (𝓝 (p u)) := by
  by_cases a : u = 0
  · have z : p 0 = 0 := by simpa [zero_pow hk.ne'] using s u 0
    simp [a,z]
  have b : Tendsto (fun t : ℝ => x+t • u) (𝓝[≠] 0) (𝓝[≠] x) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa [path] using! ((pathDeriv x u 0).continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds (s := {(0:ℝ)}ᶜ)))
    · exact (eventually_mem_set.mpr self_mem_nhdsWithin).mono fun t ht h =>
        smul_ne_zero (show t ≠ 0 from ht) a (add_eq_left.mp h)
  unfold Peano at e
  have l := ((e.comp b).norm.mul_const (‖u‖^k))
  rw [norm_zero,zero_mul] at l
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply l.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have q : t ≠ 0 := ht
  simp only [Function.comp_apply,add_sub_cancel_left,s,norm_smul,Real.norm_eq_abs,mul_pow]
  rw [div_sub' (pow_ne_zero k q),abs_div,abs_div,abs_pow,
    abs_of_nonneg (by positivity : 0 ≤ |t|^k*‖u‖^k)]
  field_simp [norm_ne_zero_iff.mpr a] <;> ring

theorem p364_l69_corrected {p : E n → ℝ} (hk : 0 < k) (e : Peano f p k x)
    (s : ∀ v (t : ℝ), p (t • v) = t^k*p v) {u v : E n} (a : 0 < p u) (b : p v < 0) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, f x < f (x+t • u) ∧ f (x+t • v) < f x := by
  have r (z : E n) := (p364_l35 hk e s z).mono_left (nhdsGT_le_nhdsNE 0)
  filter_upwards [self_mem_nhdsWithin,(r u).eventually (lt_mem_nhds a),
    (r v).eventually (gt_mem_nhds b)] with t ht l m
  have h := pow_pos (show 0 < t from ht) k
  exact ⟨sub_pos.mp (by simpa using (lt_div_iff₀ h).mp l),
    sub_neg.mp (by simpa using (div_lt_iff₀ h).mp m)⟩

theorem p364_l69_counterexample :
    let g := fun z : E 2 => z 0^3
    let u : E 2 := !₂[1,0]
    Peano g g 3 0 ∧ (∀ z (t : ℝ), g (t • z) = t^3*g z) ∧
    0 < g u ∧ g (-u) < 0 ∧ ∀ t : ℝ, t < 0 → g (t • u) < g 0 ∧ g 0 < g (t • (-u)) := by
  intro g u
  refine ⟨by simpa [Peano,g] using
    (tendsto_const_nhds (x := (0:ℝ)) (f := 𝓝[≠] (0:E 2))),
    fun z t => by simp [g,mul_pow],by norm_num [g,u],by norm_num [g,u],fun t ht => ?_⟩
  have h : 0 < (-t)^3 := pow_pos (neg_pos.mpr ht) _
  norm_num [g,u] at h ⊢
  constructor <;> linarith

theorem p365_l20_corrected {p : E n → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (e : Peano f p k x) (r : ∀ v, ρ*‖v‖^k ≤ p v) :
    ∀ᶠ y in 𝓝[≠] x, ρ/2*‖y-x‖^k < f y-f x := by
  unfold Peano at e
  filter_upwards [e.eventually (lt_mem_nhds (neg_lt_zero.mpr (half_pos hρ))),
    self_mem_nhdsWithin] with y hy a
  have b := (lt_div_iff₀ (pow_pos (norm_pos_iff.mpr
    (sub_ne_zero.mpr (show y ≠ x from a))) k)).mp hy
  linarith [r (y-x)]

theorem p365_l20_counterexample (ρ : ℝ) (hk : 0 < k) (f : E n → ℝ) (x : E n) :
    ¬ ρ/2*‖x-x‖^k < f x-f x := by simp [zero_pow hk.ne']

theorem minOfForm [NeZero n] {p : E n → ℝ} (hk : 0 < k) (e : Peano f p k x)
    (s : ∀ v (t : ℝ), p (t • v) = t^k*p v) (c : Continuous p) (h : positiveForm p) :
    IsLocalMin f x := by
  obtain ⟨ρ,hρ,r⟩ := exercise_5_4_19 hk c s h
  have b := p365_l20_corrected hρ e r
  rw [eventually_nhdsWithin_iff] at b
  filter_upwards [b] with y hy
  by_cases a : y = x
  · exact le_of_eq (congrArg f a.symm)
  exact sub_nonneg.mp (le_trans (by positivity) (hy a).le)

theorem exercise_5_4_20 [NeZero n] {p : E n → ℝ} (hk : 0 < k) (e : Peano f p k x)
    (s : ∀ v (t : ℝ), p (t • v) = t^k*p v) (c : Continuous p) (h : positiveForm (-p)) :
    IsLocalMax f x := by
  have w : Peano (-f) (-p) k x := by
    unfold Peano at *
    rw [← neg_zero]
    apply e.neg.congr'; exact Eventually.of_forall fun y => by simp; ring
  have a := minOfForm hk w (fun v t => by simp [s]) c.neg h
  exact a.mono fun y hy => neg_le_neg_iff.mp hy

theorem theorem_5_4_10 [NeZero n] (a : 1 ≤ k) (h : ∀ᶠ z in 𝓝 x, through k f z)
    (c : leaves (fun g => ContinuousAt g x) (k+1) f)
    (v : ∀ j, 0 < j → j ≤ k → ∀ u, definition_5_4_7 j f x u = 0)
    (w : ∃ u, definition_5_4_7 (k+1) f x u ≠ 0) :
    let p := definition_5_4_7 (k+1) f x
    (IsLocalExtr f x → p363_l06 p ∧ ¬Odd (k+1)) ∧
      (positiveForm p → IsLocalMin f x) ∧ (positiveForm (-p) → IsLocalMax f x) := by
  intro p
  have b := p364_l25 h c v
  let q := leading f (k+1) x
  have s (u) (t : ℝ) : q (t • u) = t^(k+1)*q u := by
    simp only [q,leading,scales]; ring
  have d : Continuous q := (continuousForm _ _ _).div_const _
  have rayRight (z : E n) :
      Tendsto (fun t : ℝ => (f (x+t • z)-f x)/t^(k+1)) (𝓝[>] 0) (𝓝 (q z)) :=
    (p364_l35 (Nat.succ_pos k) b s z).mono_left
      (nhdsWithin_mono _ (fun _ ht => (mem_Ioi.mp ht).ne'))
  have fp : 0 < ((k+1).factorial:ℝ) := by positivity
  have j := p363_l05 (Nat.succ_pos k) (scales (k+1) f x) w
  refine ⟨fun l => ?_,fun u => minOfForm (Nat.succ_pos k) b s d
    (fun z hz => div_pos (u z hz) fp),fun u => exercise_5_4_20 (Nat.succ_pos k) b s d ?_⟩
  · have m : p363_l06 p := by
      rcases l with l|l
      · left; intro z; by_cases hz : z = 0
        · exact (hz ▸ j.1).ge
        suffices e : 0 ≤ q z by simpa using (le_div_iff₀ fp).mp e
        apply ge_of_tendsto (rayRight z)
        have u : Tendsto (path x z) (𝓝[>] 0) (𝓝 x) := by
          simpa [path] using! ((pathDeriv x z 0).continuousAt.tendsto.mono_left
            (nhdsWithin_le_nhds (s := Ioi 0)))
        filter_upwards [self_mem_nhdsWithin,u.eventually l] with t ht lt
        exact div_nonneg (sub_nonneg.mpr lt) (pow_nonneg (show 0 < t from ht).le _)
      · right; intro z; by_cases hz : z = 0
        · exact (hz ▸ j.1).le
        suffices e : q z ≤ 0 by simpa using (div_le_iff₀ fp).mp e
        apply le_of_tendsto (rayRight z)
        have u : Tendsto (path x z) (𝓝[>] 0) (𝓝 x) := by
          simpa [path] using! ((pathDeriv x z 0).continuousAt.tendsto.mono_left
            (nhdsWithin_le_nhds (s := Ioi 0)))
        filter_upwards [self_mem_nhdsWithin,u.eventually l] with t ht lt
        exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr lt) (pow_nonneg (show 0 < t from ht).le _)
    exact ⟨m,fun o => j.2.2 o m⟩
  · intro z hz; change 0 < -(p z/((k+1).factorial:ℝ))
    rw [← neg_div]; exact div_pos (u z hz) fp

abbrev HomogeneousPolynomialInTheDisplacement := @p362_l55 -- 362:55-363:4
abbrev SemidefiniteEitherWay := @p363_l06 -- 363:6-9
abbrev PositiveAwayFromTheCenter := @p363_l07 -- 363:6-7
abbrev NegativeSignsByReflection := @p363_l08 -- 363:8-9
abbrev VanishingReflectionAndOddSignChange := @p363_l05 -- 363:5-12
abbrev DefiniteFlatAndIndefiniteQuadratics := @example_5_4_10 -- 363:13-34
abbrev NegativeSecondBasisValue := @p363_l29_counterexample -- 363:29-34
abbrev StationaryDifferential := @p363_l35 -- 363:35-40
abbrev LowerBoundFromTheUnitSphere := @exercise_5_4_19 -- 369:5-10
abbrev FirstNonzeroTermControlsError := @p364_l25 -- 364:25-34
abbrev LeadingCoefficientOnEveryLine := @p364_l35 -- 364:35-56
abbrev OppositeSignsAlongPositiveRays := @p364_l69_corrected -- 364:57-69
abbrev CubicSignsReverseOnNegativeRays := @p364_l69_counterexample -- 364:57-69
abbrev StrictGrowthOnThePuncturedBall := @p365_l20_corrected -- 365:3-23
abbrev StrictGrowthCannotIncludeTheBase := @p365_l20_counterexample -- 365:19-23
abbrev NegativeLeadingFormGivesMaximum := @exercise_5_4_20 -- 369:11-12
abbrev LeadingFormTest := @theorem_5_4_10 -- 364:3-365:26

end Trench.IntroductionToRealAnalysis.Chapter05
