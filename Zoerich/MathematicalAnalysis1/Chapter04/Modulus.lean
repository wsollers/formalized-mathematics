import Zoerich.MathematicalAnalysis1.Chapter04.Uniform

namespace Zoerich.MathematicalAnalysis1.Chapter04
noncomputable section
open Filter Topology Set Real
open scoped ENNReal
variable {f g : ℝ → ℝ} {E : Set ℝ} {a b r s x y : ℝ}

-- 189:26-35 definition Modulus | Take an extended supremum over pairs at strictly smaller distance.
def exercise_4_2_8 (f : ℝ → ℝ) (E : Set ℝ) (r : ℝ) : ℝ≥0∞ :=
  ⨆ x ∈ E, ⨆ y ∈ E, ⨆ (_ : |x-y| < r), ENNReal.ofReal |f x-f y|

local notation "ω" => exercise_4_2_8
def atZero (f : ℝ → ℝ) (E : Set ℝ) := ⨅ r : ℝ, ⨅ (_ : 0 < r), ω f E r

lemma modPair (f : ℝ → ℝ) (i : x ∈ E) (j : y ∈ E) (d : |x-y| < r) :
    ENNReal.ofReal |f x-f y| ≤ ω f E r :=
  le_iSup_of_le x (le_iSup_of_le i (le_iSup_of_le y (le_iSup_of_le j (le_iSup_of_le d le_rfl))))

lemma modBound {M : ℝ≥0∞} (k : ∀ x ∈ E, ∀ y ∈ E, |x-y| < r →
    ENNReal.ofReal |f x-f y| ≤ M) : ω f E r ≤ M :=
  iSup_le fun x => iSup_le fun i => iSup_le fun y => iSup_le fun j => iSup_le (k x i y j)

lemma modMono (f : ℝ → ℝ) (E : Set ℝ) : Monotone (ω f E) :=
  fun _ _ h => modBound fun _ i _ j k => modPair f i j (k.trans_le h)

-- 189:37-38 exercise ModulusLimit | The nonnegative monotone modulus has a right limit, possibly infinite.
theorem exercise_4_2_8_a (f : ℝ → ℝ) (E : Set ℝ) : (∀ r, 0 ≤ ω f E r) ∧
    Monotone (ω f E) ∧ Tendsto (ω f E) (𝓝[>] 0) (𝓝 (atZero f E)) := by
  refine ⟨fun _ => bot_le,modMono f E,tendsto_order.mpr ⟨fun u k => ?_,fun v k => ?_⟩⟩
  · filter_upwards [self_mem_nhdsWithin] with r hr using
      k.trans_le (iInf_le_of_le r (iInf_le _ hr))
  simp only [atZero,iInf_lt_iff] at k
  obtain ⟨r,p,q⟩ := k
  filter_upwards [Ioo_mem_nhdsGT p] with s hs using ((modMono f E) hs.2.le).trans_lt q

-- 189:52-52 notation ModulusAtZero | The zero argument is assigned the right limit, not the supremum of an empty test.
def p189_l52 (f : ℝ → ℝ) (E : Set ℝ) (r : ℝ) := if r = 0 then atZero f E else ω f E r

-- 189:39-40 exercise NearZeroBound | All nearby pairs lie strictly below the limiting modulus plus any positive tolerance.
theorem exercise_4_2_8_b (f : ℝ → ℝ) (E : Set ℝ) {ε : ℝ} (p : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ E, ∀ y ∈ E, |x-y| < δ →
      ENNReal.ofReal |f x-f y| < atZero f E + ENNReal.ofReal ε := by
  by_cases k : atZero f E = ∞
  · exact ⟨1,one_pos,fun _ _ _ _ _ => by simp [k]⟩
  have q : atZero f E < atZero f E + ENNReal.ofReal ε :=
    ENNReal.lt_add_right k (ENNReal.ofReal_pos.mpr p).ne'
  have t := (exercise_4_2_8_a f E).2.2.eventually (gt_mem_nhds q)
  obtain ⟨δ,i,j⟩ := ((show ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ from self_mem_nhdsWithin).and t).exists
  exact ⟨δ,i,fun _ h _ k d => (modPair f h k d).trans_lt j⟩

-- 189:41-43 exercise SubadditiveModulus | Split the segment in the radius ratio; all choices of endpoints are covered.
theorem exercise_4_2_8_c (f : ℝ → ℝ) (h : OrdConnected E) (p : 0 < r) (q : 0 < s) :
    ω f E (r+s) ≤ ω f E r + ω f E s := by
  apply modBound
  intro x i y j d
  let z := (s*x+r*y)/(r+s)
  have t := add_pos p q
  have k : z ∈ E := by
    apply h.uIcc_subset i j
    rw [uIcc,mem_Icc]
    constructor
    · apply (le_div_iff₀ t).mpr
      nlinarith [min_le_left x y,min_le_right x y]
    apply (div_le_iff₀ t).mpr
    nlinarith [le_max_left x y,le_max_right x y]
  have u : |x-z| < r := by
    rw [show x-z = r*(x-y)/(r+s) by unfold z; field_simp; ring,abs_div,
      abs_mul,abs_of_pos p,abs_of_pos t,div_lt_iff₀ t]
    exact mul_lt_mul_of_pos_left d p
  have v : |z-y| < s := by
    rw [show z-y = s*(x-y)/(r+s) by unfold z; field_simp; ring,abs_div,
      abs_mul,abs_of_pos q,abs_of_pos t,div_lt_iff₀ t]
    exact mul_lt_mul_of_pos_left d q
  refine (ENNReal.ofReal_le_ofReal (abs_sub_le (f x) (f z) (f y))).trans ?_
  rw [ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
  exact add_le_add (modPair f i k u) (modPair f k j v)

-- 189:44-45 exercise IdentityModulus | A supremum, not a maximum, recovers the strict radius.
theorem exercise_4_2_8_d_id (p : 0 < r) : ω id univ r = ENNReal.ofReal r := by
  apply le_antisymm (modBound fun x _ y _ d => ENNReal.ofReal_le_ofReal d.le)
  by_contra! k
  have n := ne_top_of_lt k
  have t := ENNReal.toReal_lt_toReal n ENNReal.ofReal_ne_top |>.mpr k
  rw [ENNReal.toReal_ofReal p.le] at t
  obtain ⟨x,i,j⟩ := exists_between t
  have u := ENNReal.toReal_nonneg.trans i.le
  have v := modPair id (mem_univ x) (mem_univ 0) (by simpa [abs_of_nonneg u] using j : |x-0| < r)
  have w := ENNReal.toReal_mono n v
  exact i.not_ge (by simpa [abs_of_nonneg u,ENNReal.toReal_ofReal u] using w)

-- 189:44-45 exercise ChirpModulus | Half-turn separation at large square phases realizes the full diameter at every scale.
theorem exercise_4_2_8_d_sin (p : 0 < r) : ω (fun x : ℝ => sin (x^2)) univ r = 2 := by
  apply le_antisymm
  · apply modBound
    intro x _ y _ _
    have k : |sin (x^2)-sin (y^2)| ≤ 2 :=
      (abs_sub _ _).trans (by linarith [abs_sin_le_one (x^2),abs_sin_le_one (y^2)])
    simpa using ENNReal.ofReal_le_ofReal k
  let z := fun n : ℕ => π/2+n*(2*π)
  have t : Tendsto z atTop atTop := tendsto_atTop_add_const_left _ _
    (tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity))
  have q (n) : 0 ≤ z n := by unfold z; positivity
  obtain ⟨n,i⟩ := (Metric.tendsto_nhds.mp (rootGap t q pi_pos).1 r p).exists
  have d : |√(z n+π) - √(z n)| < r := by simpa [Real.dist_eq] using i
  have k := modPair (fun x : ℝ => sin (x^2)) (mem_univ _) (mem_univ _) d
  have e : sin (z n) = 1 := by unfold z; rw [sin_add_nat_mul_two_pi,sin_pi_div_two]
  norm_num [sq_sqrt (q n),sq_sqrt (add_nonneg (q n) pi_pos.le),sin_add_pi,e] at k
  exact k

-- 189:46-46 exercise ModulusCriterion | Uniform continuity is equivalent to a zero right limit.
theorem exercise_4_2_8_e : UniformContinuousOn f E ↔ atZero f E = 0 := by
  constructor
  · intro h
    by_contra n
    obtain ⟨b,u,v⟩ := exists_between (pos_iff_ne_zero.mpr n : 0 < atZero f E)
    obtain ⟨r,p,k⟩ := definition_4_2_1.mp h b.toReal
      (ENNReal.toReal_pos u.ne' (ne_top_of_lt v))
    apply v.not_ge
    refine (iInf_le_of_le r (iInf_le _ p) : atZero f E ≤ ω f E r).trans ?_
    exact modBound fun x i y j d => (ENNReal.ofReal_le_ofReal (k x i y j d).le).trans_eq
      (ENNReal.ofReal_toReal (ne_top_of_lt v))
  intro e
  apply definition_4_2_1.mpr
  intro ε p
  obtain ⟨δ,q,k⟩ := exercise_4_2_8_b f E p
  rw [e,zero_add] at k
  exact ⟨δ,q,fun x i y j d => lt_of_not_ge fun w => (k x i y j d).not_ge
    (ENNReal.ofReal_le_ofReal w)⟩

-- 189:47-49 definition SupDistance | For bounded functions on an inhabited set use the real supremum of absolute errors.
def exercise_4_2_9_distance (E : Set ℝ) (f g : ℝ → ℝ) := sSup ((fun x => |f x-g x|) '' E)

-- 189:49-51 exercise AttainedDistance | A continuous pair on a closed interval attains its distance.
theorem exercise_4_2_9 (p : a ≤ b) (h : ContinuousOn f (Icc a b)) (k : ContinuousOn g (Icc a b)) :
    ∃ x ∈ Icc a b, exercise_4_2_9_distance (Icc a b) f g = |f x-g x| :=
  isCompact_Icc.exists_sSup_image_eq (nonempty_Icc.mpr p) (h.sub k).abs

-- 189:51-51 counterexample UnattainedDistance | Reset the identity at one; the supremum is no longer attained.
theorem exercise_4_2_9_counterexample :
    let u := fun x : ℝ => if x = 1 then 0 else x
    let E := Icc (0:ℝ) 1
    (∀ x ∈ E, |u x| ≤ 1) ∧ ∀ x ∈ E, |u x-0| < exercise_4_2_9_distance E u (fun _ => 0) := by
  intro u E
  have h (x : ℝ) (i : x ∈ E) : |u x| < 1 := by
    unfold u; split
    · norm_num
    next e => rw [abs_of_nonneg i.1]; exact i.2.lt_of_ne e
  refine ⟨fun x i => (h x i).le,fun x i => ?_⟩
  obtain ⟨y,j,k⟩ := exists_between (h x i)
  have t := (abs_nonneg _).trans j.le
  have q : BddAbove ((fun x => |u x-0|) '' E) := by
    refine ⟨1,?_⟩
    rintro _ ⟨z,w,rfl⟩; simpa using (h z w).le
  exact lt_of_lt_of_le (by simpa using j : |u x-0| < y)
    (le_csSup q ⟨y,⟨t,k.le⟩,by simp [u,k.ne,abs_of_nonneg t]⟩)

abbrev Modulus := @exercise_4_2_8
abbrev ModulusLimit := @exercise_4_2_8_a
abbrev ModulusAtZero := @p189_l52
abbrev NearZeroBound := @exercise_4_2_8_b
abbrev SubadditiveModulus := @exercise_4_2_8_c
abbrev IdentityModulus := @exercise_4_2_8_d_id
abbrev ChirpModulus := @exercise_4_2_8_d_sin
abbrev ModulusCriterion := @exercise_4_2_8_e
abbrev SupDistance := @exercise_4_2_9_distance
abbrev AttainedDistance := @exercise_4_2_9
abbrev UnattainedDistance := @exercise_4_2_9_counterexample

end
end Zoerich.MathematicalAnalysis1.Chapter04
