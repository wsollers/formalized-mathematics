import Lebl.TastyBitsOfSeveralComplexVariables.Chapter01.Graphs

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter01
open Set Metric Function Filter Complex
open scoped Topology

private def curve (k : ℕ) : Set (Space 2) := {z | z 0 ^ 2 = z 1 ^ k}

private lemma regular_off_zero {k : ℕ} (hk : 0 < k) {a} (ha : a ∈ curve k) (hn : a ≠ 0) :
    p042_l43 (curve k) a := by
  have h : a 0 ≠ 0 := by
    intro he
    have h' : a 1 ^ k = 0 := (show a 0^2 = a 1^k from ha).symm.trans (by simp [he])
    have e := eq_zero_of_pow_eq_zero h'
    apply hn
    funext i; fin_cases i <;> simp [he,e]
  let f := fun z : Space 2 => z 0 ^ 2 - z 1 ^ k
  have hf : definition_1_1_2 univ f := of_joint isOpen_univ (by unfold f; fun_prop)
  refine graph_of_auxiliary isOpen_univ hf hf (mem_univ _) (sub_eq_zero.mpr ha)
    (fun _ _ => id) (fun _ _ => sub_eq_zero.symm) (i := 0) ?_
  rw [(p015_l36 hf (mem_univ a) 0).1]
  have hd : HasDerivAt (slice f a 0) (2 * a 0) (a 0) := by
    unfold slice; simpa [f,update_of_ne,Pi.pow_def] using! ((hasDerivAt_id' (a 0)).pow 2).sub_const (a 1 ^ k)
  rw [hd.deriv]; exact mul_ne_zero (by norm_num) h

private lemma branch_conflict {X : Set (Space 2)} {i : Fin 2} {V : Set (Space 2)} {W : Set ℂ}
    {g : Space 2 → ℂ} (hv : V ∈ 𝓝 0) (hw : W ∈ 𝓝 0)
    (he : ∀ x ∈ V, ∀ t ∈ W, update x i t ∈ X ↔ t = g x)
    (x : ℂ → Space 2) (u v : ℂ → ℂ)
    (hx : Tendsto x (𝓝 0) (𝓝 0)) (hu : Tendsto u (𝓝 0) (𝓝 0)) (hv' : Tendsto v (𝓝 0) (𝓝 0))
    (h : ∀ t, t ≠ 0 → update (x t) i (u t) ∈ X ∧ update (x t) i (v t) ∈ X ∧ u t ≠ v t) :
    False := by
  obtain ⟨t,ht,ht',hu',hv''⟩ := ((eventually_mem_set.mpr (self_mem_nhdsWithin :
    {0}ᶜ ∈ 𝓝[≠] (0:ℂ))).and (((hx.eventually (eventually_mem_set.mpr hv)).and
      ((hu.eventually (eventually_mem_set.mpr hw)).and (hv'.eventually
        (eventually_mem_set.mpr hw)))).filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨e,e',hne⟩ := h t ht
  exact hne (((he _ ht' _ hu').mp e).trans ((he _ ht' _ hv'').mp e').symm)

private lemma multiple_branches {k : ℕ} (hk : 0 < k) {w : ℂ} (hw : w^k = 1) (hn : w ≠ 1) :
    ¬ p042_l43 (curve k) 0 := by
  rintro ⟨_,i,g,V,W,hV,hW,ha,hb,_,_,he⟩
  have h0 := hV.mem_nhds ha
  have h1 : W ∈ 𝓝 (0:ℂ) := hW.mem_nhds hb
  have ht (j : ℕ) (hj : 0 < j) : Tendsto (fun t : ℂ => t^j) (𝓝 0) (𝓝 0) := by
    simpa [hj.ne'] using (tendsto_id (x := 𝓝 (0:ℂ))).pow j
  have hs := ht 2 (by decide)
  have ht' := ht k hk
  fin_cases i
  · refine branch_conflict h0 h1 he (fun t => ![0,t^2]) (fun t => t^k)
      (fun t => -t^k) (tendsto_pi_nhds.mpr ?_) ht' (by simpa using ht'.neg) ?_
    · intro i; fin_cases i
      · exact tendsto_const_nhds
      · exact hs
    · intro t h
      have hne : t^k ≠ -t^k := by
        intro e
        have : 2*t^k = (0:ℂ) := by linear_combination e
        exact mul_ne_zero (by norm_num) (pow_ne_zero _ h) this
      refine ⟨?_,?_,hne⟩ <;> simp [curve,update_of_ne,← pow_mul,Nat.mul_comm]
  · refine branch_conflict h0 h1 he (fun t => ![t^k,0]) (fun t => t^2)
      (fun t => w*t^2) (tendsto_pi_nhds.mpr ?_) hs (by simpa using hs.const_mul w) ?_
    · intro i; fin_cases i
      · exact ht'
      · exact tendsto_const_nhds
    · intro t h
      refine ⟨?_,?_,fun e => hn (mul_right_cancel₀ (pow_ne_zero 2 h)
        (e.symm.trans (one_mul _).symm))⟩ <;>
        simp [curve,update_of_ne,mul_pow,hw,← pow_mul,Nat.mul_comm]

theorem example_1_6_3 (a : Space 2) :
    p042_l43 {z | z 0 ^ 2 = z 1 ^ 2} a ↔ (a 0 = a 1 ∨ a 0 = -a 1) ∧ a ≠ 0 := by
  have eq : a ∈ curve 2 ↔ a 0 = a 1 ∨ a 0 = -a 1 := sq_eq_sq_iff_eq_or_eq_neg
  exact ⟨fun h => ⟨eq.mp h.1,fun e => multiple_branches (k := 2) (by decide)
    (w := -1) (by norm_num) (by norm_num) (e ▸ h)⟩,fun h =>
      regular_off_zero (by decide) (eq.mpr h.1) h.2⟩
abbrev CrossingRegularPoints := example_1_6_3

theorem p043_l18 (x y : ℂ) :
    ((x^2-y^2)^2 = 0 ↔ x^2 = y^2) ∧
      (x^2 = y^2 → HasDerivAt (fun t => (t^2-y^2)^2) 0 x ∧
        HasDerivAt (fun t => (x^2-t^2)^2) 0 y) := by
  refine ⟨by simp [sub_eq_zero],fun h => ⟨?_,?_⟩⟩
  · convert! (((hasDerivAt_id' x).pow 2).sub_const (y^2)).pow 2 using 1 <;> norm_num [Pi.pow_apply,sub_eq_zero.mpr h,h]
  · convert! (((hasDerivAt_id' y).pow 2).const_sub (x^2)).pow 2 using 1 <;> norm_num [Pi.pow_apply,sub_eq_zero.mpr h,h]
abbrev DoubledCrossingGradient := p043_l18

theorem p043_l28 (x y : ℂ) :
    ((x-y)^2*(x+y) = 0 ↔ x^2 = y^2) ∧
    HasDerivAt (fun t => (t-y)^2*(t+y)) ((x-y)*(3*x+y)) x ∧
    HasDerivAt (fun t => (x-t)^2*(x+t)) (-(x-y)*(x+3*y)) y := by
  refine ⟨by rw [show x^2 = y^2 ↔ x^2 - y^2 = 0 from sub_eq_zero.symm,
    sq_sub_sq]; simp [mul_eq_zero,or_comm],?_,?_⟩
  · convert! (((hasDerivAt_id' x).sub_const y).pow 2).mul
      ((hasDerivAt_id' x).add_const y) using 1 <;> norm_num [Pi.pow_def,Pi.mul_def] <;> ring
  · convert! (((hasDerivAt_id' y).const_sub x).pow 2).mul
      ((hasDerivAt_id' y).const_add x) using 1 <;> norm_num [Pi.pow_def,Pi.mul_def] <;> ring
abbrev OneRepeatedBranch := p043_l28

theorem example_1_6_4 :
    (∀ x y : ℝ, x^2 + y^2 = 0 ↔ x = 0 ∧ y = 0) ∧
    ¬ ∃ g : ℝ → ℝ, ∀ᶠ t in 𝓝 (0:ℝ), t^2 + (g t)^2 = 0 := by
  have e (x y : ℝ) : x^2 + y^2 = 0 ↔ x = 0 ∧ y = 0 := by
    constructor
    · intro h; constructor <;> nlinarith [sq_nonneg x,sq_nonneg y]
    · rintro ⟨rfl,rfl⟩; norm_num
  refine ⟨e,?_⟩
  rintro ⟨g,h⟩
  obtain ⟨t,ht,he⟩ := ((eventually_mem_set.mpr (self_mem_nhdsWithin :
    {0}ᶜ ∈ 𝓝[≠] (0:ℝ))).and (h.filter_mono nhdsWithin_le_nhds)).exists
  exact ht ((e t _).mp he).1
abbrev RealZeroNotGraph := example_1_6_4

theorem exercise_1_6_4 (a : Space 2) :
    p042_l43 {z | z 0 ^ 2 = z 1 ^ 3} a ↔ a 0 ^ 2 = a 1 ^ 3 ∧ a ≠ 0 := by
  let w := ((Real.sqrt 3 : ℂ) * I - 1)/2
  have hw : w^3 = 1 := by
    have e : (Real.sqrt 3 : ℂ)^2 = 3 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
    have h : ((Real.sqrt 3 : ℂ) * I)^2 = -3 := by rw [mul_pow,e,I_sq]; ring
    unfold w; linear_combination (((Real.sqrt 3 : ℂ)*I - 3)/8) * h
  have hn : w ≠ 1 := by
    intro e
    have he := (div_eq_iff (by norm_num : (2:ℂ) ≠ 0)).mp e
    have := congrArg re he
    norm_num at this
  refine ⟨fun h => ⟨h.1,fun e => multiple_branches (by decide) hw hn (e ▸ h)⟩,
    fun h => regular_off_zero (k := 3) (by decide) h.1 h.2⟩
abbrev CuspRegularPoints := exercise_1_6_4

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter01
