import Lebl.BasicAnalysis1.Chapter03.ContinuityExercises
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Compact

noncomputable section
namespace Lebl.BasicAnalysis1.Chapter03
open Set Filter Real
open scoped Topology
variable {f : ℝ → ℝ} {S : Set ℝ} {a b c y : ℝ}

def p130_l09 (f : ℝ → ℝ) (S : Set ℝ) := ∃ B : ℝ, ∀ x ∈ S, |f x| ≤ B
abbrev BoundedOn := p130_l09
theorem lemma_3_3_1 (h : ContinuousOn f (Icc a b)) : BoundedOn f (Icc a b) := by
  obtain ⟨B,k⟩ := (isCompact_Icc.image_of_continuousOn h.abs).bddAbove
  exact ⟨B,fun _ hx => k (mem_image_of_mem _ hx)⟩
abbrev CompactIntervalBound := @lemma_3_3_1
def p130_l58 (f : ℝ → ℝ) (S : Set ℝ) (c : ℝ) := c ∈ S ∧ IsMinOn f S c
abbrev MinimumAt := p130_l58
def p130_l61 (f : ℝ → ℝ) (S : Set ℝ) (c : ℝ) := c ∈ S ∧ IsMaxOn f S c
abbrev MaximumAt := p130_l61
theorem theorem_3_3_2 (e : a ≤ b) (h : ContinuousOn f (Icc a b)) :
    (∃ x, MinimumAt f (Icc a b) x) ∧ ∃ y, MaximumAt f (Icc a b) y :=
  ⟨isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr e) h,
   isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr e) h⟩
abbrev ExtremeValues := @theorem_3_3_2
theorem p131_l13 (e : a ≤ b) (h : ContinuousOn f (Icc a b)) :
    ∃ x ∈ Icc a b, ∃ y ∈ Icc a b, f x = sInf (f '' Icc a b) ∧ f y = sSup (f '' Icc a b) := by
  obtain ⟨⟨x,m,u⟩,⟨y,n,v⟩⟩ := theorem_3_3_2 e h
  exact ⟨x,m,y,n,(u.isGLB m).csInf_eq ((nonempty_Icc.mpr e).image f) |>.symm,
    (v.isLUB n).csSup_eq ((nonempty_Icc.mpr e).image f) |>.symm⟩
abbrev AttainedImageBounds := @p131_l13
theorem example_3_3_3 :
    let p := fun x : ℝ => x^2+1
    MinimumAt p (Icc (-1) 2) 0 ∧ p 0 = 1 ∧ MaximumAt p (Icc (-1) 2) 2 ∧ p 2 = 5 ∧
    ¬MaximumAt p (Icc (-10) 10) 2 ∧ MaximumAt p (Icc (-10) 10) 10 ∧
    MaximumAt p (Icc (-10) 10) (-10) := by
  simp only [MinimumAt,MaximumAt,p130_l58,p130_l61,isMinOn_iff,isMaxOn_iff]
  refine ⟨⟨by norm_num,fun x _ => by nlinarith [sq_nonneg x]⟩,by norm_num,
    ⟨by norm_num,fun x h => by nlinarith [h.1,h.2]⟩,by norm_num,
    fun h => ?_,⟨by norm_num,?_⟩,⟨by norm_num,?_⟩⟩
  · have := h.2 10 (by norm_num); norm_num at this
  all_goals intro x h; nlinarith [h.1,h.2]
abbrev QuadraticExtremaByDomain := example_3_3_3
theorem example_3_3_4 : Continuous (id : ℝ → ℝ) ∧
    ∀ x : ℝ, ¬MinimumAt id univ x ∧ ¬MaximumAt id univ x :=
  ⟨continuous_id,fun x => ⟨fun h => (sub_lt_self x zero_lt_one).not_ge
    (isMinOn_iff.mp h.2 (x-1) trivial),fun h => (lt_add_of_pos_right x zero_lt_one).not_ge
    (isMaxOn_iff.mp h.2 (x+1) trivial)⟩⟩
abbrev IdentityLacksExtrema := example_3_3_4

abbrev invFun (x : ℝ) := 1/x
theorem invHigh (B : ℝ) : ∃ x ∈ Ioo 0 1, B < invFun x := by
  let C := max B 1 + 1
  have v : 1 < C := by unfold C; linarith [le_max_right B 1]
  have p : 0 < C := zero_lt_one.trans v
  exact ⟨1/C,⟨one_div_pos.mpr p,(div_lt_iff₀ p).mpr (by linarith)⟩,
    by simp [invFun]; unfold C; linarith [le_max_left B 1]⟩
theorem example_3_3_5 : ContinuousOn invFun (Ioo 0 1) ∧ ¬IsClosed (Ioo (0:ℝ) 1) ∧
    Tendsto invFun (𝓝[>] 0) atTop ∧ Limit (Ioo 0 1) invFun 1 1 ∧
    ∀ x ∈ Ioo (0:ℝ) 1, 1 < invFun x ∧ ¬IsMinOn invFun (Ioo 0 1) x ∧
      ¬IsMaxOn invFun (Ioo 0 1) x := by
  refine ⟨example_3_2_3.mono fun x h => h.1,?_,by unfold invFun; simpa [one_div] using
    (tendsto_inv_nhdsGT_zero (𝕜 := ℝ)),?_,?_⟩
  · intro h
    exact (lt_irrefl (0:ℝ)) (clusterClosed h (p113_l20.mpr ⟨le_rfl,zero_le_one⟩) (Subset.refl _)).1
  · unfold invFun; simpa [Limit,Pi.div_def] using! (tendsto_const_nhds (x := (1:ℝ))).div
      (show Tendsto id (punct (Ioo 0 1) 1) (𝓝 1) from tendsto_id.mono_left nhdsWithin_le_nhds)
      one_ne_zero
  intro x h
  obtain ⟨y,l,r⟩ := exists_between h.2
  obtain ⟨z,m,k⟩ := invHigh (invFun x)
  exact ⟨(lt_div_iff₀ h.1).mpr (by simpa using h.2),
    fun t => (one_div_lt_one_div_of_lt h.1 l).not_ge (isMinOn_iff.mp t y ⟨h.1.trans l,r⟩),
    fun t => k.not_ge (isMaxOn_iff.mp t z m)⟩
abbrev ReciprocalOpenInterval := example_3_3_5
theorem example_3_3_6 : invFun 0 = 0 ∧ ¬ContinuousWithinAt invFun (Icc 0 1) 0 ∧
    ¬∃ x, MaximumAt invFun (Icc 0 1) x := by
  refine ⟨by simp [invFun],?_,?_⟩
  · intro h
    have u : ContinuousOn invFun (Icc 0 1) := by
      intro x m
      rcases m.1.eq_or_lt with rfl|e
      · exact h
      exact continuousWithinAt_const.div continuousWithinAt_id e.ne'
    obtain ⟨B,k⟩ := lemma_3_3_1 u
    obtain ⟨x,m,v⟩ := invHigh B
    exact v.not_ge ((le_abs_self _).trans (k x (Ioo_subset_Icc_self m)))
  · rintro ⟨x,_,h⟩
    obtain ⟨y,m,v⟩ := invHigh (invFun x)
    exact v.not_ge (isMaxOn_iff.mp h y (Ioo_subset_Icc_self m))
abbrev FilledReciprocalHasNoMaximum := example_3_3_6

def bisect (f : ℝ → ℝ) (a b : ℝ) : ℕ → ℝ × ℝ
  | 0 => (a,b)
  | n+1 =>
    let p := bisect f a b n
    let m := (p.1+p.2)/2
    if 0 ≤ f m then (p.1,m) else (m,p.2)

theorem p132_l21 (ab : a < b) (u : f a < 0) (v : 0 < f b) :
    let l := fun n => (bisect f a b n).1
    let r := fun n => (bisect f a b n).2
    Monotone l ∧ Antitone r ∧ ∀ n, a ≤ l n ∧ l n < r n ∧ r n ≤ b ∧
      f (l n) < 0 ∧ 0 ≤ f (r n) ∧ r n-l n = (b-a)/2^n := by
  let l := fun n => (bisect f a b n).1
  let r := fun n => (bisect f a b n).2
  have step (n) : (l (n+1),r (n+1)) = if 0 ≤ f ((l n+r n)/2)
      then (l n,(l n+r n)/2) else ((l n+r n)/2,r n) := by simp [l,r,bisect]
  have inv (n) : a ≤ l n ∧ l n < r n ∧ r n ≤ b ∧
      f (l n) < 0 ∧ 0 ≤ f (r n) ∧ r n-l n = (b-a)/2^n := by
    induction n with
    | zero => exact ⟨le_rfl,ab,le_rfl,u,v.le,by simp [l,r,bisect]⟩
    | succ n ih =>
      obtain ⟨w,x,y,z,k,t⟩ := ih
      have e := step n
      rw [pow_succ,← div_div]
      split at e <;> simp only [Prod.mk.injEq] at e <;> rw [e.1,e.2] <;>
        refine ⟨by linarith,by linarith,by linarith,by linarith,by linarith,?_⟩ <;>
        rw [← t] <;> ring
  refine ⟨monotone_nat_of_le_succ ?_,antitone_nat_of_succ_le ?_,inv⟩
  all_goals
    intro n
    have h := (inv n).2.1
    have e := step n
    split at e <;> simp only [Prod.mk.injEq] at e <;> linarith [e.1,e.2]
abbrev BisectionInvariants := @p132_l21

theorem p133_l14 (ab : a < b) (h : ContinuousOn f (Icc a b)) (u : f a < 0) (v : 0 < f b) :
    ∃ x ∈ Ioo a b, f x = 0 ∧
      Tendsto (fun n => (bisect f a b n).1) atTop (𝓝 x) ∧
      Tendsto (fun n => (bisect f a b n).2) atTop (𝓝 x) := by
  let l := fun n => (bisect f a b n).1
  let r := fun n => (bisect f a b n).2
  obtain ⟨m,_,k⟩ := p132_l21 ab u v
  have ml (n) : l n ∈ Icc a b := ⟨(k n).1,(k n).2.1.le.trans (k n).2.2.1⟩
  have mr (n) : r n ∈ Icc a b := ⟨(k n).1.trans (k n).2.1.le,(k n).2.2.1⟩
  let x := ⨆ n, l n
  have t : Tendsto l atTop (𝓝 x) := tendsto_atTop_ciSup m ⟨b,by
    rintro _ ⟨i,rfl⟩; exact (ml i).2⟩
  have d : Tendsto (fun n => r n-l n) atTop (𝓝 0) := by
    have e (n) : r n-l n = (b-a)/2^n := (k n).2.2.2.2.2
    simp_rw [e,div_eq_mul_inv,← inv_pow]
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 2⁻¹)
      (by norm_num)).const_mul (b-a)
  have s : Tendsto r atTop (𝓝 x) := by simpa using d.add t
  have mx := isClosed_Icc.mem_of_tendsto t (Eventually.of_forall ml)
  have z : f x = 0 := le_antisymm
    (le_of_tendsto (withinSeq.mp (h x mx) l ml t)
      (Eventually.of_forall fun n => (k n).2.2.2.1.le))
    (ge_of_tendsto (withinSeq.mp (h x mx) r mr s)
      (Eventually.of_forall fun n => (k n).2.2.2.2.1))
  exact ⟨x,⟨mx.1.lt_of_ne (fun e => u.ne ((congrArg f e).trans z)),mx.2.lt_of_ne (fun e => v.ne (z.symm.trans (congrArg f e)))⟩,z,t,s⟩
abbrev BisectionConverges := @p133_l14
theorem lemma_3_3_7 (ab : a < b) (h : ContinuousOn f (Icc a b)) (u : f a < 0) (v : 0 < f b) :
    ∃ x ∈ Ioo a b, f x = 0 := by
  obtain ⟨x,m,z,_⟩ := p133_l14 ab h u v
  exact ⟨x,m,z⟩
abbrev SignChangeRoot := @lemma_3_3_7
def BetweenValues (a b y : ℝ) := a < y ∧ y < b ∨ b < y ∧ y < a
theorem theorem_3_3_8 (e : a < b) (u : ContinuousOn f (Icc a b)) (k : BetweenValues (f a) (f b) y) :
    ∃ x ∈ Ioo a b, f x = y :=
  k.elim (fun h => intermediate_value_Ioo e.le u h) (fun h => intermediate_value_Ioo' e.le u h)
abbrev IntermediateValue := @theorem_3_3_8
theorem p133_l39 (s : Icc a b ⊆ S) (u : ContinuousOn f S) : ContinuousOn f (Icc a b) := u.mono s
abbrev RestrictToBracket := @p133_l39

def cubic (x : ℝ) := x^3-2*x^2+x-1
theorem example_3_3_9 : cubic 1 = -1 ∧ cubic 2 = 1 ∧ cubic 1.5 = -0.625 ∧
    cubic 1.75 = -0.015625 ∧ cubic 1.875 = 0.435546875 ∧
    ∃ x ∈ Ioo 1.75485 1.75495, x ∈ Ioo 1 2 ∧ x ∈ Ioo 1.5 2 ∧
      x ∈ Ioo 1.75 2 ∧ x ∈ Ioo 1.75 1.875 ∧ cubic x = 0 := by
  have h : Continuous cubic :=
    ((continuous_id.pow 3 |>.sub (continuous_const.mul (continuous_id.pow 2))).add
      continuous_id).sub continuous_const
  obtain ⟨x,⟨l,r⟩,z⟩ := lemma_3_3_7 (by norm_num : (1.75485:ℝ)<1.75495) h.continuousOn
    (by norm_num [cubic]) (by norm_num [cubic])
  refine ⟨by norm_num [cubic],by norm_num [cubic],by norm_num [cubic],by norm_num [cubic],
    by norm_num [cubic],x,⟨l,r⟩,?_,?_,?_,?_,z⟩ <;> constructor <;> linarith
abbrev CubicRootBracket := example_3_3_9
theorem p134_l15 (ab : a < b) (h : ContinuousOn f (Icc a b)) (u : f a < 0) (v : 0 < f b)
    {ε : ℝ} (e : 0 < ε) : ∃ x ∈ Ioo a b, f x = 0 ∧ ∃ N, ∀ n ≥ N,
      |(bisect f a b n).1-x| < ε ∧ |(bisect f a b n).2-x| < ε := by
  obtain ⟨x,m,z,t,s⟩ := p133_l14 ab h u v
  exact ⟨x,m,z,by simpa [Real.dist_eq] using eventually_atTop.mp ((Metric.tendsto_nhds.mp t ε e).and (Metric.tendsto_nhds.mp s ε e))⟩
abbrev FiniteBisectionAccuracy := @p134_l15
theorem p134_l19 : ∃ f : ℝ → ℝ, Continuous f ∧ f (-2) < 0 ∧ 0 < f 2 ∧
    ∃ x ∈ Ioo (-2) 2, ∃ y ∈ Ioo (-2) 2, x ≠ y ∧ f x = 0 ∧ f y = 0 :=
  ⟨fun x => x^3-x,(continuous_id.pow 3).sub continuous_id,by norm_num,by norm_num,
    0,by norm_num,1,by norm_num,by norm_num,by norm_num,by norm_num⟩
abbrev RootNotUnique := p134_l19
theorem p134_l22 (x : ℝ) : x^2+1 ≠ 0 := by positivity
abbrev RootlessEvenQuadratic := p134_l22

end Lebl.BasicAnalysis1.Chapter03
