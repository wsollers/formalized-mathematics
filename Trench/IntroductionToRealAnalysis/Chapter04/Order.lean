import Trench.IntroductionToRealAnalysis.Chapter04.Forward

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter04
open Filter Set Real Lebl.BasicAnalysis1.Chapter02
open scoped Topology
open Bruckner.ElementaryRealAnalysis.Chapter03.Rearrange
variable {x y : ℕ → ℝ} {a b : ℝ}

-- @234:31-235:58 GrowingSquareEnumeration
abbrev p234_l31_square := Bruckner.ElementaryRealAnalysis.Chapter03.p208_l06

-- @235:59-236:43 EveryProductEnumerationCriterion
theorem theorem_4_3_27 (t : OrderedSum x a) (u : OrderedSum y b)
    (p : ∃ i, x i ≠ 0) (q : ∃ j, y j ≠ 0) :
    ((∀ e : ℕ ≃ ℕ × ℕ, OrderedSum (p234_l31 x y e) (a*b)) ↔ absolute x ∧ absolute y) ∧
    (absolute x → absolute y → ∀ e, absolute (p234_l31 x y e)) := by
  have h (v : absolute x) (w : absolute y) (e : ℕ ≃ ℕ × ℕ) :=
    Bruckner.ElementaryRealAnalysis.Chapter03.p207_l89 (unconditional v t) (unconditional w u) e
  refine ⟨⟨fun k => ?_,fun ⟨v,w⟩ e => (h v w e).1⟩,fun v w e =>
    ⟨_,(h v w e).2.1.tendsto_sum_nat⟩⟩
  let e := Nat.pairEquiv.symm
  have m : absolute (p234_l31 x y e) :=
    (Bruckner.ElementaryRealAnalysis.Chapter03.p196_l26 _).mp
      ⟨a*b,fun σ => k (σ.trans e)⟩
  have s : Summable (fun z : ℕ × ℕ => x z.1*y z.2) :=
    e.summable_iff.mp (absoluteBridge.mp m)
  obtain ⟨i,hi⟩ := p
  obtain ⟨j,hj⟩ := q
  have l := (s.comp_injective (show Function.Injective (fun k : ℕ => (k,j)) from
    fun _ _ z => congrArg Prod.fst z)).mul_right (y j)⁻¹
  have r := (s.comp_injective (show Function.Injective (fun k : ℕ => (i,k)) from
    fun _ _ z => congrArg Prod.snd z)).mul_left (x i)⁻¹
  exact ⟨absoluteBridge.mpr (by simpa [Function.comp_def,mul_assoc,hj] using l),
    absoluteBridge.mpr (by simpa [Function.comp_def,← mul_assoc,hi] using r)⟩

-- @243:9-22 PairedAlternatingHarmonicIdentity
theorem exercise_4_3_33 :
    OrderedSum (fun n => (-1:ℝ)^n/idx n) (log 2) ∧
    OrderedSum (fun n => 1/(idx n*(2*idx n-1))) (2*log 2) := by
  have h : OrderedSum (fun n => (-1:ℝ)^n/idx n) (log 2) :=
    Bruckner.ElementaryRealAnalysis.Chapter03.exercise_3_8_3_premise
  let k := fun n : ℕ => 2*n
  let f := fun n => (-1:ℝ)^n/idx n
  have t : OrderedSum (block f k) (log 2) := by
    unfold OrderedSum definition_2_5_1
    rw [blockSum k rfl]; exact h.comp oddsStrict.tendsto_atTop
  refine ⟨h,?_⟩
  convert scaleOrdered 2 t using 1
  ext n
  unfold block k
  rw [show 2*(n+1) = 2*n+1+1 by omega,remark_2_5_3,remark_2_5_3]
  simp [f,idx,pow_succ,pow_mul]
  have e : (0:ℝ) < 2*((n:ℝ)+1)-1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  field_simp; ring

-- @243:23-35 ThreeResidueIdentityWithUnitFirstWeight
theorem exercise_4_3_34_corrected
    (e : ∀ i, x (3*i) = 1/(3*(i:ℝ)+1) ∧ x (3*i+1) = -2/(3*(i:ℝ)+2) ∧
      x (3*i+2) = 1/(3*(i:ℝ)+3)) :
    ∃ s, OrderedSum (fun i => 1/(idx i*(3*(i:ℝ)+1)*(3*i+2))) s ∧ OrderedSum x (2/3*s) := by
  let f := fun i : ℕ => 1/(idx i*(3*(i:ℝ)+1)*(3*i+2))
  have v : Summable f := by
    apply Summable.of_nonneg_of_le (fun i => by unfold f idx; positivity) _
      (show Summable (fun i => 1/(idx i)^2) by
        rw [show (fun i => 1 / idx i ^ 2) = pTerm 2 by funext i; simp [pTerm]]
        exact (nonnegBridge (fun i => (show 0 ≤ pTerm (2:ℝ) i by
          unfold pTerm idx; positivity))).mp ((proposition_2_5_17 _).mpr (by norm_num)))
    intro i
    apply one_div_le_one_div_of_le (pow_pos (idxPos _) _)
    unfold idx
    nlinarith [Nat.cast_nonneg (α := ℝ) i,sq_nonneg (i:ℝ),show 0 ≤ (i:ℝ)^3 by positivity]
  let k := fun n : ℕ => 3*n
  have m : block x k = fun n => 2/3*f n := by
    ext n
    unfold block k
    rw [show 3*(n+1) = 3*n+2+1 by omega,remark_2_5_3,remark_2_5_3,remark_2_5_3,
      (e n).1,(e n).2.1,(e n).2.2]
    unfold f idx; field_simp; ring
  have t := scaleOrdered (2/3) v.hasSum.tendsto_sum_nat
  rw [← m] at t
  unfold OrderedSum definition_2_5_1 at t
  rw [blockSum k rfl] at t
  have z (j : ℝ) : Lim (fun n => 1/(3*(n:ℝ)+j)) 0 := by
    apply tendsto_const_nhds.div_atTop
    exact tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num))
  refine ⟨_,v.hasSum.tendsto_sum_nat,definition_2_1_2.mpr fun ε p => ?_⟩
  have h : Lim (fun n => prefixSum x (3*n+1)) (2/3*∑' i, f i) := by
    simpa [remark_2_5_3,e,k,Function.comp_def] using t.add (z 1)
  have l : Lim (fun n => prefixSum x (3*n+2)) (2/3*∑' i, f i) := by
    simpa [remark_2_5_3,e,div_eq_mul_inv] using h.add ((z 2).const_mul (-2))
  obtain ⟨N,H⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp t ε p).and
    ((Metric.tendsto_nhds.mp h ε p).and (Metric.tendsto_nhds.mp l ε p)))
  refine ⟨3*N,fun n hn => ?_⟩
  obtain ⟨u,v,w⟩ := H (n/3) (by omega)
  simp only [Real.dist_eq,Function.comp_apply,k] at u v w
  rcases (show n = 3*(n/3) ∨ n = 3*(n/3)+1 ∨ n = 3*(n/3)+2 by omega) with a|a|a
  · rwa [a]
  · rwa [a]
  · rwa [a]

-- @243:23-35 MissingFirstResidueChangesTheSum
theorem exercise_4_3_34_counterexample :
    ∃ (y : ℕ → ℝ) (s : ℝ), (∀ i, y (3*i+2) = 1/(3*(i:ℝ)+3) ∧
      y (3*i+3) = 1/(3*(i:ℝ)+4) ∧ y (3*i+1) = -2/(3*(i:ℝ)+2)) ∧
      OrderedSum (fun i => 1/(idx i*(3*(i:ℝ)+1)*(3*i+2))) s ∧
      OrderedSum y (2/3*s-1) ∧ ¬OrderedSum y (2/3*s) := by
  let x := fun i : ℕ => (if i%3 = 1 then (-2:ℝ) else 1)/idx i
  have w (i : ℕ) : x (3*i) = 1/(3*(i:ℝ)+1) ∧ x (3*i+1) = -2/(3*(i:ℝ)+2) ∧
      x (3*i+2) = 1/(3*(i:ℝ)+3) := by
    simp [x,idx,show (3*i+1)%3 = 1 by omega,show (3*i+2)%3 = 2 by omega]
    <;> ring_nf <;> simp
  obtain ⟨s,a,b⟩ := exercise_4_3_34_corrected w
  let z := fun i : ℕ => if i = 0 then (-1:ℝ) else 0
  have t : OrderedSum z (-1) := by
    simpa [prefixSum,z] using p212_l03 (x := z) 1 (fun i hi => if_neg (by omega))
  have e := addOrdered b t
  rw [← sub_eq_add_neg] at e
  refine ⟨_,s,fun i => ?_,a,e,fun k => ?_⟩
  · have d := (w (i+1)).1
    rw [show 3*(i+1) = 3*i+3 by omega,Nat.cast_add,Nat.cast_one,
      show 3*((i:ℝ)+1)+1 = 3*i+4 by ring] at d
    simp [z,d,(w i).2.1,(w i).2.2]
  linarith [theorem_4_3_2 e k]

lemma permTendsto (σ : Equiv.Perm ℕ) : Tendsto σ atTop atTop := by
  rw [← Nat.cofinite_eq_atTop]
  exact σ.injective.tendsto_cofinite

-- @243:42-44 ReorderDivergentSeriesToFiniteLimit
theorem exercise_4_3_37 (d : ¬seriesConv x) :
    (∃ σ : Equiv.Perm ℕ, seriesConv (x ∘ σ)) ↔
    Lim x 0 ∧ ¬Summable (pos x) ∧ ¬Summable (neg x) := by
  constructor
  · rintro ⟨σ,s,t⟩
    have k : ¬absolute (x ∘ σ) := fun h =>
      d (summableOrdered (σ.summable_iff.mp (absoluteBridge.mp h)))
    obtain ⟨p,q,u⟩ := Bruckner.ElementaryRealAnalysis.Chapter03.p198_l27 t k
    exact ⟨by simpa [Function.comp_def] using u.comp (permTendsto σ.symm),
      mt σ.summable_iff.mpr p,mt σ.summable_iff.mpr q⟩
  · rintro ⟨t,p,q⟩
    obtain ⟨w⟩ := twoLevels p q (fun _ => 0) (fun _ => 0)
    obtain ⟨l,u⟩ := traceLimits t w (le_refl ((0:ℝ) : EReal)) tendsto_const_nhds tendsto_const_nhds
    exact ⟨w.σ,0,EReal.tendsto_coe.mp (theorem_4_1_12.mpr ⟨u,l⟩)⟩

lemma positiveAndNegative (x : ℕ → ℝ) (n) :
    prefixSum x n = prefixSum (pos x) n - prefixSum (neg x) n := by
  unfold prefixSum
  rw [← Finset.sum_sub_distrib,diff]

-- @243:45-47 PositiveInfinityInEveryOrder
theorem exercise_4_3_38 :
    (∀ σ : Equiv.Perm ℕ, Tendsto (prefixSum (x ∘ σ)) atTop atTop) ↔
    ¬Summable (pos x) ∧ Summable (neg x) := by
  constructor
  · intro t
    have u : Tendsto (prefixSum x) atTop atTop := t (Equiv.refl _)
    have h : ¬Summable (pos x) := by
      intro s
      apply not_tendsto_atTop_of_tendsto_nhds s.hasSum.tendsto_sum_nat
      apply tendsto_atTop_mono _ u
      intro n
      exact Finset.sum_le_sum fun _ _ => le_max_left _ _
    refine ⟨h,by_contra fun k => ?_⟩
    let y := fun n => -x n
    have a : ¬Summable (pos y) := k
    have b : ¬Summable (neg y) := by rw [show neg y = pos x by funext i; simp [neg,y,pos]]; exact h
    obtain ⟨σ,H⟩ := toTop a b
    obtain ⟨n,l,r⟩ := ((H.eventually (eventually_gt_atTop 0)).and
      ((t σ).eventually (eventually_gt_atTop 0))).exists
    change 0 < ∑ i ∈ Finset.range n, -x (σ i) at l
    rw [Finset.sum_neg_distrib] at l
    exact (neg_pos.mp l).not_ge r.le
  · rintro ⟨p,q⟩ σ
    have s : Summable (neg (x ∘ σ)) := σ.summable_iff.mpr q
    have u := (not_summable_iff_tendsto_nat_atTop_of_nonneg
      (f := pos (x ∘ σ)) (fun _ => le_max_right _ _)).mp (fun a => p ((σ.summable_iff (f := pos x)).mp a))
    have v : Lim (prefixSum (neg (x ∘ σ))) (∑' i, neg (x ∘ σ) i) := s.hasSum.tendsto_sum_nat
    refine tendsto_atTop.mpr fun b => ?_
    filter_upwards [u.eventually (eventually_ge_atTop (b+(∑' i, neg (x ∘ σ) i)+1)),
      v.eventually (gt_mem_nhds (lt_add_one _))] with n hn k
    rw [positiveAndNegative]
    change b+(∑' i, neg (x ∘ σ) i)+1 ≤ prefixSum (pos (x ∘ σ)) n at hn
    linarith

abbrev GrowingSquareEnumeration := @p234_l31_square -- 234:31-235:58
abbrev EveryProductEnumerationCriterion := @theorem_4_3_27 -- 235:59-236:43
abbrev PairedAlternatingHarmonicIdentity := @exercise_4_3_33 -- 243:9-22
abbrev ThreeResidueIdentityWithUnitFirstWeight := @exercise_4_3_34_corrected -- 243:23-35
abbrev MissingFirstResidueChangesTheSum := @exercise_4_3_34_counterexample -- 243:23-35
abbrev ReorderDivergentSeriesToFiniteLimit := @exercise_4_3_37 -- 243:42-44
abbrev PositiveInfinityInEveryOrder := @exercise_4_3_38 -- 243:45-47

end Trench.IntroductionToRealAnalysis.Chapter04
