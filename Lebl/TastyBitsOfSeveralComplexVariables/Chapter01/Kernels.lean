import Lebl.TastyBitsOfSeveralComplexVariables.Chapter01.Taylor
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter01.Products
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.DominatedConvergence

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter01
open Set Complex Metric Filter Function
open scoped Topology Real
variable {n : ℕ} {a z : Space n} {r : Radius n} {f : Space n → ℂ}

private lemma parameter_circle {X : Type*} [TopologicalSpace X] {S : Set X}
    {R : X → ℝ} (hR : ContinuousOn R S) {b x : ℂ} (hx : ∀ p ∈ S, dist x b < R p)
    (d : ℕ) (g : X → ℂ → ℂ)
    (hg : Continuous (fun q : S × ℝ => g q.1.val (circleMap b (R q.1.val) q.2))) :
    ContinuousOn (fun p => (2 * π * I : ℂ)⁻¹ *
      ∮ w in C(b,R p), (d.factorial : ℂ) * g p w / (w-x)^(d+1)) S := by
  have hc : Continuous (fun q : S × ℝ => R q.1.val) :=
    (continuousOn_iff_continuous_restrict.mp hR).comp continuous_fst
  have hmap (c : ℂ) : Continuous (fun q : S × ℝ => circleMap c (R q.1.val) q.2) := by
    unfold circleMap; exact continuous_const.add ((Complex.continuous_ofReal.comp hc).mul (by fun_prop))
  have hn (q : S × ℝ) : circleMap b (R q.1.val) q.2 - x ≠ 0 := by
    apply sub_ne_zero.mpr
    have h := hx _ q.1.property
    intro e
    have he := mem_sphere.mp (circleMap_mem_sphere b (dist_nonneg.trans h.le) q.2)
    rw [e] at he
    exact h.ne he
  apply continuousOn_iff_continuous_restrict.mpr
  apply continuous_const.mul
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  simp only [uncurry,deriv_circleMap]
  exact ((hmap 0).mul continuous_const).smul
    ((continuous_const.mul hg).div (((hmap b).sub continuous_const).pow _)
      (fun q => pow_ne_zero _ (hn q)))

-- Approach the given circle from inside. No boundary derivative of g
-- and no holomorphic continuation beyond this circle are required.
private lemma off_center {b x : ℂ} {R : ℝ} {g : ℂ → ℂ}
    (hg : DiffContOnCl ℂ g (ball b R)) (hx : x ∈ ball b R) (d : ℕ) :
    (2 * π * I : ℂ)⁻¹ * (∮ w in C(b,R), (d.factorial : ℂ) * g w / (w-x)^(d+1)) =
      iteratedDeriv d g x := by
  have h := mem_ball.mp hx
  have hr := dist_nonneg.trans_lt h
  let S := Ioc (dist x b) R
  have hc : Continuous (fun p : S × ℝ => g (circleMap b p.1.val p.2)) := by
    apply ContinuousOn.comp_continuous hg.2 (by unfold circleMap; fun_prop)
    intro p
    rw [closure_ball _ hr.ne']
    exact (mem_sphere.mp (circleMap_mem_sphere b
      (dist_nonneg.trans p.1.property.1.le) p.2)).le.trans p.1.property.2
  have ht := parameter_circle (S := S) (R := id) (b := b) (x := x) continuousOn_id
    (fun _ hp => hp.1) d (fun _ => g) hc R ⟨h,le_rfl⟩
  have lim : Tendsto (id : ℝ → ℝ) (𝓝[<] R) (𝓝[S] R) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_id.mono_left nhdsWithin_le_nhds,?_⟩
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds h)]
      with s hs hs' using ⟨hs',le_of_lt hs⟩
  apply tendsto_nhds_unique (ht.tendsto.comp lim)
  apply tendsto_const_nhds.congr'
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds h)]
    with s hs hs'
  exact Chapter00.p011_l140 isOpen_ball hg.1 (closedBall_subset_ball hs) hs' d

def p023_l39 (a : Space n) (r : Radius n) (z : Space n) (α : MultiIndex n)
    (f : Space n → ℂ) : List (Fin n) → Space n → ℂ
  | [], y => f y
  | i :: l, y => (2 * π * I : ℂ)⁻¹ *
      ∮ w in C(a i,r.val i), ((α i).factorial : ℂ) *
        p023_l39 a r z α f l (update y i w) / (w - z i)^(α i + 1)
abbrev MixedCauchyIntegral := @p023_l39

private lemma kernel_continuous (hc : ContinuousOn f (closure (definition_1_1_1 a r)))
    (hz : z ∈ definition_1_1_1 a r) (α : MultiIndex n) (l : List (Fin n)) :
    ContinuousOn (p023_l39 a r z α f l) (closure (definition_1_1_1 a r)) := by
  induction l with
  | nil => exact hc
  | cons i l ih =>
    apply parameter_circle (R := fun _ => r.val i) (b := a i) (x := z i)
      continuousOn_const (fun _ _ => hz i) (α i)
      (fun y w => p023_l39 a r z α f l (update y i w))
    apply ContinuousOn.comp_continuous ih
    · apply continuous_pi
      intro j
      by_cases e : j = i
      · simp [e]; fun_prop
      · simp [update_of_ne e]; exact (continuous_apply j).comp (continuous_subtype_val.comp continuous_fst)
    · intro q
      exact change_coord q.1.property (sphere_subset_closedBall
        (circleMap_mem_sphere _ (r.property _).le _))

private def differentiate (α : MultiIndex n) (l : List (Fin n)) (f : Space n → ℂ) :=
  (l.flatMap (fun i => List.replicate (α i) i)).foldr p015_l05 f

private lemma differentiate_cons (α : MultiIndex n) (i : Fin n) (l : List (Fin n)) :
    differentiate α (i::l) f = (p015_l05 i)^[α i] (differentiate α l f) := by
  have e (d : ℕ) (g : Space n → ℂ) :
      (List.replicate d i).foldr p015_l05 g = (p015_l05 i)^[d] g := by
    induction d with
    | zero => rfl
    | succ d ih => rw [List.replicate_succ,List.foldr_cons,ih,iterate_succ_apply']
  simp [differentiate,List.foldr_append,e]

theorem proposition_1_2_2 (hc : ContinuousOn f (closure (definition_1_1_1 a r)))
    (hf : definition_1_1_2 (definition_1_1_1 a r) f) (hz : z ∈ definition_1_1_1 a r)
    (α : MultiIndex n) :
    p018_l62 α f z = p023_l39 a r z α f (List.finRange n) z := by
  suffices ∀ l : List (Fin n), l.Nodup → ∀ y ∈ definition_1_1_1 a r,
      (∀ i ∈ l, y i = z i) → differentiate α l f y = p023_l39 a r z α f l y from
    this _ (List.nodup_finRange n) z hz (by simp)
  intro l
  induction l with
  | nil => exact fun _ _ _ _ => rfl
  | cons i l ih =>
    intro hn y hy he
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp hn
    have hd : definition_1_1_2 (definition_1_1_1 a r) (differentiate α l f) := by
      unfold differentiate
      generalize l.flatMap _ = L
      induction L with
      | nil => exact hf
      | cons j L hL => exact partial_holo (box_open a r) hL j
    let G := slice (p023_l39 a r z α f l) y i
    let H := slice (differentiate α l f) y i
    have eq : EqOn H G (ball (a i) (r.val i)) := by
      intro t ht
      apply ih hl _ (box_change hy ht)
      intro j hj
      rw [update_of_ne (show j ≠ i from fun e => hi (e ▸ hj)),he j (by simp [hj])]
    have hG : DiffContOnCl ℂ G (ball (a i) (r.val i)) := by
      refine ⟨(box_slice hd hy i).congr eq.symm,?_⟩
      rw [closure_ball _ (r.property i).ne']
      exact (kernel_continuous hc hz α l).comp (update_diff y i).continuous.continuousOn
        (fun _ ht => change_coord (subset_closure hy) ht)
    rw [differentiate_cons,one_axis hd hy,he i (by simp)]
    exact ((eq.eventuallyEq_of_mem (isOpen_ball.mem_nhds (hz i))).iteratedDeriv_eq _).trans
      (off_center hG (hz i) _).symm
abbrev DifferentiatedPolydiscFormula := @proposition_1_2_2

theorem p021_l46 (hc : ContinuousOn f (closure (definition_1_1_1 a r)))
    (hf : definition_1_1_2 (definition_1_1_1 a r) f) (α : MultiIndex n) :
    p022_l31 f a α =
      (p018_l82 α : ℂ)⁻¹ * p023_l39 a r a α f (List.finRange n) a := by
  rw [p022_l31,proposition_1_2_2 hc hf (fun i => mem_ball_self (r.property i))]
abbrev TaylorCoefficientByBoundary := @p021_l46

private def factor (a y : Space n) (α β : MultiIndex n) (l : List (Fin n)) (i : Fin n) : ℂ :=
  if i ∈ l then (if α i = β i then (β i).factorial else 0 : ℕ) else (y i - a i) ^ β i

-- After each axis is differentiated, evaluate that coordinate at the
-- center. Other coordinates remain free for the next differentiation.
private lemma coefficient_sum (a : Space n) (r : Radius n) (α : MultiIndex n)
    (c : MultiIndex n → ℂ) (S : Finset (MultiIndex n)) (l : List (Fin n))
    (hl : l.Nodup) (y : Space n) (hy : y ∈ definition_1_1_1 a r)
    (he : ∀ i ∈ l, y i = a i) :
    differentiate α l (fun z => ∑ β ∈ S, p019_l30 c a z β) y =
      ∑ β ∈ S, c β * ∏ j, factor a y α β l j := by
  induction l generalizing y with
  | nil => simp [differentiate,p019_l30,p018_l35,factor]
  | cons i l ih =>
    obtain ⟨hi,hnd⟩ := List.nodup_cons.mp hl
    let P := fun z => ∑ β ∈ S, p019_l30 c a z β
    let A (β) := c β * ∏ j ∈ Finset.univ.erase i, factor a y α β l j
    have hd : definition_1_1_2 (definition_1_1_1 a r) (differentiate α l P) := by
      unfold differentiate
      induction l.flatMap (fun i => List.replicate (α i) i) with
      | nil => simp only [List.foldr_nil]; apply of_joint (box_open _ _); apply Differentiable.differentiableOn; unfold P p019_l30 p018_l35; fun_prop
      | cons j l h => exact partial_holo (box_open _ _) h j
    have e : slice (differentiate α l P) y i =ᶠ[𝓝 (a i)]
        fun t => ∑ β ∈ S, A β * (t - a i) ^ β i := by
      filter_upwards [ball_mem_nhds (a i) (r.property i)] with t ht
      have hrest : ∀ j ∈ l, update y i t j = a j := by
        intro j hj
        rw [update_of_ne (show j ≠ i from fun h => hi (h ▸ hj)),he j (by simp [hj])]
      unfold slice P
      rw [ih hnd _ (box_change hy ht) hrest]
      apply Finset.sum_congr rfl
      intro β _
      rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i),← mul_assoc]
      have hp : ∏ j ∈ Finset.univ.erase i, factor a (update y i t) α β l j =
          ∏ j ∈ Finset.univ.erase i, factor a y α β l j := by
        apply Finset.prod_congr rfl
        intro j hj
        simp only [factor,update_of_ne (Finset.mem_erase.mp hj).1]
      rw [hp]; simp [factor,A,hi]
    rw [differentiate_cons,one_axis hd hy,he i (by simp),e.iteratedDeriv_eq,
      iteratedDeriv_fun_sum (f := fun β t => A β * (t-a i)^β i) (by intros; fun_prop)]
    apply Finset.sum_congr rfl
    intro β _
    rw [iteratedDeriv_const_mul_field,
      iteratedDeriv_comp_sub_const _ (fun t : ℂ => t ^ β i) (a i)]
    dsimp only
    rw [sub_self,iteratedDeriv_fun_pow_zero,
      ← Finset.prod_erase_mul _ _ (Finset.mem_univ i),← mul_assoc]
    have hp : ∏ j ∈ Finset.univ.erase i, factor a y α β (i::l) j =
        ∏ j ∈ Finset.univ.erase i, factor a y α β l j := by
      apply Finset.prod_congr rfl
      intro j hj; simp [factor,(Finset.mem_erase.mp hj).1]
    rw [hp]; simp [A,factor]

theorem p022_l39 {c : MultiIndex n → ℂ}
    (h : ∀ z ∈ definition_1_1_1 a r, p019_l57 c a z (f z)) :
    c = p022_l31 f a := by
  classical
  let P (S : Finset (MultiIndex n)) := fun z => ∑ β ∈ S, p019_l30 c a z β
  have ho := box_open a r
  have hc : TendstoLocallyUniformlyOn P f atTop (definition_1_1_1 a r) :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact ho).mpr fun K hs hk =>
      hasSumUniformlyOn_iff_tendstoUniformlyOn.mp (uniform_series (ordinary a r) h hs hk)
  have hd (S) : definition_1_1_2 (definition_1_1_1 a r) (P S) := by
    apply of_joint ho; apply Differentiable.differentiableOn; unfold P p019_l30 p018_l35; fun_prop
  have ha : a ∈ definition_1_1_1 a r := fun i => mem_ball_self (r.property i)
  funext α
  have hl := ((proposition_1_2_3 ho hc hd).2 α).tendsto_at ha
  have hv : ∀ᶠ S in (atTop : Filter (Finset (MultiIndex n))),
      p018_l62 α (P S) a = c α * (p018_l82 α : ℂ) := by
    filter_upwards [eventually_ge_atTop ({α} : Finset (MultiIndex n))] with S hS
    change differentiate α (List.finRange n) (P S) a = _
    unfold P
    rw [coefficient_sum a r α c S _ (List.nodup_finRange n) a ha (by simp),
      Finset.sum_eq_single_of_mem α (hS (by simp))]
    · simp [factor,p018_l82]
    · intro β _ hβ
      obtain ⟨j,hj⟩ := Function.ne_iff.mp (Ne.symm hβ)
      rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [factor,hj]),mul_zero]
  have e := tendsto_nhds_unique hl (tendsto_const_nhds.congr' (hv.mono fun _ h => h.symm))
  have hn : (p018_l82 α : ℂ) ≠ 0 := by
    unfold p018_l82; exact_mod_cast (Finset.prod_ne_zero_iff.mpr fun _ _ => Nat.factorial_ne_zero _)
  rw [p022_l31,e,mul_comm (c α),inv_mul_cancel_left₀ hn]
abbrev UniquenessOfTaylorCoefficients := @p022_l39

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter01
