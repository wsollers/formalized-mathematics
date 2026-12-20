import Lebl.TastyBitsOfSeveralComplexVariables.Chapter06.Polynomials
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter03.RealForms

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
open Set Filter Metric Chapter01 Polynomial
open scoped Topology

theorem p171_l30 (P : ℂ[X]) (h : P ≠ 0) (w : ℂ) :
    analyticOrderAt (fun z => P.eval z) w = (P.rootMultiplicity w : ℕ∞) := by
  obtain ⟨q,e,t⟩ := P.exists_eq_pow_rootMultiplicity_mul_and_not_dvd h w
  apply (P.differentiable.analyticAt w).analyticOrderAt_eq_natCast.mpr
  refine ⟨_,q.differentiable.analyticAt w,mt dvd_iff_isRoot.mpr t,?_⟩
  exact Eventually.of_forall fun z => by
    conv_lhs => rw [e]
    simp [smul_eq_mul]
abbrev AnalyticOrderIsRootMultiplicity := p171_l30

lemma roots_le {P Q : ℂ[X]} (p : P ≠ 0) (q : Q ≠ 0)
    (h : ∀ w ∈ P.roots, analyticOrderAt (fun z => P.eval z) w ≤
      analyticOrderAt (fun z => Q.eval z) w) : P.roots ≤ Q.roots := by
  classical
  refine Multiset.le_iff_count.mpr fun w => ?_
  by_cases t : w ∈ P.roots
  · simpa [p171_l30 P p,p171_l30 Q q,count_roots] using h w t
  · simp [t]

private lemma cancel_eval {D : Set ℂ} (o : IsOpen D) {P : ℂ[X]} (p : P ≠ 0)
    {u v : ℂ → ℂ} (a : DifferentiableOn ℂ u D) (b : DifferentiableOn ℂ v D)
    (e : ∀ w ∈ D, u w * P.eval w = v w * P.eval w) : EqOn u v D := by
  intro w hw
  have t := ((P.differentiable.analyticAt w).eventually_eq_zero_or_eventually_ne_zero).resolve_left
    (fun h => by
      have i := analyticOrderAt_eq_top.mpr h
      rw [p171_l30 P p] at i
      simp at i)
  apply tendsto_nhds_unique_of_eventuallyEq
    ((a.continuousOn.continuousAt (o.mem_nhds hw)).continuousWithinAt (s := {w}ᶜ))
    ((b.continuousOn.continuousAt (o.mem_nhds hw)).continuousWithinAt (s := {w}ᶜ))
  filter_upwards [t,mem_nhdsWithin_of_mem_nhds (o.mem_nhds hw)] with z hz m
  exact mul_right_cancel₀ hz (e z m)

private lemma order_eq {D : Set ℂ} (o : IsOpen D) {P : ℂ[X]} {u f : ℂ → ℂ}
    (d : DifferentiableOn ℂ u D) (h : ∀ z ∈ D, u z ≠ 0)
    (e : ∀ z ∈ D, f z = u z * P.eval z) {z} (m : z ∈ D) :
    analyticOrderAt f z = analyticOrderAt (fun w => P.eval w) z := by
  have a := d.analyticAt (o.mem_nhds m)
  have t : f =ᶠ[𝓝 z] u * (fun w => P.eval w) :=
    (eventually_mem_set.mpr (o.mem_nhds m)).mono fun _ hx => e _ hx
  rw [analyticOrderAt_congr t,analyticOrderAt_mul a (P.differentiable.analyticAt z),
    analyticOrderAt_eq_zero.mpr (.inr (h _ m)),zero_add]

theorem theorem_6_2_3_unique {D : Set ℂ} (o : IsOpen D) {P Q : ℂ[X]}
    (p : P.Monic) (q : Q.Monic) (s : ∀ w ∈ P.roots, w ∈ D) (t : ∀ w ∈ Q.roots, w ∈ D)
    {f u v : ℂ → ℂ} (a : DifferentiableOn ℂ u D) (b : DifferentiableOn ℂ v D)
    (i : ∀ w ∈ D, u w ≠ 0) (j : ∀ w ∈ D, v w ≠ 0)
    (e : ∀ w ∈ D, f w = u w * P.eval w) (l : ∀ w ∈ D, f w = v w * Q.eval w) :
    P = Q ∧ EqOn u v D := by
  have eq (w) (h : w ∈ D) :=
    (order_eq o a i e h).symm.trans (order_eq o b j l h)
  have r := exercise_6_2_6 p q (le_antisymm
    (roots_le p.ne_zero q.ne_zero fun w h => (eq w (s w h)).le)
    (roots_le q.ne_zero p.ne_zero fun w h => (eq w (t w h)).ge))
  subst Q
  exact ⟨rfl,cancel_eval o p.ne_zero a b fun w h => (e w h).symm.trans (l w h)⟩
abbrev FiberwisePreparationUniqueness := @theorem_6_2_3_unique

lemma remainder_unique {D : Set ℂ} (o : IsOpen D) {P R S : ℂ[X]}
    (p : P.Monic) (s : ∀ w ∈ P.roots, w ∈ D) (r : R.degree < P.degree) (t : S.degree < P.degree)
    {u v : ℂ → ℂ} (a : DifferentiableOn ℂ u D) (b : DifferentiableOn ℂ v D)
    (e : ∀ w ∈ D, u w * P.eval w + R.eval w = v w * P.eval w + S.eval w) :
    R = S ∧ EqOn u v D := by
  have E : R = S := by
    by_contra k
    have n := sub_ne_zero.mpr k
    have z : P.roots ≤ (R-S).roots := by
      apply roots_le p.ne_zero n
      intro w hw
      have m := o.mem_nhds (s w hw)
      have h : (fun z => (R-S).eval z) =ᶠ[𝓝 w] (v-u)*(fun z => P.eval z) := by
        filter_upwards [m] with y hy
        simp only [eval_sub,Pi.mul_apply,Pi.sub_apply]
        linear_combination e y hy
      rw [analyticOrderAt_congr h,analyticOrderAt_mul ((b.sub a).analyticAt m)
        (P.differentiable.analyticAt w)]
      exact le_add_self
    have d : P.degree ≤ (R-S).degree := by
      rw [(IsAlgClosed.splits P).degree_eq_card_roots p.ne_zero,
        (IsAlgClosed.splits _).degree_eq_card_roots n]
      exact_mod_cast Multiset.card_le_card z
    exact (degree_sub_le _ _ |>.trans_lt (max_lt r t)).not_ge d
  subst S
  exact ⟨rfl,cancel_eval o p.ne_zero a b fun w h => add_right_cancel (e w h)⟩

variable {n k : ℕ} {U : Set (Space n)} {P : Space n → ℂ[X]}

theorem p170_l18 (h : definition_6_2_2 U k P) {r : ℝ} (rp : 0 < r) :
    ∀ᶠ z in 𝓝 (0 : Space n), ∀ w ∈ (P z).roots, w ∈ ball 0 r := by
  let c (z : Space n) := ∑ i ∈ Finset.range k, ‖(P z).coeff i‖
  have m := h.1.mem_nhds h.2.1
  have d : ContinuousAt c 0 := tendsto_finsetSum (Finset.range k) (f := fun i z => ‖(P z).coeff i‖) fun i hi =>
    ((h.2.2.2.2 i (Finset.mem_range.mp hi)).continuousOn.continuousAt m).norm
  have z : c 0 = 0 := Finset.sum_eq_zero fun i hi => by
    rw [h.2.2.2.1,coeff_X_pow]; simp [(Finset.mem_range.mp hi).ne,(Finset.mem_range.mp hi).ne']
  let a := min r 1
  have ap : 0 < a := lt_min rp one_pos
  filter_upwards [m,d.eventually (gt_mem_nhds (show c 0 < a^k by rw [z]; positivity))]
    with x hx small
  intro w hw
  by_contra outside
  have bound : a ≤ ‖w‖ := (min_le_left r 1).trans (by simpa [mem_ball] using outside)
  let b := ‖w‖/a
  have bo : 1 ≤ b := (one_le_div ap).mpr bound
  have u : ‖w‖ ≤ b := by
    exact le_div_iff₀ ap |>.mpr (mul_le_of_le_one_right (norm_nonneg _) (min_le_right _ _))
  obtain ⟨mon,deg⟩ := h.2.2.1 x hx
  have sum : (P x).eval w = (∑ i ∈ Finset.range k, (P x).coeff i * w^i) + w^k := by
    rw [eval_eq_sum_range,deg,Finset.sum_range_succ,
      show (P x).coeff k = 1 by rw [← deg,coeff_natDegree,mon.leadingCoeff],one_mul]
  have e : (P x).eval w = 0 := isRoot_of_mem_roots hw
  rw [sum] at e
  have l : ‖w‖^k ≤ c x * b^k := by
    unfold c
    rw [← norm_pow,← norm_neg,← eq_neg_iff_add_eq_zero.mpr e,Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
    rw [norm_mul,norm_pow]
    exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (norm_nonneg _) u i).trans
      (pow_le_pow_right₀ bo (Finset.mem_range.mp hi).le)) (norm_nonneg _)
  have bad := l.trans_lt (mul_lt_mul_of_pos_right small (pow_pos (zero_lt_one.trans_le bo) k))
  rw [← mul_pow,show a*b = ‖w‖ from mul_div_cancel₀ _ ap.ne'] at bad
  exact lt_irrefl _ bad
abbrev RootsStayInSmallDisc := @p170_l18

theorem exercise_6_2_10 (h : definition_6_2_2 U k P)
    {V : Set (Space n × ℂ)} (o : Chapter00.Domain V) (a : (0:Space n × ℂ) ∈ V)
    {u v : Space n × ℂ → ℂ} (d : DifferentiableOn ℂ u V) (c : DifferentiableOn ℂ v V)
    {R S : Space n → ℂ[X]} (r : ∀ z ∈ U, (R z).degree < k) (s : ∀ z ∈ U, (S z).degree < k)
    (e : ∀ x ∈ V, u x * (P x.1).eval x.2 + (R x.1).eval x.2 =
      v x * (P x.1).eval x.2 + (S x.1).eval x.2) :
    EqOn u v V ∧ EqOn (fun x => (R x.1).eval x.2) (fun x => (S x.1).eval x.2) V := by
  obtain ⟨B,b,D,g,sub⟩ := mem_prod_iff.mp (by
    rw [← nhds_prod_eq]; exact o.1.mem_nhds a :
    V ∈ (𝓝 (0:Space n)) ×ˢ (𝓝 (0:ℂ)))
  obtain ⟨ρ,rp,j⟩ := Metric.mem_nhds_iff.mp g
  have uv : EqOn u v V := by
    apply Chapter03.extend_germ o d c a
    rw [show (0 : Space n × ℂ) = (0,0) from rfl,nhds_prod_eq]
    filter_upwards [prod_mem_prod (inter_mem b (inter_mem (h.1.mem_nhds h.2.1)
      (p170_l18 h rp))) (ball_mem_nhds (0:ℂ) rp)] with x hx
    obtain ⟨m,k'⟩ := h.2.2.1 _ hx.1.2.1
    have deg := (degree_eq_iff_natDegree_eq m.ne_zero).mpr k'
    have l : Differentiable ℂ (fun w : ℂ => (x.1,w)) := by fun_prop
    have f : MapsTo (fun w => (x.1,w)) (ball 0 ρ) V := fun _ t => sub ⟨hx.1.1,j t⟩
    exact (remainder_unique isOpen_ball m hx.1.2.2
      ((r _ hx.1.2.1).trans_eq deg.symm) ((s _ hx.1.2.1).trans_eq deg.symm)
      (d.comp l.differentiableOn f) (c.comp l.differentiableOn f)
      (fun _ t => e _ (f t))).2 hx.2
  refine ⟨uv,fun x hx => ?_⟩
  have l := e x hx
  rw [uv hx] at l
  exact add_left_cancel l
abbrev ConnectedDivisionUniqueness := @exercise_6_2_10

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
