import Lebl.TastyBitsOfSeveralComplexVariables.Chapter01.PowerSeries
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Analytic.IsolatedZeros

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter01
open Complex Set Filter Metric
open scoped Topology
variable {n : ℕ} {U N : Set (Space n)} {f g : Space n → ℂ} {a : Space n}

theorem exercise_1_2_6 (z w : ℂ) :
    (Summable fun kl : ℕ × ℕ => ‖z ^ kl.1 * (w ^ kl.2 / (kl.2.factorial : ℂ))‖) ↔
      ‖z‖ < 1 := by
  rw [summable_norm_iff]
  constructor
  · intro h
    have ht := h.comp_injective (show Function.Injective (fun k : ℕ => ((k, 0) : ℕ × ℕ)) from
      fun _ _ e => congrArg Prod.fst e)
    simpa [Function.comp_def, summable_geometric_iff_norm_lt_one] using ht
  · intro h
    apply summable_mul_of_summable_norm (f := fun k : ℕ => z ^ k) (g := fun k : ℕ => w ^ k / (k.factorial:ℂ)) (hasSum_geometric_of_norm_lt_one h).summable.norm
    simpa [div_eq_inv_mul, smul_eq_mul] using NormedSpace.norm_expSeries_summable' (𝕂 := ℂ) w
abbrev ExponentialStrip := exercise_1_2_6

theorem exercise_1_2_7 (z w : ℂ) :
    (Summable (fun k : ℕ => ‖z ^ k‖) ∧ Summable (fun l : ℕ => ‖w ^ l‖) ∧
      Summable (fun k : ℕ => ‖(2 : ℂ) ^ k * z ^ k * w ^ k‖)) ↔
      ‖z‖ < 1 ∧ ‖w‖ < 1 ∧ 2 * ‖z‖ * ‖w‖ < 1 := by
  simp_rw [← mul_pow, summable_norm_iff, summable_geometric_iff_norm_lt_one, norm_mul]
  norm_num
abbrev AxesAndDiagonalRegion := exercise_1_2_7

private def axisSet (a : ℕ → ℂ) := {z : ℂ | Summable fun k => ‖a k * z^k‖}

private lemma axis_interior (a : ℕ → ℂ) (z : ℂ) :
    z ∈ interior (axisSet a) ↔ ∃ r : ℝ, ‖z‖ < r ∧ (r : ℂ) ∈ axisSet a := by
  have smaller {x y : ℂ} (hx : x ∈ axisSet a) (hy : ‖y‖ ≤ ‖x‖) : y ∈ axisSet a :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => by
      rw [norm_mul,norm_mul,norm_pow,norm_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hy k) (norm_nonneg _)) hx
  constructor
  · intro h
    obtain ⟨δ,hδ,hs⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h)
    obtain ⟨x,hx,he⟩ : ∃ x ∈ ball z δ, ‖z‖ < ‖x‖ := by
      by_cases e : z = 0
      · exact ⟨(δ/2 : ℝ),by simp [e,mem_ball,abs_of_pos hδ,half_lt_self hδ],
          by simp [e,abs_of_pos hδ,hδ.ne',hδ]⟩
      have hp := norm_pos_iff.mpr e
      let t := δ / 2 / ‖z‖
      have ht : 0 < t := by unfold t; positivity
      have he : t * ‖z‖ = δ / 2 := div_mul_cancel₀ _ hp.ne'
      refine ⟨(1+t) • z,?_,?_⟩
      · rw [mem_ball,dist_eq_norm_sub,add_smul,one_smul,add_sub_cancel_left,norm_smul,
          Real.norm_eq_abs,abs_of_pos ht,he]; exact half_lt_self hδ
      · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < 1+t),
          add_mul,one_mul,he]; linarith
    exact ⟨_,he,smaller (hs hx) (by simp)⟩
  · rintro ⟨r,hr,hs⟩
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [continuous_norm.continuousAt.preimage_mem_nhds (gt_mem_nhds hr)] with x hx
    exact smaller hs (by simpa [abs_of_pos ((norm_nonneg z).trans_lt hr)] using
      (show ‖x‖ < r from hx).le)

theorem exercise_1_2_8 (a b : ℕ → ℂ) :
    interior {p : ℂ × ℂ | Summable (fun k => ‖a k * p.1^k‖) ∧
      Summable (fun k => ‖b k * p.2^k‖)} =
    {z : ℂ | ∃ r : ℝ, ‖z‖ < r ∧ Summable (fun k => ‖a k * (r:ℂ)^k‖)} ×ˢ
    {z : ℂ | ∃ r : ℝ, ‖z‖ < r ∧ Summable (fun k => ‖b k * (r:ℂ)^k‖)} := by
  change interior (axisSet a ×ˢ axisSet b) = _
  rw [interior_prod_eq]
  ext p
  exact and_congr (axis_interior a _) (axis_interior b _)
abbrev IndependentRadii := exercise_1_2_8

-- Continue on a short complex line. Its parameter disc includes both 0 and 1.
theorem p025_l23 (hu : Chapter00.p006_l08 U) (hf : definition_1_1_2 U f)
    (hg : definition_1_1_2 U g) (ha : a ∈ U) (he : f =ᶠ[𝓝 a] g) : EqOn f g U := by
  let V := interior {x | f x = g x}
  have cover : U ⊆ V := by
    refine hu.2.isPreconnected.subset_of_closure_inter_subset isOpen_interior
      ⟨a, ha, mem_interior_iff_mem_nhds.mpr he⟩ ?_
    rintro x ⟨hx, hxU⟩
    obtain ⟨r, hr, hs⟩ := Metric.mem_nhds_iff.mp (hu.1.mem_nhds hxU)
    have hr' : 0 < r / 6 := by positivity
    obtain ⟨y, hy, hyV⟩ := mem_closure_iff.mp hx (ball x (r / 6)) isOpen_ball (mem_ball_self hr')
    apply mem_interior_iff_mem_nhds.mpr
    refine mem_of_superset (ball_mem_nhds x hr') fun z hz => ?_
    let L := fun t : ℂ => t • (z - y) + y
    have hL : MapsTo L (ball 0 2) U := by
      intro t ht
      apply hs
      have ht' : ‖t‖ < 2 := by simpa [mem_ball] using ht
      have hd : ‖z - y‖ < r / 3 := by
        rw [← dist_eq_norm_sub]
        linarith [dist_triangle z x y, dist_comm x y, mem_ball.mp hy, mem_ball.mp hz]
      apply lt_of_le_of_lt (dist_triangle _ y _)
      rw [dist_eq_norm_sub (L t), show L t - y = t • (z - y) by simp [L], norm_smul]
      linarith [mul_lt_mul_of_pos_right ht' (show 0 < r / 3 by positivity),
        mul_le_mul_of_nonneg_left hd.le (norm_nonneg t), mem_ball.mp hy]
    have H (u : Space n → ℂ) (h : definition_1_1_2 U u) :
        AnalyticOnNhd ℂ (u ∘ L) (ball 0 2) :=
      ((joint hu.1 h).comp (show Differentiable ℂ L by unfold L; fun_prop).differentiableOn
        hL).analyticOnNhd isOpen_ball
    have ht : Tendsto L (𝓝 0) (𝓝 y) := by
      simpa [L] using (show Continuous L by unfold L; fun_prop).continuousAt (x := 0) |>.tendsto
    have e := (H f hf).eqOn_of_preconnected_of_eventuallyEq (H g hg)
      (convex_ball _ _).isPreconnected (mem_ball_self (by norm_num : (0 : ℝ) < 2))
      (ht.eventually (mem_interior_iff_mem_nhds.mp hyV))
      (show (1 : ℂ) ∈ ball 0 2 by norm_num [mem_ball])
    simpa [L] using e
  exact fun x hx => show x ∈ {x | f x = g x} from interior_subset (cover hx)
abbrev IdentityFromOneGerm := @p025_l23

theorem theorem_1_2_7 (hu : Chapter00.p006_l08 U) (hf : definition_1_1_2 U f)
    (hn : IsOpen N) (hne : N.Nonempty) (hs : N ⊆ U) (h : EqOn f 0 N) : EqOn f 0 U := by
  obtain ⟨a, ha⟩ := hne
  exact p025_l23 hu hf (of_joint hu.1 (differentiableOn_const 0)) (hs ha)
    (h.eventuallyEq_of_mem (hn.mem_nhds ha))
abbrev IdentityTheorem := @theorem_1_2_7

theorem theorem_1_2_8 (hu : Chapter00.p006_l08 U) (hf : definition_1_1_2 U f)
    (ha : a ∈ U) (hm : IsLocalMax (norm ∘ f) a) : ∀ z ∈ U, f z = f a := by
  have he := Complex.eventually_eq_of_isLocalMax_norm
    ((eventually_mem_set.mpr (hu.1.mem_nhds ha)).mono fun _ hx =>
      (total hu.1 hf hx).differentiableAt) hm
  exact fun _ hx => p025_l23 hu hf (of_joint hu.1 (differentiableOn_const (f a))) ha he hx
abbrev LocalMaximumPrinciple := @theorem_1_2_8

theorem exercise_1_2_13 (hf : definition_1_1_2 univ f) (hb : Bornology.IsBounded (range f)) :
    ∃ c, ∀ z, f z = c := by
  refine ⟨f 0, fun z => ?_⟩
  let L (t : ℂ) := t • z
  have hL : Differentiable ℂ L := by unfold L; fun_prop
  obtain ⟨c,hc⟩ := ((differentiableOn_univ.mp (joint isOpen_univ hf)).comp hL
    ).exists_const_forall_eq_of_bounded (hb.subset (Set.range_comp_subset_range _ _))
  simpa [L] using (hc 1).trans (hc 0).symm
abbrev LiouvilleByLines := @exercise_1_2_13

def p026_l24 (v : Space n) : Set (Space n) := range (fun t : ℂ => t • v)
abbrev OriginLine := @p026_l24

theorem exercise_1_2_14_a (hn : 2 ≤ n) (s : Finset (Space n)) :
    ∃ f : Space n → ℂ, definition_1_1_2 univ f ∧ (∃ x y, f x ≠ f y) ∧
      ∀ v ∈ s, EqOn f 0 (p026_l24 v) := by
  classical
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,by omega⟩
  have hij : i ≠ j := by simp [i,j]
  let slope := fun v : Space n => v i / v j
  let L (v x : Space n) := if v j = 0 then x j else x i - slope v * x j
  let F (x : Space n) := x j * ∏ v ∈ s, L v x
  have hd (v) : Differentiable ℂ (L v) := by
    unfold L; by_cases h : v j = 0 <;> simp only [h,if_true,if_false] <;> fun_prop
  obtain ⟨t,ht⟩ := Infinite.exists_notMem_finset (s.image slope)
  let w := Function.update (1 : Space n) i t
  have hw : w j = 1 := by simp [w,Function.update_of_ne hij.symm]
  have hF : F w ≠ 0 := by
    refine mul_ne_zero (by simp [hw]) (Finset.prod_ne_zero_iff.mpr fun v hv => ?_)
    by_cases h : v j = 0
    · simp [L,h,hw]
    · have he : t ≠ slope v := fun e => ht (e.symm ▸ Finset.mem_image_of_mem slope hv)
      simpa [L,h,hw,show w i = t by simp [w]] using sub_ne_zero.mpr he
  refine ⟨F,of_joint isOpen_univ ?_,⟨w,0,by simpa [show F 0 = 0 by simp [F]]⟩, ?_⟩
  · intro x _; apply DifferentiableAt.differentiableWithinAt
    apply (differentiable_apply (𝕜 := ℂ) (F' := fun _ : Fin n => ℂ) j).differentiableAt.mul
    suffices ∀ t : Finset (Space n), DifferentiableAt ℂ (fun y => ∏ v ∈ t, L v y) x from this s
    intro t
    induction t using Finset.induction_on with
    | empty => simp
    | @insert v t hv ih => simp_rw [Finset.prod_insert hv]; exact (hd v x).mul ih
  · rintro v hv _ ⟨c,rfl⟩
    have he : L v (c • v) = 0 := by
      by_cases h : v j = 0
      · simp [L,h]
      · simp [L,h,slope]; field_simp; ring
    simp [F,Finset.prod_eq_zero (f := fun t => L t (c • v)) hv he]
abbrev FiniteFamilyOfLines := @exercise_1_2_14_a

private def chart (i : Fin 2) (t : ℂ) : Space 2 := fun k => if k = i then 1 else t

private lemma chart_rep (v : Space 2) {i j : Fin 2} (hij : i ≠ j) (hi : v i ≠ 0) :
    v = v i • chart i (v j / v i) := by
  funext k
  rcases show k = i ∨ k = j by fin_cases k <;> fin_cases i <;> fin_cases j <;> simp_all with e|e
  · simp [chart,e]
  · simp [chart,e,hij.symm,mul_div_cancel₀ _ hi]

private lemma chart_line (v : Space 2) {i j : Fin 2} (hij : i ≠ j) (hi : v i ≠ 0) :
    p026_l24 v = p026_l24 (chart i (v j / v i)) := by
  have e := chart_rep v hij hi
  apply Subset.antisymm
  · rintro _ ⟨t,rfl⟩
    exact ⟨t * v i, by dsimp only; rw [mul_smul,← e]⟩
  · rintro _ ⟨t,rfl⟩
    refine ⟨t / v i,?_⟩
    calc
      _ = (t / v i) • (v i • chart i (v j / v i)) := congrArg ((t / v i) • ·) e
      _ = _ := by rw [← mul_smul,div_mul_cancel₀ _ hi]

-- Two closed slope charts cover the directions. In at least one chart
-- the slopes have a finite accumulation point, not merely one at infinity.
theorem exercise_1_2_14_b {f : Space 2 → ℂ} (hf : definition_1_1_2 univ f)
    (h : {L : Set (Space 2) | (∃ v ≠ 0, L = p026_l24 v) ∧
      Bornology.IsBounded (f '' L)}.Infinite) : ∀ z, f z = f 0 := by
  let S (i : Fin 2) := {t : ℂ | ‖t‖ ≤ 1 ∧ Bornology.IsBounded (f '' p026_l24 (chart i t))}
  let T (i : Fin 2) := (fun t => p026_l24 (chart i t)) '' S i
  obtain ⟨i,hi⟩ : ∃ i, (S i).Infinite := by
    by_contra! he
    apply h
    apply (show (T 0 ∪ T 1).Finite from ((he 0).image _).union ((he 1).image _)).subset
    rintro _ ⟨⟨v,hv,rfl⟩,hb⟩
    have cover (i j : Fin 2) (hij : i ≠ j) (hle : ‖v j‖ ≤ ‖v i‖) : p026_l24 v ∈ T i := by
      have hn : v i ≠ 0 := by
        intro e
        have e' : v j = 0 := norm_le_zero_iff.mp (by simpa [e] using hle)
        apply hv
        funext k
        fin_cases k <;> fin_cases i <;> fin_cases j <;> simp_all
      have eq := chart_line v hij hn
      exact ⟨v j / v i,⟨by rw [norm_div]; exact (div_le_one (norm_pos_iff.mpr hn)).mpr hle,
        by rwa [← eq]⟩,eq.symm⟩
    rcases le_total ‖v 1‖ ‖v 0‖ with e|e
    · exact Or.inl (cover 0 1 (by decide) e)
    · exact Or.inr (cover 1 0 (by decide) e)
  obtain ⟨t,_,ht⟩ := hi.exists_accPt_of_subset_isCompact (isCompact_closedBall (0:ℂ) 1)
    (fun _ hs => mem_closedBall_zero_iff.mpr hs.1)
  have hd := differentiableOn_univ.mp (joint isOpen_univ hf)
  have along (c u : ℂ) : f (c • chart i u) = f 0 := by
    let L := fun s : ℂ => c • chart i s
    have hL : Differentiable ℂ L := by
      apply differentiable_pi.mpr
      intro j; by_cases e : j = i <;> simp [L,chart,e] <;> fun_prop
    apply congrFun (show f ∘ L = fun _ => f 0 from
      ((hd.comp hL).differentiableOn.analyticOnNhd isOpen_univ).eq_of_frequently_eq
        analyticOnNhd_const ((accPt_iff_frequently_nhdsNE.mp ht).mono ?_)) u
    intro s hs
    let l := fun w : ℂ => w • chart i s
    have hl : Differentiable ℂ l := by unfold l; fun_prop
    obtain ⟨b,hb⟩ := (hd.comp hl).exists_const_forall_eq_of_bounded
      (by rw [Set.range_comp]; exact hs.2)
    simpa [L,l] using (hb c).trans (hb 0).symm
  intro z
  obtain ⟨j,hij⟩ : ∃ j, i ≠ j := exists_ne i |>.imp fun _ e => e.symm
  have he (v : Space 2) (h : v i ≠ 0) : f v = f 0 :=
    (congrArg f (chart_rep v hij h)).trans (along _ _)
  by_cases e : z i = 0
  · have hlim := (hd.continuous.comp (update_diff z i).continuous).continuousAt
      (x := 0) |>.tendsto.mono_left (nhdsWithin_le_nhds (s := {(0:ℂ)}ᶜ))
    have eq : (f ∘ fun w => Function.update z i w) =ᶠ[𝓝[≠] (0:ℂ)] fun _ => f 0 := by
      filter_upwards [self_mem_nhdsWithin] with w hw
      exact he _ (by simpa using (show w ≠ 0 from hw))
    simpa [← e] using tendsto_nhds_unique hlim (tendsto_const_nhds.congr' eq.symm)
  exact he z e
abbrev InfiniteDirectionsInThePlane := @exercise_1_2_14_b

theorem exercise_1_2_14_c :
    ∃ f : Space 3 → ℂ, definition_1_1_2 univ f ∧ (∃ x y, f x ≠ f y) ∧
    ∃ v : ℂ → Space 3, (∀ t, v t ≠ 0) ∧ Function.Injective (fun t => p026_l24 (v t)) ∧
      ∀ t, EqOn f 0 (p026_l24 (v t)) := by
  refine ⟨fun x => x 2, of_joint isOpen_univ (by fun_prop), ⟨0, 1, by simp⟩,
    fun t => ![1, t, 0], ?_, ?_, ?_⟩
  · intro t e; have := congrFun e 0; simp at this
  · intro s t e
    have h : ![(1 : ℂ), s, 0] ∈ p026_l24 ![1, t, 0] := by
      change p026_l24 ![1,s,0] = p026_l24 ![1,t,0] at e
      rw [← e]; exact ⟨1,one_smul _ _⟩
    obtain ⟨c, hc⟩ := h
    have hc' : c = 1 := by simpa using congrFun hc 0
    simpa [hc'] using (congrFun hc 1).symm
  · rintro t _ ⟨c, rfl⟩; simp
abbrev InfinitelyManyLinesNotEnough := exercise_1_2_14_c

def p027_l03 (D : Set (Space n)) (f : Space n → ℂ) (γ : C(unitInterval, Space n)) : Prop :=
  ∃ (r : unitInterval → ℝ) (g : unitInterval → Space n → ℂ),
    let B := fun t => p014_l09 (γ t) (r t)
    B 0 = D ∧ EqOn (g 0) f D ∧ (∀ t, 0 < r t ∧ definition_1_1_2 (B t) (g t)) ∧
      ∀ s, ∀ᶠ t in 𝓝 s, EqOn (g t) (g s) (B t ∩ B s)
abbrev AnalyticContinuationAlong := @p027_l03

def definition_1_2_9 (U : Set (Space n)) (ho : IsOpen U) : Subring (U → ℂ) where
  carrier := {g | ∃ f, definition_1_1_2 U f ∧ ∀ x : U, f x = g x}
  zero_mem' := ⟨fun _ => 0, of_joint ho (differentiableOn_const 0), fun _ => rfl⟩
  one_mem' := ⟨fun _ => 1, of_joint ho (differentiableOn_const 1), fun _ => rfl⟩
  add_mem' := by
    rintro _ _ ⟨f, hf, he⟩ ⟨g, hg, he'⟩
    exact ⟨_, of_joint ho ((joint ho hf).add (joint ho hg)), fun x => by simp [he, he']⟩
  neg_mem' := by
    rintro _ ⟨f, hf, he⟩
    exact ⟨_, of_joint ho (joint ho hf).neg, fun x => by simp [he]⟩
  mul_mem' := by
    rintro _ _ ⟨f, hf, he⟩ ⟨g, hg, he'⟩
    exact ⟨_, of_joint ho ((joint ho hf).mul (joint ho hg)), fun x => by simp [he, he']⟩
abbrev HolomorphicRing := @definition_1_2_9

def exercise_1_2_18 (ho : IsOpen U) : CommRing (definition_1_2_9 U ho) := inferInstance
abbrev HolomorphicCommRing := @exercise_1_2_18

theorem p027_l24 (hu : Chapter00.p006_l08 U) (hf : definition_1_1_2 U f)
    (hg : definition_1_1_2 U g) (h : EqOn (f * g) 0 U) : EqOn f 0 U ∨ EqOn g 0 U := by
  by_cases he : EqOn f 0 U
  · exact Or.inl he
  right
  unfold EqOn at he
  push Not at he
  obtain ⟨a, ha, hne⟩ := he
  refine p025_l23 hu hg (of_joint hu.1 (differentiableOn_const 0)) ha ?_
  filter_upwards [hu.1.mem_nhds ha, (p015_l90 hu.1 hf).continuousAt
    (hu.1.mem_nhds ha) |>.eventually (isOpen_ne.mem_nhds hne)] with x hx hx'
  exact (mul_eq_zero.mp (show f x * g x = 0 from h hx)).resolve_left hx'
abbrev NoZeroDivisorsOnDomain := @p027_l24

def localFraction (W D : Set (Space n)) (F g h : Space n → ℂ) :=
  IsOpen W ∧ definition_1_1_2 W g ∧ definition_1_1_2 W h ∧
  W ⊆ closure {x | x ∈ W ∩ D ∧ h x ≠ 0} ∧ ∀ x ∈ W ∩ D, F x * h x = g x

def p027_l26 (U D : Set (Space n)) (F : Space n → ℂ) :=
  IsOpen U ∧ IsOpen D ∧ D ⊆ U ∧ U ⊆ closure D ∧ definition_1_1_2 D F ∧
    ∀ x ∈ U, ∃ W, x ∈ W ∧ W ⊆ U ∧
    ∃ g h, localFraction W D F g h
abbrev MeromorphicOn := @p027_l26

def p027_l31 (U D : Set (Space n)) (F : Space n → ℂ) (x : Space n) :=
  x ∈ U ∧ ¬ ∃ W, x ∈ W ∧ W ⊆ U ∧ IsOpen W ∧ ∃ g, definition_1_1_2 W g ∧ EqOn F g (W ∩ D)
abbrev Pole := @p027_l31

theorem exercise_1_2_20 {V : Set (ℂ × ℂ)} (hV : V ∈ 𝓝 (0 : ℂ × ℂ)) (c : ℂ) :
    ∃ z w : ℂ, (z, w) ∈ V ∧ w ≠ 0 ∧ z / w = c := by
  have h : Tendsto (fun t : ℂ => (c * t, t)) (𝓝[≠] 0) (𝓝 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    simpa using! (show Continuous (fun t : ℂ => (c * t, t)) by fun_prop).continuousAt
      (x := 0) |>.tendsto
  obtain ⟨w, hw, hne⟩ := ((h.eventually hV).and
    (eventually_mem_set.mpr self_mem_nhdsWithin)).exists
  exact ⟨_, w, hw, hne, mul_div_cancel_right₀ _ hne⟩
abbrev IndeterminacyAtOrigin := @exercise_1_2_20

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter01
