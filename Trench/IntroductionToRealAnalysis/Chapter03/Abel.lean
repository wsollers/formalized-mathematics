import Trench.IntroductionToRealAnalysis.Chapter03.Weights

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter03
open Lebl.BasicAnalysis1.Chapter05 Set Filter Real
open Lebl.BasicAnalysis1.Chapter04 (DerivativesOn)
open scoped Topology
variable {s : Set ℝ} {a x y M L : ℝ} {r : Filter ℝ} [r.NeBot] {f g d : ℝ → ℝ}

private theorem parts_bound (E : RightEnd a s r) (F : ContinuousOn f s)
    (D : DerivativesOn g d s) (J : LocalOn d s) (P : ∀ z ∈ s, 0 < g z)
    (S : (∀ z ∈ s, 0 ≤ d z) ∨ (∀ z ∈ s, d z ≤ 0))
    (X : x ∈ s) (Y : y ∈ s) (e : x ≤ y)
    (B : ∀ u ∈ Icc x y, ∀ v ∈ Icc x y, |area f u v| ≤ M) :
    |area (fun z => f z*g z) x y| ≤ (g x+g y)*M := by
  have H := E.segment.out X Y
  have I := J _ X _ Y e
  have A := F.mono H
  have G : DerivativesOn g d (Icc x y) := fun z hz => (D z (H hz)).mono H
  have K : ∃ c ∈ Icc x y, area (fun t => f t*g t) x y =
      g x*area f x c+g y*area f c y := by
    rw [show (fun t => f t*g t) = (fun t => g t*f t) from funext fun _ => mul_comm _ _]
    rcases S with S|S
    · exact theorem_3_3_16 G I (fun _ hz => S _ (H hz)) A
    obtain ⟨c,hc,w⟩ := theorem_3_3_16 (fun t ht => (G t ht).neg) (exercise_5_2_1 I).1
      (fun _ hz => neg_nonneg.mpr (S _ (H hz))) A
    have U := lemma_5_2_7 e (f := g) (fun z hz => (G z hz).continuousWithinAt)
    have V := (exercise_5_2_1 (U.mul (lemma_5_2_7 e A))).2
    simp only [Pi.neg_apply,neg_mul] at w
    refine ⟨c,hc,?_⟩; linarith
  obtain ⟨c,hc,w⟩ := K
  rw [w,add_mul]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_pos (P x X),abs_of_pos (P y Y)]
  exact add_le_add (mul_le_mul_of_nonneg_left (B _ (left_mem_Icc.mpr e) _ hc) (P _ X).le)
    (mul_le_mul_of_nonneg_left (B _ hc _ (right_mem_Icc.mpr e)) (P _ Y).le)

private theorem deriv_order (E : RightEnd a s r) (D : DerivativesOn g d s)
    (J : LocalOn d s) (X : x ∈ s) (Y : y ∈ s) (e : x ≤ y) :
    g y-g x = area d x y := by
  have H := E.segment.out X Y
  exact (corollary_3_3_13 (fun _ hz => (D _ (H hz)).mono H) (J _ X _ Y e)).symm

theorem exercise_3_4_22 (E : RightEnd a s r) (F : ContinuousOn f s)
    (B : ∀ z ∈ s, |area f a z| ≤ M) (D : DerivativesOn g d s)
    (J : LocalOn d s) (P : ∀ z ∈ s, 0 < g z) (S : ∀ z ∈ s, 0 ≤ d z)
    (T : Tendsto g r atTop) {ρ : ℝ} (p : 1 < ρ) :
    Tendsto (fun x => area (fun z => f z*g z) a x/(g x)^ρ) r (𝓝 0) := by
  have i := local_cont E.segment F
  have b : 0 ≤ M := (abs_nonneg _).trans (B _ E.start)
  have K : ∀ᶠ x in r, |area (fun z => f z*g z) a x/g x| ≤ 4*M := by
    filter_upwards [E.mem] with x hx
    have e := E.lower _ hx
    have H := E.segment.out E.start hx
    have L : g a ≤ g x := sub_nonneg.mp (by
      rw [deriv_order E D J E.start hx e]
      exact (J _ E.start _ hx e).nonneg fun _ hz => S _ (H hz))
    rw [abs_div,abs_of_pos (P _ hx),div_le_iff₀ (P _ hx)]
    refine (parts_bound E F D J P (.inl S) E.start hx e (M := 2*M) ?_).trans ?_
    · intro u hu v hv
      rw [show area f u v = area f a v-area f a u by rw [i.split E.start (H hu) (H hv)]; ring]
      exact (abs_sub _ _).trans (by linarith [B _ (H hu),B _ (H hv)])
    nlinarith
  apply (bounded_zero K ((tendsto_rpow_neg_atTop (sub_pos.mpr p)).comp T)).congr'
  filter_upwards [E.mem] with x hx
  have h := P _ hx
  rw [Function.comp_apply,rpow_neg h.le,rpow_sub_one h.ne']
  field_simp

abbrev FasterThanWeightNormalization := @exercise_3_4_22 -- 178:77-89

theorem exercise_3_4_23 (E : RightEnd a s r) (F : ContinuousOn f s) (C : Conv f a r)
    (D : DerivativesOn g d s) (J : LocalOn d s) (P : ∀ z ∈ s, 0 < g z)
    (S : ∀ z ∈ s, 0 ≤ d z) (T : Tendsto g r atTop) :
    Tendsto (fun x => area (fun z => f z*g z) a x/g x) r (𝓝 0) := by
  let U := fun z => f z*g z
  have I : LocalOn U s := local_cont E.segment (F.mul (fun _ hz => (D _ hz).continuousWithinAt))
  apply p202_l118
  intro ε e
  obtain ⟨c,hc,_,w⟩ := (exercise_3_4_7 E (local_cont E.segment F)).mp C (ε/4) (by positivity)
  have t := T.inv_tendsto_atTop.const_mul (area U a c)
  rw [mul_zero] at t
  filter_upwards [E.mem,E.late c hc,t.abs.eventually (by
    rw [abs_zero]; exact gt_mem_nhds (half_pos e))] with x hx l k
  have H := E.segment.out hc hx
  have L : g c ≤ g x := sub_nonneg.mp (by
    rw [deriv_order E D J hc hx l.le]; exact (J _ hc _ hx l.le).nonneg fun _ hz => S _ (H hz))
  have b := parts_bound E F D J P (.inl S) hc hx l.le (M := ε/4)
    (fun _ hu _ hv => (w _ (H hu) hu.1 _ (H hv) hv.1).le)
  change |area U a x/g x-0| ≤ ε
  rw [sub_zero,I.split E.start hc hx,add_div]
  apply (abs_add_le _ _).trans
  have R : |area U c x/g x| ≤ ε/2 := by
    rw [abs_div,abs_of_pos (P _ hx),div_le_iff₀ (P _ hx)]
    exact b.trans (by nlinarith)
  rw [← add_halves ε]
  exact add_le_add (by rw [div_eq_mul_inv]; exact le_of_lt k) R
abbrev ConvergentPrimitiveCancelsGrowingWeight := @exercise_3_4_23 -- 178:90-101

theorem exercise_3_4_24 (E : RightEnd a s r) (F : ContinuousOn f s) (C : Conv f a r)
    (D : DerivativesOn g d s) (J : LocalOn d s) (P : ∀ z ∈ s, 0 < g z)
    (S : ∀ z ∈ s, d z ≤ 0) :
    ∃ L, Tendsto (area (fun t => f t*g t) a) r (𝓝 L) ∧
      Tendsto (fun x => (L-area (fun t => f t*g t) a x)/g x) r (𝓝 0) := by
  let U := fun z => f z*g z
  have G : AntitoneOn g s := by
    intro x hx y hy e
    apply sub_nonpos.mp
    rw [deriv_order E D J hx hy e]
    have z := example_5_1_11 e 0
    simpa [z.2] using (J _ hx _ hy e).mono z.1 (fun _ hz => S _ (E.segment.out hx hy hz))
  have I : LocalOn U s := local_cont E.segment (F.mul (fun _ hz => (D _ hz).continuousWithinAt))
  have H (ε : ℝ) (p : 0 < ε) : ∃ c ∈ s, a < c ∧ ∀ x ∈ s, c ≤ x → ∀ y ∈ s, x ≤ y →
      |area U x y| ≤ g x*ε := by
    obtain ⟨c,hc,l,w⟩ := (exercise_3_4_7 E (local_cont E.segment F)).mp C _ (half_pos p)
    refine ⟨c,hc,l,fun x hx X y hy e => ?_⟩
    have T := E.segment.out hx hy
    have z := parts_bound E F D J P (.inr S) hx hy e (M := ε/2) (fun _ hu _ hv =>
      (w _ (T hu) (X.trans hu.1) _ (T hv) (X.trans hv.1)).le)
    exact z.trans (by nlinarith [G hx hy e])
  have W : Conv U a r := by
    apply (exercise_3_4_7 E I).mpr
    intro ε e
    have p := P _ E.start
    obtain ⟨c,hc,l,w⟩ := H (ε/2/g a) (by positivity)
    have R (x : ℝ) (hx : x ∈ s) (X : c ≤ x) (y : ℝ) (hy : y ∈ s) (e : x ≤ y) :
        |area U x y| < ε := by
      apply (w x hx X y hy e).trans_lt
      apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right (G E.start hx (E.lower _ hx)) (by positivity))
      rw [mul_comm,div_mul_cancel₀ _ p.ne']
      exact half_lt_self ‹0 < ε›
    refine ⟨c,hc,l,fun x hx X y hy Y => ?_⟩
    rcases le_total x y with l|l
    · exact R x hx X y hy l
    rw [(p188_l49 U x y).1,abs_neg]; exact R y hy Y x hx l
  obtain ⟨L,t⟩ := W
  refine ⟨L,t,p202_l118 (fun ε p => ?_)⟩
  obtain ⟨c,hc,_,w⟩ := H ε p
  filter_upwards [E.mem,E.late _ hc] with x hx X
  rw [sub_zero,abs_div,abs_of_pos (P _ hx),div_le_iff₀ (P _ hx),mul_comm ε]
  apply le_of_tendsto ((exercise_3_4_6 E I t).1 _ hx).abs
  filter_upwards [E.mem,E.late _ hx] with y hy l using w _ hx X.le _ hy l.le
abbrev DecreasingWeightRemainderByParts := @exercise_3_4_24 -- 179:3-15

end Trench.IntroductionToRealAnalysis.Chapter03
