import Trench.IntroductionToRealAnalysis.Chapter04.FunctionLimits
import Trench.IntroductionToRealAnalysis.Chapter04.Forward

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter04
open Filter Set Real Lebl.BasicAnalysis1.Chapter02
open scoped Topology
variable {r : ℝ}

lemma escapeUp {u v : ℕ → ℝ} (h : Tendsto u atTop atTop) (t : Lim v 0) :
    Tendsto (fun n => u n-1+v n) atTop atTop := by
  refine tendsto_atTop.mpr fun b => ?_
  filter_upwards [h.eventually (eventually_ge_atTop (b+2)),
    t.eventually (lt_mem_nhds (by norm_num : (-1:ℝ) < 0))] with n hn e
  linarith
lemma escapeDown {u v : ℕ → ℝ} (h : Tendsto u atTop atBot) (t : Lim v 0) :
    Tendsto (fun n => u n-1+v n) atTop atBot := by
  refine tendsto_atBot.mpr fun b => ?_
  filter_upwards [h.eventually (eventually_le_atBot b),
    t.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1))] with n hn e
  linarith

-- @192:3-5 AlternatingLinearSpikes
theorem example_4_1_4 :
    let f := fun n : ℕ => (1+(-1:ℝ)^n)*n
    BddBelow (range f) ∧ ¬BddAbove (range f) := by
  intro f
  refine ⟨⟨0,?_⟩,?_⟩
  · rintro _ ⟨n,rfl⟩
    apply mul_nonneg _ (Nat.cast_nonneg _)
    have h := neg_le_abs ((-1:ℝ)^n)
    rw [abs_pow,abs_neg,abs_one,one_pow] at h
    linarith
  · rintro ⟨b,h⟩
    obtain ⟨n,e⟩ := exists_nat_gt |b|
    have k := h (mem_range_self (f := f) (2*n))
    simp [f,pow_mul] at k
    linarith [le_abs_self b,abs_nonneg b]

-- @192:3-5 NegativeSpikesAndBothAlternatingBounds
theorem p192_l03 :
    let f := fun n : ℕ => (1+(-1:ℝ)^n)*n
    let g := fun n : ℕ => (-1:ℝ)^n*n
    BddAbove (range (-f)) ∧ ¬BddBelow (range (-f)) ∧
    bounded (fun n => (-1:ℝ)^n) ∧ ¬BddAbove (range g) ∧ ¬BddBelow (range g) := by
  intro f g
  obtain ⟨⟨b,h⟩,k⟩ := example_4_1_4
  refine ⟨⟨-b,?_⟩,?_,⟨1,fun n => by simp [abs_pow]⟩,?_,?_⟩
  · rintro _ ⟨n,rfl⟩; exact neg_le_neg (h (mem_range_self n))
  · rintro ⟨l,u⟩
    apply k; refine ⟨-l,?_⟩
    rintro _ ⟨n,rfl⟩; exact le_neg.mpr (u (mem_range_self n))
  · rintro ⟨l,u⟩
    obtain ⟨n,e⟩ := exists_nat_gt |l|
    have t := u (mem_range_self (f := g) (2*n))
    simp [g,pow_mul] at t; linarith [le_abs_self l,abs_nonneg l]
  · rintro ⟨l,u⟩
    obtain ⟨n,e⟩ := exists_nat_gt |l|
    have t := u (mem_range_self (f := g) (2*n+1))
    simp [g,pow_succ,pow_mul] at t; linarith [neg_le_abs l,abs_nonneg l]

-- @199:9-39 AllGeometricEnvelopeCases
theorem example_4_1_13 (r : ℝ) :
    Extremes (fun n => r^n)
      (if 1 < |r| then ⊤ else if |r| = 1 then 1 else 0)
      (if r < -1 then ⊥ else if r = -1 then -1 else
        if 1 < r then ⊤ else if r = 1 then 1 else 0) := by
  rcases lt_trichotomy r (-1) with h|h|h
  · have q := splitEscape h
    have e := parity (x := fun n => r^n) (EReal.tendsto_coe_nhds_top_iff.mpr q.1)
      (EReal.tendsto_coe_nhds_bot_iff.mpr q.2)
    simpa [h,show 1 < |r| from lt_abs.mpr (.inr (by linarith))] using e
  · subst r; norm_num; exact exercise_4_1_25_a
  rcases lt_trichotomy r 1 with k|k|k
  · have p := abs_lt.mpr ⟨h,k⟩
    simpa [not_lt.mpr h.le,h.ne',k.ne,k.not_gt,p.not_gt,p.ne] using
      flat (EReal.tendsto_coe.mpr ((example_4_1_8 r).1 p))
  · subst r; norm_num; exact flat (by simp [liftSeq])
  · simpa [show 1 < |r| from k.trans_le (le_abs_self _),k,h.ne',h.not_gt]
      using flat (EReal.tendsto_coe_nhds_top_iff.mpr ((example_4_1_8 r).2.2 k))

-- @199:40-63 PolynomialAndAlternatingEnvelopeExamples
theorem p199_l40 :
    Extremes (fun n => (n:ℝ)^2) ⊤ ⊤ ∧
    Extremes (fun n => (-1:ℝ)^n*(1-1/n)) 1 (-1) ∧
    Extremes (fun n => (1+(-1:ℝ)^n)*n^2) ⊤ 0 := by
  refine ⟨flat (EReal.tendsto_coe_nhds_top_iff.mpr ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp
    tendsto_natCast_atTop_atTop)),?_,by simpa [add_comm] using exercise_4_1_24_a⟩
  simpa using oscillation (invN.const_sub 1)

lemma angleFour (j n : ℕ) :
    ((↑(4*n+j:ℕ):ℝ)*π/2) = j*π/2+n*(2*π) := by
  push_cast; ring

lemma polarQuarter (r : ℝ) (j : ℕ) (m : ℕ) :
    (1-r^(4*m+j))*sin ((↑(4*m+j:ℕ):ℝ)*π/2) =
      (1-(r^4)^m*r^j)*sin (j*π/2) := by
  rw [pow_add,pow_mul,angleFour,sin_add_nat_mul_two_pi]

-- @203:69-70 ModulatedQuarterTurns
theorem exercise_4_1_24_b (r : ℝ) :
    let u : EReal := if 1 < |r| then ⊤ else if r = -1 then 2 else if r = 1 then 0 else 1
    Extremes (fun n => (1-r^n)*sin (n*π/2)) u (-u) := by
  intro u
  let f := fun n : ℕ => (1-r^n)*sin (n*π/2)
  rcases lt_trichotomy |r| 1 with p|p|p
  · have t : Table f ![0,1,0,-1] := by
      convert! periodicTimes (d := 4) (by decide) (fun n => sin (n*π/2))
        (x := fun n => 1-r^n) (by simpa using ((example_4_1_8 r).1 p).const_sub 1)
        (fun j n => by rw [angleFour,sin_add_nat_mul_two_pi]) using 1
      ext j; fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.cons_val_three,show 3*π/2 = π/2+π by ring,sin_add_pi]
    have e := abs_lt.mp p
    simpa [u,p.not_gt,e.1.ne',e.2.ne] using extremes t 1 3
      (by intro j; fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.cons_val_three] <;> apply le_trans (b := (0:EReal)) <;> norm_num) (by intro j; fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.cons_val_three] <;> apply le_trans (b := (0:EReal)) <;> norm_num)
  · rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp p with k|k
    · subst r; norm_num [u]; exact flat (by simp [liftSeq])
    subst r
    have t : Table f ![0,2,0,-2] := by
      apply table (by decide)
      intro j; apply tendsto_const_nhds.congr'
      filter_upwards with n
      unfold liftSeq f; rw [polarQuarter]
      fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.cons_val_three,show 3*π/2 = π/2+π by ring,sin_add_pi] <;> rfl
    simpa [u] using extremes t 1 3 (by intro j; fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.cons_val_three] <;> apply le_trans (b := (0:EReal)) <;> norm_num)
      (by intro j; fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.cons_val_three] <;> apply le_trans (b := (0:EReal)) <;> norm_num)
  · have t := tendsto_pow_atTop_atTop_of_one_lt (show 1 < r^4 by
      rw [← Even.pow_abs (by decide : Even 4)]
      exact one_lt_pow₀ p (by decide))
    have h (j : ℕ) (k : Odd j) :
        Tendsto (fun m : ℕ => (r^4)^m*r^j-1) atTop (if 0 < r then atTop else atBot) := by
      split
      · rename_i q
        simpa using escapeUp (t.atTop_mul_const (pow_pos q j)) (v := fun _ => 0) tendsto_const_nhds
      · rename_i q
        have e : r < 0 := lt_of_le_of_ne (not_lt.mp q) (abs_pos.mp (one_pos.trans p))
        simpa using escapeDown (t.atTop_mul_const_of_neg (k.pow_neg e)) (v := fun _ => 0) tendsto_const_nhds
    have a := h 1 (by decide); have b := h 3 (by decide)
    have w (j : ℕ) : StrictMono (fun m => 4*m+j) := by intro m n l; dsimp; omega
    have e : (f ∘ (fun m => 4*m+1)) = Neg.neg ∘ (fun m : ℕ => (r^4)^m*r^1-1) := by
      ext m
      simp only [Function.comp_def,f,polarQuarter]; norm_num [neg_sub]
    have g : (f ∘ (fun m => 4*m+3)) = (fun m : ℕ => (r^4)^m*r^3-1) := by
      ext m
      simp only [Function.comp_def,f,polarQuarter]; norm_num [show 3*π/2 = π/2+π by ring,sin_add_pi,neg_sub]
    have l (j) (hj : Tendsto (f ∘ (fun m => 4*m+j)) atTop atBot) :
        eLow f = ⊥ := by
      apply le_bot_iff.mp
      exact (w j).tendsto_atTop.liminf_le_liminf_comp.trans_eq
        (EReal.tendsto_coe_nhds_bot_iff.mpr hj).liminf_eq
    have v (j) (hj : Tendsto (f ∘ (fun m => 4*m+j)) atTop atTop) :
        eHigh f = ⊤ := by
      apply top_le_iff.mp
      exact (EReal.tendsto_coe_nhds_top_iff.mpr hj).limsup_eq.symm.trans_le
        ((w j).tendsto_atTop.limsup_comp_le_limsup (u := liftSeq f))
    simp only [u,if_pos p,EReal.neg_top]
    by_cases q : 0 < r
    · rw [if_pos q] at a b
      exact ⟨v 3 (g.symm ▸ b),l 1 (by rw [e]; exact tendsto_neg_atTop_atBot.comp a)⟩
    · rw [if_neg q] at a b
      exact ⟨v 1 (by rw [e]; exact tendsto_neg_atBot_atTop.comp a),l 3 (g.symm ▸ b)⟩

-- @204:3-6 SquaredPowerRatioExtremes
theorem exercise_4_1_24_c (r : ℝ) (q : r ≠ -1) :
    Extremes (fun n => r^(2*n)/(1+r^n))
      (if 1 < |r| then ⊤ else if r = 1 then ↑((1:ℝ)/2) else 0)
      (if r < -1 then ⊥ else if 1 < r then ⊤ else if r = 1 then ↑((1:ℝ)/2) else 0) := by
  rcases lt_trichotomy |r| 1 with p|p|p
  · have h := (example_4_1_8 r).1 p
    have e := abs_lt.mp p
    simpa [p.not_gt,e.1.not_gt,e.2.not_gt,e.2.ne,← pow_mul,mul_comm,Pi.div_def,Pi.pow_def] using
      flat (EReal.tendsto_coe.mpr ((h.pow 2).div (h.const_add 1) (by norm_num)))
  · have k := ((abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp p).resolve_right q
    subst r; norm_num; exact flat (by simp [liftSeq])
  · let f := fun n : ℕ => r^(2*n)/(1+r^n)
    have w : Lim (fun n => (1+r^n)⁻¹) 0 := by
      have t := invPower p
      have s := t.div (t.add_const 1) (by norm_num)
      norm_num [Pi.div_def,Pi.add_def] at s
      refine s.congr' (Eventually.of_forall fun n => ?_)
      have z := pow_ne_zero n (abs_pos.mp (one_pos.trans p))
      rw [show (r^n)⁻¹+1 = (1+r^n)/r^n by field_simp,div_div_eq_mul_div,
        inv_mul_cancel₀ z,one_div]
    have e : f =ᶠ[atTop] fun n => r^n-1+(1+r^n)⁻¹ := by
      filter_upwards [eventually_gt_atTop 0] with n hn
      have k : 1+r^n ≠ 0 := by
        intro h
        have j := one_lt_pow₀ p hn.ne'
        rw [← abs_pow,show r^n = -1 by linarith] at j; norm_num at j
      unfold f; rw [mul_comm 2,pow_mul]; field_simp; ring
    rcases lt_abs.mp p with h|h
    · have k := (escapeUp ((example_4_1_8 r).2.2 h) w).congr' e.symm
      simpa [p,h,show ¬r < -1 by linarith] using flat (EReal.tendsto_coe_nhds_top_iff.mpr k)
    · have hr : r < -1 := by linarith
      have k := splitEscape hr
      have a := (escapeUp k.1 (w.comp oddsStrict.tendsto_atTop)).congr'
        (e.symm.comp_tendsto oddsStrict.tendsto_atTop)
      have b := (escapeDown k.2 (w.comp evensStrict.tendsto_atTop)).congr'
        (e.symm.comp_tendsto evensStrict.tendsto_atTop)
      simpa [p,hr] using parity (x := f) (EReal.tendsto_coe_nhds_top_iff.mpr a)
        (EReal.tendsto_coe_nhds_bot_iff.mpr b)

abbrev AlternatingLinearSpikes := @example_4_1_4 -- 192:3-5
abbrev NegativeSpikesAndBothAlternatingBounds := @p192_l03 -- 192:3-5
abbrev AllGeometricEnvelopeCases := @example_4_1_13 -- 199:9-39
abbrev PolynomialAndAlternatingEnvelopeExamples := @p199_l40 -- 199:40-63
abbrev ModulatedQuarterTurns := @exercise_4_1_24_b -- 203:69-70
abbrev SquaredPowerRatioExtremes := @exercise_4_1_24_c -- 204:3-6

end Trench.IntroductionToRealAnalysis.Chapter04
