import Bartle.RealAnalysis.Chapter06.NewtonPolynomials

namespace Bartle.RealAnalysis.Chapter06
noncomputable section
open Set Filter Topology

theorem jumpBound {x l r u v : ℝ} {n : ℕ} (h : jumpB^[n] x ∈ Icc l r)
    (q : r ≤ 1 ∧ (r ≤ 0 ∨ 0 ≤ l) ∧
      ((0 < slopeB l ∧ 0 < slopeB r) ∨ (slopeB l < 0 ∧ slopeB r < 0)) ∧
      jumpB l ∈ Icc u v ∧ jumpB r ∈ Icc u v) :
    jumpB^[n+1] x ∈ Icc u v := by
  obtain ⟨w,s,b,p,k⟩ := q
  have B (t : ℝ) (ht : t ∈ Icc l r) : slopeB t ≠ 0 := by
    unfold slopeB at *
    obtain ⟨i,j⟩ := ht
    rcases s with a|a <;> rcases b with ⟨d,e⟩|⟨d,e⟩ <;> nlinarith
  let G := fun t => 6*t*cubicB t/(slopeB t)^2
  have A (t : ℝ) (ht : t ∈ Icc l r) : HasDerivAt jumpB (G t) t := by
    have H : HasDerivAt cubicB (slopeB t) t := ((p174_l11 t).sub (hasDerivAt_id' t)).sub_const 1
    have K : HasDerivAt slopeB (6*t) t := by
      convert ((p170_l55 t).const_mul 3).sub_const 1 using 1 <;> first | rfl | ring
    have nz := B t ht
    convert (hasDerivAt_id' t).sub (H.div K nz) using 1 <;> try rfl
    unfold G; generalize slopeB t = s at nz ⊢; field_simp [nz] <;> ring
  have H : Relative jumpB G (Icc l r) := fun t ht => (A t ht).hasDerivWithinAt
  have P (a b : ℝ) (i : a ∈ Icc l r) (j : b ∈ Icc l r) (z : a ≤ b) :
      (r ≤ 0 → jumpB a ≤ jumpB b) ∧ (0 ≤ l → jumpB b ≤ jumpB a) := by
    rcases z.eq_or_lt with rfl|z
    · simp
    obtain ⟨c,m,e⟩ := segment ordConnected_Icc H i j z
    have t := smallCubic (m.2.trans w)
    constructor
    · intro y
      apply sub_nonneg.mp
      rw [e]
      exact mul_nonneg (div_nonneg (mul_nonneg_of_nonpos_of_nonpos
        (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (m.2.trans y)) t.le)
        (sq_nonneg _)) (sub_nonneg.mpr z.le)
    intro y
    apply sub_nonpos.mp
    rw [e]
    exact mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by norm_num) (y.trans m.1)) t.le)
      (sq_nonneg _)) (sub_nonneg.mpr z.le)
  have L := P l _ (left_mem_Icc.mpr (h.1.trans h.2)) h h.1
  have R := P _ r h (right_mem_Icc.mpr (h.1.trans h.2)) h.2
  rw [Function.iterate_succ_apply']
  exact s.elim (fun d => ⟨p.1.trans (L.1 d),(R.1 d).trans k.2⟩)
    (fun d => ⟨k.1.trans (R.2 d),(L.2 d).trans p.2⟩)

theorem exercise_6_4_21_b {r : ℝ} (p : 1 < r) (z : cubicB r = 0) :
    jumpB 0 = -1 ∧ jumpB^[3] 0 = -3 ∧ jumpB^[15] 0 ∈ Icc 2.78 2.79 ∧
      Tendsto (runNewton cubicB slopeB 0) atTop (𝓝 r) := by
  have h0 : jumpB^[0] 0 ∈ Icc 0 0 := by simp
  -- interval certificate from zero
  have h1 := jumpBound h0 (u := -1) (v := -1)
    (by norm_num [jumpB,p201_l18,cubicB,slopeB])
  have h2 := jumpBound h1 (u := -0.5) (v := -0.5)
    (by norm_num [jumpB,p201_l18,cubicB,slopeB])
  have h3 := jumpBound h2 (u := -3) (v := -3)
    (by norm_num [jumpB,p201_l18,cubicB,slopeB])
  have h4 := jumpBound h3 (u := -2.038461538461538462) (v := -2.038461538461538461)
    (by norm_num [jumpB,p201_l18,cubicB,slopeB])
  have h5 := jumpBound h4 (u := -1.390282147216736303) (v := -1.390282147216736301)
    (by norm_num [jumpB,p201_l18,cubicB,slopeB])
  have h6 := jumpBound h5 (u := -0.91161189771792709) (v := -0.911611897717927087)
    (by norm_num [jumpB,p201_l18,cubicB,slopeB])
  have h7 := jumpBound h6 (u := -0.345028496748169301) (v := -0.345028496748169294)
    (by norm_num [jumpB,p201_l18,cubicB,slopeB])
  have h8 := jumpBound h7 (u := -1.427750704027270874) (v := -1.427750704027270848)
    (by norm_num [jumpB,p201_l18,cubicB,slopeB])
  have h9 := jumpBound h8 (u := -0.942417912509483297) (v := -0.942417912509483275)
    (by norm_num [jumpB,p201_l18,cubicB,slopeB])
  have h10 := jumpBound h9 (u := -0.40494935719938035) (v := -0.404949357199380309)
    (by norm_num [jumpB,p201_l18,cubicB,slopeB])
  have h11 := jumpBound h10 (u := -1.706904645182856118) (v := -1.706904645182855862)
    (by norm_num [jumpB,p201_l18,cubicB,slopeB])
  have h12 := jumpBound h11 (u := -1.155756361074816766) (v := -1.155756361074816578)
    (by norm_num [jumpB,p201_l18,cubicB,slopeB])
  have h13 := jumpBound h12 (u := -0.694191813329550565) (v := -0.694191813329550364)
    (by norm_num [jumpB,p201_l18,cubicB,slopeB])
  have h14 := jumpBound h13 (u := 0.742494298720652015) (v := 0.742494298720654715)
    (by norm_num [jumpB,p201_l18,cubicB,slopeB])
  have h15 := jumpBound h14 (u := 2.781295940678250709) (v := 2.781295940678288214)
    (by norm_num [jumpB,p201_l18,cubicB,slopeB])
  have W : jumpB^[15] 0 ∈ Icc 2.78 2.79 := Icc_subset_Icc (by norm_num) (by norm_num) h15
  exact ⟨by norm_num [jumpB,p201_l18,cubicB,slopeB],
    by norm_num [Function.iterate_succ_apply',jumpB,p201_l18,cubicB,slopeB],W,
    shiftNewton 15 (positiveBasin (by linarith [W.1] : 1 < jumpB^[15] 0) p z)⟩

theorem exercise_6_4_21_c {r : ℝ} (p : 1 < r) (z : cubicB r = 0) :
    jumpB^[61] (-2) ∈ Icc 1.07 1.09 ∧ Tendsto (runNewton cubicB slopeB (-2)) atTop (𝓝 r) := by
  have h0 : jumpB^[0] (-2) ∈ Icc (-2) (-2) := by simp
  -- interval certificate from minus two
  have h1 := jumpBound h0 (u := -1.363636363636363637) (v := -1.363636363636363636)
    (by norm_num [jumpB,p201_l18,cubicB,slopeB])
  have h2 := jumpBound h1 (u := -0.889235313423039056) (v := -0.889235313423039054)
    (by norm_num [jumpB,p201_l18,cubicB,slopeB])
  have h3 := jumpBound h2 (u := -0.296094917226826535) (v := -0.296094917226826529)
    (by norm_num [jumpB,p201_l18,cubicB,slopeB])
  have h4 := jumpBound h3 (u := -1.286435236425292538) (v := -1.286435236425292523)
    (by norm_num [jumpB,p201_l18,cubicB,slopeB])
  have h5 := jumpBound h4 (u := -0.821712873111318311) (v := -0.821712873111318296)
    (by norm_num [jumpB,p201_l18,cubicB,slopeB])
  have h6 := jumpBound h5 (u := -0.106919848352964514) (v := -0.106919848352964461)
    (by norm_num [jumpB,p201_l18,cubicB,slopeB])
  have h7 := jumpBound h6 (u := -1.032982117999289874) (v := -1.03298211799928984)
    (by norm_num [jumpB,p201_l18,cubicB,slopeB])
  have h8 := jumpBound h7 (u := -0.547208509419064737) (v := -0.547208509419064689)
    (by norm_num [jumpB,p201_l18,cubicB,slopeB])
  have h9 := jumpBound h8 (u := -6.611274711607739044) (v := -6.611274711607729645)
    (by norm_num [jumpB,p201_l18,cubicB,slopeB])
  have h10 := jumpBound h9 (u := -4.433702585989301538) (v := -4.433702585989295298)
    (by norm_num [jumpB,p201_l18,cubicB,slopeB])
  have h11 := jumpBound h10 (u := -2.989538057557559487) (v := -2.98953805755755535)
    (by norm_num [jumpB,p201_l18,cubicB,slopeB])
  have h12 := jumpBound h11 (u := -2.03149681353312124) (v := -2.031496813533118484)
    (by norm_num [jumpB,p201_l18,cubicB,slopeB])
  have h13 := jumpBound h12 (u := -1.385464953166749485) (v := -1.385464953166747577)
    (by norm_num [jumpB,p201_l18,cubicB,slopeB])
  have h14 := jumpBound h13 (u := -0.907597055286218247) (v := -0.907597055286216654)
    (by norm_num [jumpB,p201_l18,cubicB,slopeB])
  have h15 := jumpBound h14 (u := -0.336619871936834759) (v := -0.336619871936831392)
    (by norm_num [jumpB,p201_l18,cubicB,slopeB])
  have h16 := jumpBound h15 (u := -1.399435759713929373) (v := -1.399435759713918422)
    (by norm_num [jumpB,p201_l18,cubicB,slopeB])
  have h17 := jumpBound h16 (u := -0.919205535593937097) (v := -0.919205535593928038)
    (by norm_num [jumpB,p201_l18,cubicB,slopeB])
  have h18 := jumpBound h17 (u := -0.360528371347781163) (v := -0.360528371347762975)
    (by norm_num [jumpB,p201_l18,cubicB,slopeB])
  have h19 := jumpBound h18 (u := -1.485558279469244839) (v := -1.485558279469172282)
    (by norm_num [jumpB,p201_l18,cubicB,slopeB])
  have h20 := jumpBound h19 (u := -0.988659250382670768) (v := -0.988659250382613593)
    (by norm_num [jumpB,p201_l18,cubicB,slopeB])
  have h21 := jumpBound h20 (u := -0.482691252018452526) (v := -0.482691252018363719)
    (by norm_num [jumpB,p201_l18,cubicB,slopeB])
  have h22 := jumpBound h21 (u := -2.5747641103658949) (v := -2.57476411036410743)
    (by norm_num [jumpB,p201_l18,cubicB,slopeB])
  have h23 := jumpBound h22 (u := -1.754443579748158104) (v := -1.754443579746958826)
    (by norm_num [jumpB,p201_l18,cubicB,slopeB])
  have h24 := jumpBound h23 (u := -1.190229561604823002) (v := -1.19022956160395797)
    (by norm_num [jumpB,p201_l18,cubicB,slopeB])
  have h25 := jumpBound h24 (u := -0.729942532161342517) (v := -0.729942532160467597)
    (by norm_num [jumpB,p201_l18,cubicB,slopeB])
  have h26 := jumpBound h25 (u := 0.371209564660943322) (v := 0.371209564667993969)
    (by norm_num [jumpB,p201_l18,cubicB,slopeB])
  have h27 := jumpBound h26 (u := -1.87910550270260071) (v := -1.879105502642359599)
    (by norm_num [jumpB,p201_l18,cubicB,slopeB])
  have h28 := jumpBound h27 (u := -1.279082674550740457) (v := -1.279082674508258586)
    (by norm_num [jumpB,p201_l18,cubicB,slopeB])
  have h29 := jumpBound h28 (u := -0.815036961405002036) (v := -0.815036961366290337)
    (by norm_num [jumpB,p201_l18,cubicB,slopeB])
  have h30 := jumpBound h29 (u := -0.08343010674244534) (v := -0.083430106602949132)
    (by norm_num [jumpB,p201_l18,cubicB,slopeB])
  have h31 := jumpBound h30 (u := -1.020140880612144453) (v := -1.020140880545339783)
    (by norm_num [jumpB,p201_l18,cubicB,slopeB])
  have h32 := jumpBound h31 (u := -0.529341472048258865) (v := -0.529341471953686523)
    (by norm_num [jumpB,p201_l18,cubicB,slopeB])
  have h33 := jumpBound h32 (u := -4.412711399237709759) (v := -4.412711391919727893)
    (by norm_num [jumpB,p201_l18,cubicB,slopeB])
  have h34 := jumpBound h33 (u := -2.975627534322448122) (v := -2.975627529472950091)
    (by norm_num [jumpB,p201_l18,cubicB,slopeB])
  have h35 := jumpBound h34 (u := -2.022234993565295713) (v := -2.022234990336168038)
    (by norm_num [jumpB,p201_l18,cubicB,slopeB])
  have h36 := jumpBound h35 (u := -1.379053653614350467) (v := -1.379053651377983833)
    (by norm_num [jumpB,p201_l18,cubicB,slopeB])
  have h37 := jumpBound h36 (u := -0.902233159848259274) (v := -0.902233157973105731)
    (by norm_num [jumpB,p201_l18,cubicB,slopeB])
  have h38 := jumpBound h37 (u := -0.325142885238070599) (v := -0.325142881175854029)
    (by norm_num [jumpB,p201_l18,cubicB,slopeB])
  have h39 := jumpBound h38 (u := -1.363781482838787966) (v := -1.363781470784819215)
    (by norm_num [jumpB,p201_l18,cubicB,slopeB])
  have h40 := jumpBound h39 (u := -0.889358332614385494) (v := -0.889358322396642724)
    (by norm_num [jumpB,p201_l18,cubicB,slopeB])
  have h41 := jumpBound h40 (u := -0.296378540905829578) (v := -0.296378517355771278)
    (by norm_num [jumpB,p201_l18,cubicB,slopeB])
  have h42 := jumpBound h41 (u := -1.287113025187377689) (v := -1.287112968851287675)
    (by norm_num [jumpB,p201_l18,cubicB,slopeB])
  have h43 := jumpBound h42 (u := -0.822325886310961385) (v := -0.822325835375475635)
    (by norm_num [jumpB,p201_l18,cubicB,slopeB])
  have h44 := jumpBound h43 (u := -0.109021680209670971) (v := -0.109021505941189377)
    (by norm_num [jumpB,p201_l18,cubicB,slopeB])
  have h45 := jumpBound h44 (u := -1.034288196881617448) (v := -1.034288087506632535)
    (by norm_num [jumpB,p201_l18,cubicB,slopeB])
  have h46 := jumpBound h45 (u := -0.548991952796509378) (v := -0.548991803698539583)
    (by norm_num [jumpB,p201_l18,cubicB,slopeB])
  have h47 := jumpBound h46 (u := -6.982381184866948542) (v := -6.982348212172040371)
    (by norm_num [jumpB,p201_l18,cubicB,slopeB])
  have h48 := jumpBound h47 (u := -4.680081860491843389) (v := -4.680059966639933027)
    (by norm_num [jumpB,p201_l18,cubicB,slopeB])
  have h49 := jumpBound h48 (u := -3.152817222383197847) (v := -3.152802712192013203)
    (by norm_num [jumpB,p201_l18,cubicB,slopeB])
  have h50 := jumpBound h49 (u := -2.140110234855186569) (v := -2.140100589872728567)
    (by norm_num [jumpB,p201_l18,cubicB,slopeB])
  have h51 := jumpBound h50 (u := -1.460235677754836776) (v := -1.460229068674735573)
    (by norm_num [jumpB,p201_l18,cubicB,slopeB])
  have h52 := jumpBound h51 (u := -0.968578424276379921) (v := -0.968573149101045644)
    (by norm_num [jumpB,p201_l18,cubicB,slopeB])
  have h53 := jumpBound h52 (u := -0.450461726082783632) (v := -0.450452971939326218)
    (by norm_num [jumpB,p201_l18,cubicB,slopeB])
  have h54 := jumpBound h53 (u := -2.088646102607040635) (v := -2.088547042471807134)
    (by norm_num [jumpB,p201_l18,cubicB,slopeB])
  have h55 := jumpBound h54 (u := -1.424897029294536038) (v := -1.424828859724016121)
    (by norm_num [jumpB,p201_l18,cubicB,slopeB])
  have h56 := jumpBound h55 (u := -0.940096605283535719) (v := -0.940041105097802094)
    (by norm_num [jumpB,p201_l18,cubicB,slopeB])
  have h57 := jumpBound h56 (u := -0.4006917164927749) (v := -0.400589447862642503)
    (by norm_num [jumpB,p201_l18,cubicB,slopeB])
  have h58 := jumpBound h57 (u := -1.681015196874261433) (v := -1.680408228124620711)
    (by norm_num [jumpB,p201_l18,cubicB,slopeB])
  have h59 := jumpBound h58 (u := -1.136815591141011025) (v := -1.136370007013428067)
    (by norm_num [jumpB,p201_l18,cubicB,slopeB])
  have h60 := jumpBound h59 (u := -0.673720366249273429) (v := -0.673230972001180654)
    (by norm_num [jumpB,p201_l18,cubicB,slopeB])
  have h61 := jumpBound h60 (u := 1.073819789287817894) (v := 1.083425599539927579)
    (by norm_num [jumpB,p201_l18,cubicB,slopeB])
  have W : jumpB^[61] (-2) ∈ Icc 1.07 1.09 := Icc_subset_Icc (by norm_num) (by norm_num) h61
  exact ⟨W,shiftNewton 61 (positiveBasin (by linarith [W.1] : 1 < jumpB^[61] (-2)) p z)⟩

abbrev ZeroCubicStart := @exercise_6_4_21_b
abbrev NegativeCubicStart := @exercise_6_4_21_c

end
end Bartle.RealAnalysis.Chapter06
