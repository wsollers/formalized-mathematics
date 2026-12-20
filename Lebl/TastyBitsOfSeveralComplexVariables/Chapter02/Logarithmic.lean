import Lebl.TastyBitsOfSeveralComplexVariables.Chapter02.ReinhardtSeries
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter02.DiscPullback
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter02.Maximum

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter02
open Chapter01 Set Metric Filter
open scoped Topology
variable {n : ℕ} {U : Set (Space n)}

private abbrev Logs (n : ℕ) := Fin n → ℝ
private def positivePoint (x : Logs n) : Space n := fun i => Real.exp (x i)

private lemma positive_norm (x : Logs n) (i) : ‖positivePoint x i‖ = Real.exp (x i) := by
  simp [positivePoint,abs_of_pos (Real.exp_pos _)]

private lemma log_equiv (d : p025_l06 U) {z : Space n} (nz : ∀ i, z i ≠ 0) :
    z ∈ U ↔ positivePoint (fun i => Real.log ‖z i‖) ∈ U := by
  have eq (i) : ‖positivePoint (fun i => Real.log ‖z i‖) i‖ = ‖z i‖ := by
    rw [positive_norm,Real.exp_log (norm_pos_iff.mpr (nz i))]
  exact ⟨fun h => d.2 z h _ fun i => (eq i).le,fun h => d.2 _ h z fun i => (eq i).ge⟩

-- Project away the coordinates missing from the support of the exterior
-- point. Separation in the unprojected log image alone would miss axes.
theorem exercise_2_6_17 (h : p102_l19 U) :
    U = ⋂ (a : Logs n) (_ : ∀ i, 0 ≤ a i) (β : ℝ) (_ : U ⊆ p102_l25 a β), p102_l25 a β := by
  classical
  obtain ⟨d,C,c,crit⟩ := h
  refine Subset.antisymm (subset_iInter fun a => subset_iInter fun _ =>
    subset_iInter fun β => subset_iInter fun s => s) ?_
  intro z hz
  by_contra out
  let q : Logs n := fun i => Real.log ‖z i‖
  let L (x : Logs n) : Space n := fun i => if z i = 0 then 0 else Real.exp (x i)
  let A := {x : Logs n | ∃ y ∈ C, ∀ i, z i ≠ 0 → x i ≤ y i}
  have eq : A = L ⁻¹' U := by
    ext x
    constructor
    · rintro ⟨y,hy,le⟩
      have nz (i) : positivePoint y i ≠ 0 := norm_pos_iff.mp (by
        rw [positive_norm]; exact Real.exp_pos _)
      have b := (crit (positivePoint y) nz).mpr (by simpa only [positive_norm,Real.log_exp] using hy)
      apply d.2 _ b
      intro i
      rw [positive_norm]
      by_cases e : z i = 0
      · simp [L,e,(Real.exp_pos _).le]
      · simpa [L,e,abs_of_pos (Real.exp_pos _)] using Real.exp_le_exp.mpr (le i e)
    · intro m
      obtain ⟨w,hw,b⟩ := larger_corner d (show L x ∈ U from m)
      have pos (i) := (norm_nonneg _).trans_lt (b i)
      refine ⟨_,(crit w (fun i => norm_pos_iff.mp (pos i))).mp hw,fun i hi => ?_⟩
      rw [← Real.exp_le_exp,Real.exp_log (pos i)]
      simpa [L,hi,abs_of_pos (Real.exp_pos _)] using (b i).le
  have op : IsOpen A := by
    rw [eq]; apply d.1.1.preimage
    apply continuous_pi
    intro i
    by_cases e : z i = 0 <;> simp [L,e] <;> fun_prop
  have cv : Convex ℝ A := by
    rintro x ⟨u,hu,xu⟩ y ⟨v,hv,yv⟩ a b ha hb e
    exact ⟨_,c hu hv ha hb e,fun i hi => add_le_add (mul_le_mul_of_nonneg_left (xu i hi) ha)
      (mul_le_mul_of_nonneg_left (yv i hi) hb)⟩
  have miss : q ∉ A := by
    rw [eq]; intro m
    apply out
    apply d.2 (L q) m
    intro i
    by_cases e : z i = 0
    · simp [e]
    · simp [L,e,q,Real.exp_log (norm_pos_iff.mpr e)]
  obtain ⟨f,sep⟩ := geometric_hahn_banach_open_point cv op miss
  let e (i : Fin n) : Logs n := Pi.single i 1
  let a (i) := f (e i)
  have form (x : Logs n) : f x = ∑ i, x i * a i := by
    have r : (∑ i, x i • e i) = x := by
      funext j
      simp [Finset.sum_apply,e,Pi.single_apply]
    calc
      f x = f (∑ i, x i • e i) := congrArg f r.symm
      _ = _ := by simp [map_sum,map_smul,a,smul_eq_mul]
  obtain ⟨u,hu⟩ := d.1.2.nonempty
  obtain ⟨w,hw,lt⟩ := larger_corner d hu
  let y := fun i => Real.log ‖w i‖
  have cy : y ∈ C := (crit w (fun i => norm_pos_iff.mp
    ((norm_nonneg _).trans_lt (lt i)))).mp hw
  have ay : y ∈ A := ⟨y,cy,fun _ _ => le_rfl⟩
  have dual (v : Logs n) (neg : ∀ i, z i ≠ 0 → v i ≤ 0) : f v ≤ 0 := by
    by_contra! pos
    let t := (f q - f y) / f v
    have ht := div_pos (sub_pos.mpr (sep y ay)) pos
    have s : y + t • v ∈ A := ⟨y,cy,fun i hi =>
      add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos ht.le (neg i hi))⟩
    have b := sep _ s
    rw [map_add,map_smul,smul_eq_mul,show t * f v = f q - f y from div_mul_cancel₀ _ pos.ne'] at b
    linarith
  have nn (i) : 0 ≤ a i := by
    have m := dual (-e i) (by intro j _; simp [e,Pi.single_apply]; split <;> simp)
    simpa [a] using m
  have vanish (i) (hi : z i = 0) : a i = 0 := by
    apply le_antisymm _ (nn i)
    apply dual
    intro j hj
    have ne : j ≠ i := fun t => hj (by rw [t]; exact hi)
    simp [e,Pi.single_apply,ne,ne.symm]
  have atPoint (v : Space n) (hv : ∀ i, v i = 0 → a i = 0) :
      (∏ i, ‖v i‖ ^ a i) = Real.exp (f (fun i => Real.log ‖v i‖)) := by
    rw [form,Real.exp_sum]
    apply Finset.prod_congr rfl
    intro i _
    by_cases hi : v i = 0
    · simp [hv i hi]
    · rw [Real.rpow_def_of_pos (norm_pos_iff.mpr hi)]
  have sub : U ⊆ p102_l25 a (f q) := by
    intro v hv
    obtain ⟨b,hb,l⟩ := larger_corner d hv
    have nb (i) := norm_pos_iff.mp ((norm_nonneg _).trans_lt (l i))
    have m : (fun i => Real.log ‖b i‖) ∈ A :=
      ⟨_,(crit b nb).mp hb,fun _ _ => le_rfl⟩
    change (∏ i, ‖v i‖ ^ a i) < Real.exp (f q)
    apply lt_of_le_of_lt (Finset.prod_le_prod
      (fun i _ => Real.rpow_nonneg (norm_nonneg _) _) (fun i _ =>
        Real.rpow_le_rpow (norm_nonneg _) (l i).le (nn i)))
    rw [atPoint b (fun i t => (nb i t).elim)]
    exact Real.exp_lt_exp.mpr (sep _ m)
  have bad : (∏ i, ‖z i‖ ^ a i) < Real.exp (f q) :=
    mem_iInter.mp (mem_iInter.mp (mem_iInter.mp (mem_iInter.mp hz a) nn) (f q)) sub
  exact bad.ne (atPoint z vanish)
abbrev WeightedIntersection := @exercise_2_6_17

theorem exercise_2_6_20 (h : p102_l19 U) : p098_l96 U ∧ definition_2_1_1 U := by
  have b : p098_l96 U := by
    refine ⟨h.1.1,fun K k => ⟨hull_bound_norm k,fun x hx => ?_⟩⟩
    rw [exercise_2_6_17 h]
    exact mem_iInter.mpr fun _ => mem_iInter.mpr fun ha => mem_iInter.mpr fun _ =>
      mem_iInter.mpr fun sub => weighted_hull h.1 k hx ha sub
  exact ⟨b,theorem_2_6_3_iii_i b⟩
abbrev LogConvexHolomorphic := @exercise_2_6_20

private def boxAt (x y : Logs n) (r : ℝ) (q : ℝ × Space n) : Space n :=
  fun i => (r : ℂ) * q.2 i * Real.exp (x i + q.1 * (y i - x i))

private def parameters (n : ℕ) : Set (ℝ × Space n) :=
  Icc 0 1 ×ˢ closedBall 0 1

private lemma compact_params (n : ℕ) : IsCompact (parameters n) :=
  isCompact_Icc.prod (isCompact_closedBall _ _)

private lemma box_cont (x y : Logs n) : Continuous (Function.uncurry (boxAt x y)) := by
  unfold Function.uncurry boxAt
  fun_prop

private lemma box_fixed (x y : Logs n) (r : ℝ) : Continuous (boxAt x y r) :=
  (box_cont x y).comp (continuous_const.prodMk continuous_id)

-- Moving along a complex exponential rescales every radius according to
-- the real part of the parameter. The imaginary part only rotates phases.
private lemma box_max {f : Space n → ℝ} (o : IsOpen U) (c : ContinuousOn f U)
    (psh : p084_l03 U (fun z => f z)) {x y : Logs n} {r M : ℝ}
    (fit : MapsTo (boxAt x y r) (parameters n) U)
    (edge : ∀ q ∈ parameters n, q.1 = 0 ∨ q.1 = 1 → f (boxAt x y r q) ≤ M) :
    ∀ q ∈ parameters n, f (boxAt x y r q) ≤ M := by
  intro p hp
  obtain ⟨q,hq,m⟩ := (compact_params n).exists_isMaxOn ⟨p,hp⟩
    (c.comp (box_fixed x y r).continuousOn fit)
  apply (m hp).trans
  by_cases b : q.1 = 0 ∨ q.1 = 1
  · exact edge q hq b
  let a : ℂ := ((1/2 - q.1 : ℝ) : ℂ)
  let B := ball a (1/2)
  have h0 : (0:ℂ) ∈ B := by
    rw [show B = ball a (1/2) by rfl,mem_ball,dist_zero_left,Complex.norm_real,Real.norm_eq_abs]
    have t := lt_of_le_of_ne hq.1.1 (Ne.symm (not_or.mp b).1)
    have u := lt_of_le_of_ne hq.1.2 (not_or.mp b).2
    exact abs_lt.mpr ⟨by linarith,by linarith⟩
  let R (w : ℂ) : ℝ × Space n :=
    (q.1+w.re,fun i => q.2 i * Complex.exp (Complex.I * w.im * (y i - x i)))
  have inside : MapsTo R (closure B) (parameters n) := by
    intro w hw
    have l := mem_closedBall.mp (closure_ball_subset_closedBall hw)
    rw [dist_eq_norm] at l
    have j := abs_le.mp ((Complex.abs_re_le_norm _).trans l)
    simp only [Complex.sub_re,a,Complex.ofReal_re] at j
    refine ⟨⟨by change 0 ≤ q.1 + w.re; linarith,by change q.1 + w.re ≤ 1; linarith⟩,?_⟩
    rw [mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    have nrm := (norm_le_pi_norm q.2 i).trans (show ‖q.2‖ ≤ 1 by simpa using hq.2)
    simpa [R,norm_mul,Complex.norm_exp] using nrm
  let F (w : ℂ) : Space n := fun i => boxAt x y r q i * Complex.exp (w * (y i - x i))
  have df : Differentiable ℂ F := by unfold F; fun_prop
  have e (w) : F w = boxAt x y r (R w) := by
    funext i
    simp only [F,R,boxAt,Complex.ofReal_exp,Complex.ofReal_add,Complex.ofReal_mul,
      Complex.ofReal_sub,mul_assoc,← Complex.exp_add]
    congr 3
    rw [Chapter00.p006_l17 w]
    simp <;> ring
  have map : MapsTo F (closure B) U := by
    intro w hw
    rw [e]; exact fit (inside hw)
  have cont : ContinuousOn (fun w => (f (F w) : EReal)) (closure B) :=
    continuous_coe_real_ereal.comp_continuousOn (c.comp df.continuous.continuousOn map)
  have sh : p078_l30 B (fun w => ↑(f (F w))) := by
    refine ⟨fun _ _ => EReal.coe_ne_top _,(cont.mono subset_closure).upperSemicontinuousOn,?_⟩
    intro z δ hδ sub g cg hg rim
    exact compare_curve o psh hδ df.differentiableOn df.continuous.continuousOn
      (map.mono_left (sub.trans subset_closure)) cg hg rim
  have z0 : F 0 = boxAt x y r q := by funext i; simp [F]
  have max0 : IsMaxOn (fun w => (f (F w) : EReal)) B 0 := by
    intro w hw
    simp only [z0,e w,EReal.coe_le_coe_iff]
    change f (F w) ≤ f (boxAt x y r q)
    rw [e w]; exact m (inside (subset_closure hw))
  have flat := (proposition_2_4_4 ⟨isOpen_ball,isConnected_ball (by norm_num)⟩ sh h0 max0
    ).of_subset_closure cont continuousOn_const subset_closure Subset.rfl
  let v := -(q.1 : ℂ)
  have hv : v ∈ closure B := by
    rw [show B = ball a (1/2) by rfl,closure_ball _ (by norm_num),mem_closedBall,dist_eq_norm]
    have eq : v - a = ((-(1/2) : ℝ) : ℂ) := by simp [v,a]; ring
    rw [eq]; norm_num
  have same : f (F v) = f (F 0) := EReal.coe_injective (flat hv)
  rw [z0,e v] at same
  exact same.ge.trans (edge _ (inside hv) (.inl (by simp [R,v])))

theorem exercise_2_6_18 (d : p025_l06 U) (h : p092_l09 U) : p102_l19 U := by
  obtain ⟨_,f,c,s,k⟩ := h
  refine ⟨d,positivePoint ⁻¹' U,?_,fun _ nz => log_equiv d nz⟩
  intro x hx y hy a b ha hb hab
  let T := boxAt x y
  let A := {r : ℝ | MapsTo (T r) (parameters n) U}
  have op : IsOpen A := by
    apply isOpen_iff_mem_nhds.mpr
    intro r hr
    exact (show ∀ᶠ t in 𝓝 r, ∀ q ∈ parameters n, T t q ∈ U from
      (compact_params n).eventually_forall_of_forall_eventually fun q hq =>
        (box_cont x y).continuousAt.preimage_mem_nhds (d.1.1.mem_nhds (hr hq)))
  have init : (0:ℝ) ∈ A := by
    intro q _
    apply d.2 (positivePoint x) hx
    intro i; simp [T,boxAt]
  let K := (Icc (0:ℝ) 1 ×ˢ parameters n) ∩
    {p : ℝ × ℝ × Space n | p.2.1 = 0 ∨ p.2.1 = 1}
  have ck : IsCompact K := (isCompact_Icc.prod (compact_params n)).inter_right
    ((isClosed_eq continuous_snd.fst continuous_const).union
      (isClosed_eq continuous_snd.fst continuous_const))
  have sub : MapsTo (Function.uncurry T) K U := by
    rintro ⟨r,q⟩ ⟨⟨hr,hq⟩,e⟩
    have bnd (i) : ‖(r : ℂ) * q.2 i‖ ≤ 1 := by
      rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hr.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) hr.2).trans
        ((norm_le_pi_norm q.2 i).trans (by simpa using hq.2))
    rcases (show q.1 = 0 ∨ q.1 = 1 from e) with u|u
    · apply d.2 (positivePoint x) hx
      intro i
      simpa [Function.uncurry,T,boxAt,positivePoint,u,norm_mul] using
        mul_le_of_le_one_left (norm_nonneg ((Real.exp (x i) : ℝ) : ℂ)) (bnd i)
    · apply d.2 (positivePoint y) hy
      intro i
      simpa [Function.uncurry,T,boxAt,positivePoint,u,norm_mul] using
        mul_le_of_le_one_left (norm_nonneg ((Real.exp (y i) : ℝ) : ℂ)) (bnd i)
  obtain ⟨M,l⟩ := ck.bddAbove_image (c.comp (box_cont x y).continuousOn sub)
  have inc : Icc (0:ℝ) 1 ⊆ A := by
    apply isPreconnected_Icc.subset_of_closure_inter_subset op
      ⟨0,left_mem_Icc.mpr zero_le_one,init⟩
    rintro r ⟨hr,ri⟩ q hq
    -- Approach r from A. Intersecting with the interval is necessary for
    -- the uniform endpoint estimates, including at r = 1.
    have bound (t : ℝ) (ht : t ∈ A) (ti : t ∈ Icc (0:ℝ) 1) : f (T t q) ≤ M :=
      box_max d.1.1 c s ht (fun p hp e => l ⟨(t,p),⟨⟨ti,hp⟩,e⟩,rfl⟩) q hq
    have hc : Continuous (fun t => T t q) := (box_cont x y).comp
      (continuous_id.prodMk continuous_const)
    apply (k (M+1)).2
    by_cases z : r = 0
    · subst r
      exact subset_closure ⟨init hq,(bound 0 init ri).trans_lt (lt_add_one _)⟩
    have pos := lt_of_le_of_ne ri.1 (Ne.symm z)
    have near : r ∈ closure (A ∩ Icc (0:ℝ) 1) := by
      apply mem_closure_iff_nhds.mpr
      intro V hv
      obtain ⟨t,tv,ta⟩ := mem_closure_iff_nhds.mp hr _ (inter_mem hv (lt_mem_nhds pos))
      have le (u v : ℝ) (ua : u ∈ A) (v0 : 0 ≤ v) (vu : v ≤ u) : v ∈ A := by
        intro p hp
        apply d.2 _ (ua hp)
        intro i
        simp only [T,boxAt,norm_mul,Complex.norm_real,Real.norm_of_nonneg v0,
          Real.norm_of_nonneg (v0.trans vu)]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right vu (norm_nonneg _))
          (norm_nonneg _)
      rcases le_total t r with a|a
      · exact ⟨t,tv.1,ta,(show 0 < t from tv.2).le,a.trans ri.2⟩
      · exact ⟨r,mem_of_mem_nhds hv,le t r ta ri.1 a,ri⟩
    refine closure_mono ?_ (mem_closure_image (f := fun t => T t q) hc.continuousAt near)
    rintro _ ⟨t,⟨ht,ti⟩,rfl⟩
    exact ⟨ht hq,(bound t ht ti).trans_lt (lt_add_one _)⟩
  have q : (b,(1 : Space n)) ∈ parameters n :=
    ⟨⟨hb,by linarith⟩,by
      rw [mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg zero_le_one]
      intro i; simp⟩
  have eq : positivePoint (a • x + b • y) = T 1 (b,1) := by
    funext i
    simp only [T,boxAt,positivePoint,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.one_apply,
      Complex.ofReal_one,one_mul]
    rw [show a * x i + b * y i = x i + b * (y i - x i) by
      rw [show a = 1-b by linarith]; ring]
  change positivePoint (a • x + b • y) ∈ U
  rw [eq]; exact inc (right_mem_Icc.mpr zero_le_one) q
abbrev HartogsLogConvexity := @exercise_2_6_18

theorem proposition_2_6_4 (d : p025_l06 U) :
    (p102_l19 U ↔ definition_2_1_1 U) ∧
    (definition_2_1_1 U ↔ ∃ a : MultiIndex n → ℂ, U = p023_l105 a) ∧
    (definition_2_1_1 U ↔ p092_l09 U) := by
  have g (h : definition_2_1_1 U) : p092_l09 U := by
    apply exercise_2_6_1
    by_cases p : U = univ
    · subst U; exact (p100_l03 n).1
    exact (theorem_2_6_3 d.1 p).2.mp ((theorem_2_6_3 d.1 p).1.mp h)
  exact ⟨⟨fun h => (exercise_2_6_20 h).2,fun h => exercise_2_6_18 d (g h)⟩,
    exercise_2_6_21 d,⟨g,fun h => (exercise_2_6_20 (exercise_2_6_18 d h)).2⟩⟩
abbrev CompleteReinhardtEquivalences := @proposition_2_6_4

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter02
