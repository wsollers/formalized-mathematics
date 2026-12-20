import Lebl.TastyBitsOfSeveralComplexVariables.Chapter04.Affine
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter04.Columns
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter03.RealForms
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter02.Hartogs

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter04
open Chapter01 Chapter02 Set Function Filter Complex Metric
open scoped Topology ContDiff
variable {n q : ℕ} {U V W : Set (Space n)} {a b : Column n}

theorem exercise_4_4_9_nonzero :
    let H := p049_l09 ({0} : Set (Fin 2)) (1/2) (1/2)
    ∃ o : IsOpen H, ¬ Subsingleton (Dolbeault o 0 1) := by
  intro H
  have e : H = UnitPolydisc 2 ∩ ({z | 1/2 < ‖z 0‖} ∪ {z | ‖z 1‖ < 1/2}) := by
    ext z; simp [H,p049_l09,Fin.forall_fin_two]
  have o : IsOpen H := by
    rw [e]
    exact isOpen_ball.inter ((isOpen_lt continuous_const (by fun_prop)).union
      (isOpen_lt (by fun_prop) continuous_const))
  let p : Space 2 := ![0,(3/4:ℂ)]
  have inP : p ∈ UnitPolydisc 2 := by
    rw [p013_l32]; norm_num [p,Fin.forall_fin_two,norm_div]
  have out : p ∉ H := by rw [e]; norm_num [p,norm_div]
  have hit : (0 : Space 2) ∈ H := by rw [e]; norm_num [UnitPolydisc,p013_l30]
  have u : patch H (UnitPolydisc 2) H := by
    refine ⟨o,⟨0,hit⟩,fun _ h => ⟨h,h.1⟩,
      ⟨isOpen_ball,(convex_ball _ _).isConnected ⟨0,mem_ball_self one_pos⟩⟩,fun f d => ?_⟩
    exact (theorem_2_1_4 {0} (1/2) (1/2) (by constructor <;> norm_num)
      (by constructor <;> norm_num) d).2
  let z (y : Space 2) := y 0 - p 0
  let w (y : Space 2) := y 1 - p 1
  have m : ∀ y ∈ H, z y ≠ 0 ∨ w y ≠ 0 := by
    intro y hy
    by_contra! h
    have t : y = p := by
      funext i; fin_cases i; exact sub_eq_zero.mp h.1; exact sub_eq_zero.mp h.2
    exact out (t ▸ hy)
  refine ⟨o,fun d => obstruction o (z := z) (w := w) (by unfold z; fun_prop)
    (by unfold w; fun_prop) m u inP (sub_self _) (sub_self _) ?_⟩
  exact theorem_4_6_5 o d (good_edges _ _ _ _)
abbrev FigureCohomologyObstruction := exercise_4_4_9_nonzero

theorem exercise_4_5_4 :
    let f (x : Fin 2 → ℝ) := ((x 0:ℂ) - I)⁻¹
    definition_2_1_1 (univ : Set (Space 2)) ∧ AnalyticOnNhd ℝ f univ ∧
      (∃ W : Set (Space 2), IsOpen W ∧ ∃ g : Space 2 → ℂ, DifferentiableOn ℂ g W ∧
        ∀ x : Fin 2 → ℝ, (fun i => (x i:ℂ)) ∈ W ∧ g (fun i => (x i:ℂ)) = f x) ∧
      ¬ ∃ F : Space 2 → ℂ, Differentiable ℂ F ∧
        ∀ x : Fin 2 → ℝ, F (fun i => (x i:ℂ)) = f x := by
  intro f
  have ne (t : ℝ) : (t:ℂ) - I ≠ 0 := by
    intro h; have e := congrArg im h; simp at e
  let W := {x : Space 2 | x 0 - I ≠ 0}
  refine ⟨exercise_2_1_7 ⟨isOpen_univ,isConnected_univ⟩ convex_univ,fun x _ => ?_,
    ⟨W,isOpen_ne_fun (by fun_prop) continuous_const,fun x => (x 0 - I)⁻¹,
      (DifferentiableOn.inv (by fun_prop) fun _ h => h),fun x => ⟨ne _,rfl⟩⟩,?_⟩
  · let L : (Fin 2 → ℝ) →L[ℝ] ℂ := ofRealCLM.comp (ContinuousLinearMap.proj 0)
    exact ((L.analyticAt x).sub (analyticAt_const (v := I))).inv (ne (x 0))
  rintro ⟨F,d,a⟩
  let l (z : ℂ) : Space 2 := ![z,0]
  have dl : Differentiable ℂ l := by
    apply differentiable_pi.mpr
    intro i; fin_cases i <;> simp [l] <;> fun_prop
  have h := Chapter03.real_test ⟨isOpen_univ,isConnected_univ⟩
    (((differentiable_id.sub (differentiable_const I)).mul (d.comp dl)).differentiableOn)
    (differentiableOn_const (c := (1:ℂ))) (a := 0) (mem_univ _) (by
      refine Eventually.of_forall (fun t => ?_)
      have q : F (l t) = ((t:ℂ)-I)⁻¹ := by
        convert a ![t,0] using 1
        congr 1
        funext i; fin_cases i <;> simp [l]
        simp [f]
      exact (show ((t:ℂ)-I) * F (l t) = 1 by rw [q,mul_inv_cancel₀ (ne t)]))
  simpa using h (mem_univ I)
abbrev RealPlaneRestrictionObstruction := exercise_4_5_4

def patches (o : IsOpen U) (v : IsOpen V) (w : IsOpen W) (e : U = V ∪ W) : Cover U Bool where
  W i := if i then W else V
  op := by intro i; cases i; exact v; exact w
  sub := by intro i; rw [e]; cases i; exact subset_union_left; exact subset_union_right
  hit x hx := (show x ∈ V ∪ W from e ▸ hx).elim (fun t => ⟨false,t⟩) (fun t => ⟨true,t⟩)

lemma split_smooth (o : IsOpen U) (v : IsOpen V) (w : IsOpen W) (e : U = V ∪ W)
    {f : Space n → ℂ} (d : ContDiffOn ℝ ∞ f (V ∩ W)) :
    ∃ u t, ContDiffOn ℝ ∞ u V ∧ ContDiffOn ℝ ∞ t W ∧ EqOn (u-t) f (V ∩ W) := by
  let g (i : Bool) := if i then (0 : Space n → ℂ) else f
  let A := patches o v w e
  have sm : ∀ i j, ContDiffOn ℝ ∞ (fun x => g i x - g j x) (A.W i ∩ A.W j) := by
    intro i j
    cases i <;> cases j <;> simp [g,A,patches,contDiffOn_const]
    · exact d
    rw [inter_comm]
    exact d.neg
  obtain ⟨r,h,t⟩ := lemma_4_6_4 A (p152_l03 A g) sm
  exact ⟨r false,r true,h false,h true,by simpa [g,A,patches] using! t false true⟩

lemma split_graded (o : IsOpen U) (v : IsOpen V) (w : IsOpen W) (e : U = V ∪ W)
    (d : degree (V ∩ W) q a) :
    ∃ b c, degree V q b ∧ degree W q c ∧ ∀ S, EqOn ((b-c) S) (a S) (V ∩ W) := by
  have sub (S : Block n) : ∃ u t, ContDiffOn ℝ ∞ u V ∧ ContDiffOn ℝ ∞ t W ∧
      EqOn (u-t) (a S) (V ∩ W) ∧ (S.card ≠ q → u = 0 ∧ t = 0) := by
    by_cases h : S.card = q
    · obtain ⟨u,t,b,c,l⟩ := split_smooth o v w e (d.1 S)
      exact ⟨u,t,b,c,l,fun k => (k h).elim⟩
    exact ⟨0,0,contDiffOn_const,contDiffOn_const,by simpa using (d.2 S h).symm,
      fun _ => ⟨rfl,rfl⟩⟩
  choose b c r t k l using sub
  exact ⟨b,c,⟨r,fun S h => by rw [(l S h).1]; exact fun _ _ => rfl⟩,
    ⟨t,fun S h => by rw [(l S h).2]; exact fun _ _ => rfl⟩,k⟩

lemma db_cycle (v : IsOpen V) (h : degree V q b) : Cycle V (q+1) (db b) :=
  ⟨p138_l40 v h,fun S x hx => exercise_4_4_2 v h.1 S hx⟩

lemma cycle_glue (o : IsOpen U) (v : IsOpen V) (w : IsOpen W) (e : U = V ∪ W)
    (h : Cycle V q a) (k : Cycle W q b) (t : ∀ S, EqOn (a S) (b S) (V ∩ W)) :
    ∃ c, Cycle U q c ∧ (∀ S, EqOn (c S) (a S) V) ∧ ∀ S, EqOn (c S) (b S) W := by
  classical
  let c : Column n := fun S z => if z ∈ V then a S z else b S z
  have l (S) : EqOn (c S) (a S) V := fun z hz => if_pos hz
  have r (S) : EqOn (c S) (b S) W := fun z hz => by
    by_cases m : z ∈ V
    · exact (l S m).trans (t S ⟨m,hz⟩)
    exact if_neg m
  refine ⟨c,⟨degree_local (fun x hx => ?_),fun S x hx => ?_⟩,l,r⟩
  · rw [e] at hx
    rcases hx with m|m
    · exact ⟨V,v.mem_nhds m,fun S => (h.1.1 S).congr (l S),fun S d => (l S).trans (h.1.2 S d)⟩
    exact ⟨W,w.mem_nhds m,fun S => (k.1.1 S).congr (r S),fun S d => (r S).trans (k.1.2 S d)⟩
  rw [e] at hx
  rcases hx with m|m
  · exact (db_local (fun T => (l T).eventuallyEq_of_mem (v.mem_nhds m)) S).trans (h.2 S m)
  exact (db_local (fun T => (r T).eventuallyEq_of_mem (w.mem_nhds m)) S).trans (k.2 S m)

lemma cycle_sub (o : IsOpen U) (h : Cycle U q a) (k : Cycle U q b) : Cycle U q (a-b) := by
  refine ⟨graded_sub h.1 k.1,fun S x hx => ?_⟩
  rw [db_sub o h.1 k.1 S hx,h.2 S hx,k.2 S hx,sub_self]; rfl

def scale (f : Space n → ℂ) (a : Column n) : Column n := fun S x => f x * a S x

lemma cycle_scale (o : IsOpen U) {f : Space n → ℂ} (d : DifferentiableOn ℂ f U)
    (h : Cycle U q a) : Cycle U q (scale f a) := by
  have s := holo_smooth o d
  refine ⟨⟨fun S => s.mul (h.1.1 S),fun S t x hx => by simp [scale,h.1.2 S t hx]⟩,
    fun S x hx => ?_⟩
  have r : db (scale f a) S x = f x * db a S x := by
    unfold db p138_l30 scale
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [bar_mul ((d.differentiableAt (o.mem_nhds hx)).restrictScalars ℝ) (der_at o h.1 hx _),
      (p132_l43 o (s.of_le (by simp))).mp d x hx i]
    ring
  simp [r,h.2 S hx]

theorem p148_l26 (o : IsOpen U) (v : IsOpen V) (sub : V ⊆ U)
    {f : Space n → ℂ} (d : DifferentiableOn ℂ f U)
    (hit : ∀ x ∈ U, f x = 0 → x ∈ V)
    (van : Subsingleton (Dolbeault o 0 (q+1))) (cl : Cycle V q a) :
    ∃ c, Cycle U q c ∧ ∀ S x, x ∈ U → f x = 0 → c S x = a S x := by
  let W := U ∩ f ⁻¹' {0}ᶜ
  have w : IsOpen W := d.continuousOn.isOpen_inter_preimage o isClosed_singleton.isOpen_compl
  have cover : U = V ∪ W := Set.Subset.antisymm (fun x hx => by
    by_cases e : f x = 0
    · exact Or.inl (hit x hx e)
    exact Or.inr ⟨hx,e⟩) (union_subset sub inter_subset_left)
  have l : W ⊆ U := inter_subset_left
  have i := v.inter w
  have t := cycle_scale i (((d.mono l).inv (fun _ h => h.2)).mono inter_subset_right)
    (cycle_restrict cl inter_subset_left)
  obtain ⟨b,c,h,k,m⟩ := split_graded o v w cover t.1
  have agree (S) : EqOn (db b S) (db c S) (V ∩ W) := by
    intro x hx
    apply sub_eq_zero.mp
    rw [← db_sub i (graded_restrict h inter_subset_left) (graded_restrict k inter_subset_right) S hx,
      db_local (fun T => (m T).eventuallyEq_of_mem (i.mem_nhds hx))]
    exact t.2 S hx
  obtain ⟨g,y,z,r⟩ := cycle_glue o v w cover (db_cycle v h) (db_cycle w k) agree
  obtain ⟨u,s,p⟩ := (p139_l07 o).mp van _ y
  have lhs : Cycle V q (b-u) := by
    refine ⟨graded_sub h (graded_restrict s sub),fun S x hx => ?_⟩
    rw [db_sub v h (graded_restrict s sub) S hx,p S (sub hx),z S hx,sub_self]; rfl
  have rhs : Cycle W q (u-c) := by
    refine ⟨graded_sub (graded_restrict s l) k,fun S x hx => ?_⟩
    rw [db_sub w (graded_restrict s l) k S hx,p S (l hx),r S hx,sub_self]; rfl
  obtain ⟨F,gF,e,_⟩ := cycle_glue o v w cover
    (cycle_sub v cl (cycle_scale v (d.mono sub) lhs)) (cycle_scale w (d.mono l) rhs) (by
      intro S x hx
      have ne : f x ≠ 0 := hx.2.2
      have j : b S x - c S x = (f x)⁻¹ * a S x := m S hx
      simp only [Pi.sub_apply,scale]
      rw [sub_eq_iff_eq_add.mp j]
      field_simp; ring)
  exact ⟨F,gF,fun S x hx n => by rw [e S (hit x hx n)]; simp [scale,n]⟩
abbrev ExtendClosedColumnsOffPrincipalZeroSet := @p148_l26

theorem exercise_4_5_5_neighborhoods (o : IsOpen U) (v : IsOpen V) (w : IsOpen W)
    (sv : V ⊆ U) (sw : W ⊆ U)
    {f g : Space n → ℂ} (d : DifferentiableOn ℂ f U) (h : DifferentiableOn ℂ g U)
    (lf : ∀ x ∈ U, f x = 0 → x ∈ V ∧ g x ≠ 0)
    (lg : ∀ x ∈ U, g x = 0 → x ∈ W ∧ f x ≠ 0)
    (van : Subsingleton (Dolbeault o 0 (q+1))) (ca : Cycle V q a) (cb : Cycle W q b) :
    ∃ u, Cycle U q u ∧ (∀ S x, x ∈ U → f x = 0 → u S x = a S x) ∧
      ∀ S x, x ∈ U → g x = 0 → u S x = b S x := by
  let L := V ∩ {x | ‖f x‖ < ‖g x‖}
  let R := W ∩ {x | ‖g x‖ < ‖f x‖}
  have l : IsOpen L := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    have s := o.mem_nhds (sv hx.1)
    obtain ⟨a,p,t⟩ := exists_between (show ‖f x‖ < ‖g x‖ from hx.2)
    filter_upwards [v.mem_nhds hx.1,(d.continuousOn.continuousAt s).norm.eventually
      (gt_mem_nhds p),(h.continuousOn.continuousAt s).norm.eventually (lt_mem_nhds t)]
      with y hy u z using ⟨hy,lt_trans u z⟩
  have r : IsOpen R := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    have s := o.mem_nhds (sw hx.1)
    obtain ⟨a,p,t⟩ := exists_between (show ‖g x‖ < ‖f x‖ from hx.2)
    filter_upwards [w.mem_nhds hx.1,(h.continuousOn.continuousAt s).norm.eventually
      (gt_mem_nhds p),(d.continuousOn.continuousAt s).norm.eventually (lt_mem_nhds t)]
      with y hy u z using ⟨hy,lt_trans u z⟩
  have hf (x) (hx : x ∈ U) (e : f x = 0) : x ∈ L :=
    ⟨(lf x hx e).1,by simpa [e] using norm_pos_iff.mpr (lf x hx e).2⟩
  have hg (x) (hx : x ∈ U) (e : g x = 0) : x ∈ R :=
    ⟨(lg x hx e).1,by simpa [e] using norm_pos_iff.mpr (lg x hx e).2⟩
  obtain ⟨m,t,y,z⟩ := cycle_glue (l.union r) l r rfl
    (cycle_restrict ca inter_subset_left) (cycle_restrict cb inter_subset_left)
    (fun _ x u => (lt_asymm (show ‖f x‖ < ‖g x‖ from u.1.2) u.2.2).elim)
  obtain ⟨u,s,e⟩ := p148_l26 o (l.union r) (union_subset (inter_subset_left.trans sv)
    (inter_subset_left.trans sw)) (d.mul h) (fun x hx t =>
      (mul_eq_zero.mp t).imp (hf x hx) (hg x hx)) van t
  exact ⟨u,s,fun S x hx a => (e S x hx (by simp [a])).trans (y S (hf _ hx a)),
    fun S x hx a => (e S x hx (by simp [a])).trans (z S (hg _ hx a))⟩
abbrev SimultaneousCorrectionOnDisjointLoci := @exercise_4_5_5_neighborhoods

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter04
