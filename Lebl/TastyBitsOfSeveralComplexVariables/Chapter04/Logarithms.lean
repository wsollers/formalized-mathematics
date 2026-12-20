import Lebl.TastyBitsOfSeveralComplexVariables.Chapter04.Divisors
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.SetTheory.Cardinal.Order

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter04
open Chapter01 Set Filter Function Complex
open scoped Topology Real
variable {n : ℕ} {U M : Set (Space n)} {ι : Type*} {A : Cover U ι}
  {h : ι → ι → Space n → ℂ} {v : Space n → ℂ}

lemma continuous_log_holo (o : IsOpen U) (c : ContinuousOn v U)
    (d : DifferentiableOn ℂ (fun z => exp (v z)) U) : DifferentiableOn ℂ v U := by
  intro x hx
  have a := o.mem_nhds hx
  have t : ContinuousAt (fun y => (v y - v x).im) x :=
    continuous_im.continuousAt.comp ((c.continuousAt a).sub continuousAt_const)
  have e : v =ᶠ[𝓝 x] fun y => log (exp (v y) / exp (v x)) + v x := by
    filter_upwards [t.preimage_mem_nhds (Ioo_mem_nhds
      (show -π < (v x - v x).im by simp [Real.pi_pos])
      (show (v x - v x).im < π by simp [Real.pi_pos]))] with y hy
    rw [← exp_sub,log_exp hy.1 hy.2.le,sub_add_cancel]
  have q := (d.differentiableAt a).mul_const (exp (v x))⁻¹
  have l := q.clog (by simp [exp_ne_zero])
  simp only [div_eq_mul_inv] at e
  exact ((l.add_const (v x)).congr_of_eventuallyEq e).differentiableWithinAt

lemma branch_at (o : IsOpen U) (c : ContinuousOn v U) (ne : ∀ x ∈ U, v x ≠ 0)
    (x : U) : ∃ W, IsOpen W ∧ x.val ∈ W ∧ W ⊆ U ∧
      ∃ g : Space n → ℂ, ContinuousOn g W ∧ EqOn (fun y => exp (g y)) v W := by
  let W := U ∩ (fun y => v y / v x) ⁻¹' slitPlane
  have p := ne x x.property
  have t (y) (hy : y ∈ W) : v y / v x ∈ slitPlane := hy.2
  refine ⟨W,(c.div_const _).isOpen_inter_preimage o isOpen_slitPlane,
    ⟨x.property,by simp [div_self p]⟩,inter_subset_left,fun y => log (v y / v x) + log (v x),
    fun y hy => ?_,fun y hy => ?_⟩
  · exact ((continuousAt_clog (t y hy)).comp_continuousWithinAt (f := fun a => v a / v x) (x := y)
      (((c.mono inter_subset_left) y hy).div_const (v x))).add continuousWithinAt_const
  dsimp only
  rw [exp_add,exp_log (div_ne_zero (ne _ hy.1) p),exp_log p,div_mul_cancel₀ _ p]

theorem p155_l25 (o : IsOpen U) (b : Subsingleton (Dolbeault o 0 1))
    (d : definition_4_6_7 A h) {v : ι → Space n → ℂ}
    (c : ∀ i, ContinuousOn (v i) (A.W i)) (ne : ∀ i x, x ∈ A.W i → v i x ≠ 0)
    (u : ∀ i j, EqOn (fun z => v i z / v j z) (h i j) (A.W i ∩ A.W j)) :
    p154_l32 A h := by
  let J := Σ i, ↥(A.W i)
  choose W w point sub g cg eg using fun j : J =>
    branch_at (A.op j.1) (c j.1) (ne j.1) j.2
  let C : Cover U J := ⟨W,w,fun j => (sub j).trans (A.sub _),fun x hx => by
    obtain ⟨i,t⟩ := A.hit x hx
    exact ⟨⟨i,x,t⟩,point _⟩⟩
  let m (i j : J) (x) := g i x - g j x
  have t (i j : J) : EqOn (fun x => exp (m i j x)) (h i.1 j.1) (W i ∩ W j) := by
    intro x hx
    unfold m
    dsimp only
    have a := eg i hx.1
    have b := eg j hx.2
    dsimp only at a b
    rw [exp_sub,a,b]
    exact u i.1 j.1 ⟨sub i hx.1,sub j hx.2⟩
  have a : definition_4_6_1 C m := by
    refine ⟨fun i j => continuous_log_holo ((w i).inter (w j))
      (((cg i).mono inter_subset_left).sub ((cg j).mono inter_subset_right)) ?_,p152_l03 C g⟩
    exact ((d.1 i.1 j.1).mono (inter_subset_inter (sub i) (sub j))).congr (t i j)
  obtain ⟨f,r,nz,e⟩ := p155_l32 (theorem_4_6_5 o b a) t
  have same (i) (x y : A.W i) : EqOn (f ⟨i,x⟩) (f ⟨i,y⟩)
      (W ⟨i,x⟩ ∩ W ⟨i,y⟩) := by
    intro z hz
    have q := e ⟨i,x⟩ ⟨i,y⟩ hz
    have s := sub ⟨i,x⟩ hz.1
    dsimp only at q
    rw [← u i i ⟨s,s⟩] at q
    dsimp only at q
    rw [div_self (ne i z s)] at q
    exact (div_eq_one_iff_eq (nz _ z hz.2)).mp q
  choose F l using fun i => glue (fun x : A.W i => W ⟨i,x⟩) (fun x => f ⟨i,x⟩) (same i)
  have eq (i) (x) (hx : x ∈ A.W i) : F i x = f ⟨i,x,hx⟩ x := l i ⟨x,hx⟩ (point _)
  refine ⟨F,fun i x hx => ?_,fun i x hx => by rw [eq i x hx]; exact nz _ _ (point _),
    fun i j x hx => ?_⟩
  · let k : J := ⟨i,x,hx⟩
    exact (((r k).congr (l i k.2)).differentiableAt ((w k).mem_nhds (point k))).differentiableWithinAt
  dsimp only
  rw [eq i x hx.1,eq j x hx.2]
  exact e _ _ ⟨point _,point _⟩
abbrev ContinuousSplittingToHolomorphic := @p155_l25

theorem p155_l27 (d : definition_4_6_7 A h) :
    ∃ (B : Cover U U) (p : U → ι) (g : U → U → Space n → ℂ),
      (∀ i : U, i.val ∈ B.W i ∧ B.W i ⊆ A.W (p i) ∧ Convex ℝ (B.W i)) ∧
      ∀ i j, g i j = -g j i ∧ DifferentiableOn ℂ (g i j) (B.W i ∩ B.W j) ∧
        EqOn (fun z => exp (g i j z)) (h (p i) (p j)) (B.W i ∩ B.W j) := by
  classical
  choose p hp using fun i : U => A.hit i i.property
  choose r pos sub using fun i : U => Metric.isOpen_iff.mp (A.op (p i)) i (hp i)
  let B : Cover U U := {
    W := fun i => Metric.ball i.val (r i)
    op := fun _ => Metric.isOpen_ball
    sub := fun i => (sub i).trans (A.sub _)
    hit := fun x hx => ⟨⟨x,hx⟩,Metric.mem_ball_self (pos _)⟩ }
  have cv (i : U) : Convex ℝ (B.W i) := convex_ball _ _
  have branch (i j : U) : ∃ v : Space n → ℂ, DifferentiableOn ℂ v (B.W i ∩ B.W j) ∧
      EqOn (fun z => exp (v z)) (h (p i) (p j)) (B.W i ∩ B.W j) := by
    rcases (B.W i ∩ B.W j).eq_empty_or_nonempty with e|m
    · exact ⟨fun _ => 0,(differentiableOn_const _),fun x hx => (Set.notMem_empty x (e ▸ hx)).elim⟩
    haveI := ((cv i).inter (cv j)).contractibleSpace m
    have sc : IsSimplyConnected (B.W i ∩ B.W j) := by
      unfold IsSimplyConnected
      infer_instance
    have o := (B.op i).inter (B.op j)
    have a := (d.1 (p i) (p j)).mono (inter_subset_inter (sub i) (sub j))
    obtain ⟨v,c,e⟩ := exists_continuousOn_eqOn_exp_comp sc o a.continuousOn (by
      rintro ⟨x,hx,z⟩
      exact (d.2.1 _ _ x (sub i hx.1) (sub j hx.2)).1 z)
    exact ⟨v,continuous_log_holo o c (a.congr e),e⟩
  choose v dv e using branch
  -- Choose one orientation per unordered pair. Independent branches in
  -- the two directions need not be negatives of each other.
  letI : LinearOrder ↥U := IsWellOrder.linearOrder WellOrderingRel
  let g (i j : U) : Space n → ℂ := if i < j then v i j else if j < i then -v j i else 0
  have skew (i j : U) : g i j = -g j i := by
    rcases lt_trichotomy i j with a|rfl|a
    · simp [g,a,not_lt.mpr a.le]
    · simp [g]
    simp [g,a,not_lt.mpr a.le]
  refine ⟨B,p,g,fun i => ⟨Metric.mem_ball_self (pos i),sub i,cv i⟩,fun i j => ⟨skew i j,?_⟩⟩
  rcases lt_trichotomy i j with a|rfl|a
  · rw [show g i j = v i j by simp [g,a]]
    exact ⟨dv i j,e i j⟩
  · simp only [g,if_neg (lt_irrefl i),neg_zero]
    refine ⟨(differentiableOn_const _),fun x hx => ?_⟩
    have m := sub i hx.1
    have t := d.2.2 _ _ _ x m m m
    rw [(d.2.1 _ _ x m m).2,one_mul] at t
    exact exp_zero.trans t.symm
  rw [skew i j,show g j i = v j i by simp [g,a]]
  refine ⟨((dv j i).mono (fun _ h => ⟨h.2,h.1⟩)).neg,fun x hx => ?_⟩
  have ev := e j i ⟨hx.2,hx.1⟩
  dsimp only at ev ⊢
  rw [Pi.neg_apply,exp_neg,ev]
  have u := sub i hx.1
  have w := sub j hx.2
  apply mul_right_cancel₀ (d.2.1 _ _ x w u).1
  rw [inv_mul_cancel₀ (d.2.1 _ _ x w u).1,(d.2.1 _ _ x u w).2]
abbrev SkewLogarithmsOnConvexRefinement := @p155_l27

theorem exercise_4_6_5_corrected (o : IsOpen U) (b : Subsingleton (Dolbeault o 0 1))
    (A : Cover U ι) {r v : ι → Space n → ℂ} {g : Space n → ℂ}
    (a : ∀ i, ReducedEquation (A.W i) M (r i)) (cg : ContinuousOn g U)
    (c : ∀ i, ContinuousOn (v i) (A.W i)) (ne : ∀ i x, x ∈ A.W i → v i x ≠ 0)
    (fac : ∀ i, EqOn (r i) (fun z => g z * v i z) (A.W i)) :
    ∃ F, ReducedEquation U M F := by
  choose h d u p using fun i j => exercise_4_6_4 ((A.op i).inter (A.op j))
    (restrict_equation (a i) inter_subset_left) (restrict_equation (a j) inter_subset_right)
  have t (i j) : EqOn (fun z => v i z / v j z) (h i j) (A.W i ∩ A.W j) := by
    let D := A.W i ∩ A.W j
    have w := (A.op i).inter (A.op j)
    have div : ContinuousOn (fun z => v i z / v j z) D :=
      ((c i).mono inter_subset_left).div ((c j).mono inter_subset_right) (fun x hx => ne j x hx.2)
    have q : EqOn (fun z => v i z / v j z) (h i j) (D \ M) := by
      intro z hz
      have m := p i j hz.1
      dsimp only at m
      rw [fac i hz.1.1,fac j hz.1.2] at m
      dsimp only at m
      rw [mul_assoc] at m
      have s : g z ≠ 0 := fun e => hz.2 ((a i).2.1 z hz.1.1 |>.mp
        (by rw [fac i hz.1.1]; simp [e]))
      exact (div_eq_iff (ne j z hz.1.2)).mpr ((mul_left_cancel₀ s m).trans (mul_comm _ _))
    intro z hz
    haveI : (𝓝[D \ M] z).NeBot := mem_closure_iff_nhdsWithin_neBot.mp
      (equation_dense w (restrict_equation (a i) inter_subset_left) hz)
    exact tendsto_nhds_unique (((div.continuousAt (w.mem_nhds hz)).tendsto.mono_left
      nhdsWithin_le_nhds).congr' (q.eventuallyEq_of_mem self_mem_nhdsWithin))
      (((d i j).continuousOn.continuousAt (w.mem_nhds hz)).tendsto.mono_left nhdsWithin_le_nhds)
  have data : definition_4_6_7 A h := by
    refine ⟨d,fun i j x hi hj => ⟨u i j x ⟨hi,hj⟩,?_⟩,fun i j k x hi hj hk => ?_⟩
    · rw [← t i j ⟨hi,hj⟩,← t j i ⟨hj,hi⟩]
      field_simp [ne i x hi,ne j x hj]
    rw [← t i j ⟨hi,hj⟩,← t j k ⟨hj,hk⟩,← t k i ⟨hk,hi⟩]
    field_simp [ne i x hi,ne j x hj,ne k x hk]
  exact global_from_units A a p (p155_l25 o b data c ne t)
abbrev ContinuousGlobalDefinerCriterion := @exercise_4_6_5_corrected

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter04
