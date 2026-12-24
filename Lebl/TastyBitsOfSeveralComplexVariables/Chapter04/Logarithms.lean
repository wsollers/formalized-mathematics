import Lebl.TastyBitsOfSeveralComplexVariables.Chapter04.Divisors
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter02.Domains
import Mathlib.Analysis.Complex.CoveringMap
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

-- On the product of two punctured lines use opposite cuts in the first variable.
-- Above the real axis glue by the second coordinate, below it by one.
private def puncturedProduct : Set (Space 2) := {z | z 0 ≠ 0 ∧ z 1 ≠ 0}

private lemma puncturedProduct_holomorphy : Chapter02.DomainOfHolomorphy puncturedProduct := by
  have whole : Chapter02.DomainOfHolomorphy (univ : Set (Space 2)) :=
    ⟨⟨isOpen_univ,isConnected_univ⟩,fun _ _ _ => subset_univ _⟩
  have cut := Chapter02.exercise_2_1_5_nonzero whole (f := fun z => z 0 * z 1)
    (by fun_prop) (fun zero => by simpa using zero (mem_univ 1))
  simpa [regularSet,preimage,puncturedProduct,mul_eq_zero] using cut

private def slitCover : Cover puncturedProduct Bool where
  W i := {z | ((z 0).im ≠ 0 ∨ (if i then (z 0).re < 0 else 0 < (z 0).re)) ∧ z 1 ≠ 0}
  op i := by
    have r : Continuous (fun z : Space 2 => (z 0).re) := by fun_prop
    have u : Continuous (fun z : Space 2 => (z 0).im) := by fun_prop
    refine IsOpen.inter ((isOpen_ne_fun u continuous_const).union ?_)
      (isOpen_ne_fun (continuous_apply _) continuous_const)
    cases i
    · exact isOpen_lt continuous_const r
    exact isOpen_lt r continuous_const
  sub i z hz := by
    refine ⟨fun zero => ?_,hz.2⟩
    have := hz.1
    cases i <;> simp [zero] at this
  hit z hz := by
    by_cases im : (z 0).im = 0
    · have re : (z 0).re ≠ 0 := fun e => hz.1 (Complex.ext e im)
      rcases lt_or_gt_of_ne re with neg|pos
      · exact ⟨true,Or.inr neg,hz.2⟩
      exact ⟨false,Or.inr pos,hz.2⟩
    exact ⟨false,Or.inl im,hz.2⟩

private def jump (z : Space 2) : ℂ := if 0 < (z 0).im then z 1 else 1

private def transition (i j : Bool) (z : Space 2) : ℂ :=
  if i = j then 1 else if i then (jump z)⁻¹ else jump z

private lemma slitData : CousinIIData slitCover transition := by
  have unit (i z) (hi : z ∈ slitCover.W i) : jump z ≠ 0 := by
    unfold jump
    split
    · exact hi.2
    exact one_ne_zero
  have regular (z) (l : z ∈ slitCover.W false) (r : z ∈ slitCover.W true) :
      DifferentiableAt ℂ jump z := by
    have im : (z 0).im ≠ 0 := by
      by_contra! zero
      exact lt_asymm (l.1.resolve_left (not_not.mpr zero)) (r.1.resolve_left (not_not.mpr zero))
    have c : Continuous (fun w : Space 2 => (w 0).im) := by fun_prop
    rcases lt_or_gt_of_ne im with neg|pos
    · apply (differentiableAt_const (1 : ℂ)).congr_of_eventuallyEq
      filter_upwards [(isOpen_lt c continuous_const).mem_nhds neg] with y hy
      exact if_neg (not_lt.mpr hy.le)
    apply (show DifferentiableAt ℂ (fun w : Space 2 => w 1) z by fun_prop).congr_of_eventuallyEq
    filter_upwards [(isOpen_lt continuous_const c).mem_nhds pos] with y hy
    exact if_pos hy
  refine ⟨fun i j z hz => ?_,fun i j z hi _ => ?_,fun i j k z hi _ _ => ?_⟩
  · cases i <;> cases j
    · exact differentiableWithinAt_const _
    · exact (regular z hz.1 hz.2).differentiableWithinAt
    · exact ((regular z hz.2 hz.1).inv (unit _ z hz.1)).differentiableWithinAt
    exact differentiableWithinAt_const _
  · have nz := unit i z hi
    cases i <;> cases j <;> simp [transition,nz]
  have nz := unit i z hi
  cases i <;> cases j <;> cases k <;> simp [transition,nz]

private lemma constantPeriod {f : ℝ → ℂ} (c : Continuous f) (e : ∀ t, exp (f t) = 1)
    (s t : ℝ) : f s = f t :=
  isCoveringMap_exp.const_of_comp c (fun a b => Subtype.ext ((e a).trans (e b).symm)) s t

-- The two paths in the first variable run from -i to i, one on each
-- side of zero. The second coordinate makes one turn as s runs from 0 to 1.
private def sweep (i : Bool) (p : ℝ × ℝ) : Space 2 :=
  ![ofReal (if i then p.1 ^ 2 - 1 else 1 - p.1 ^ 2) + p.1 * I,
    exp (p.2 * (2 * π * I))]

private lemma sweep_mem (i : Bool) (p) : sweep i p ∈ slitCover.W i := by
  refine ⟨?_,exp_ne_zero _⟩
  by_cases e : p.1 = 0
  · right
    cases i <;> simp [sweep,e]
  left
  simpa [sweep] using e

private lemma sweep_log (i : Bool) (v : Space 2 → ℂ) (c : ContinuousOn v (slitCover.W i))
    (nz : ∀ z ∈ slitCover.W i, v z ≠ 0) :
    ∃ L : ℝ × ℝ → ℂ, Continuous L ∧ ∀ p, exp (L p) = v (sweep i p) := by
  have path : Continuous (sweep i) := by
    apply continuous_pi
    intro k
    fin_cases k <;> cases i <;> simp [sweep] <;> fun_prop
  have sc : IsSimplyConnected (univ : Set (ℝ × ℝ)) := by
    haveI := (convex_univ (𝕜 := ℝ) (E := ℝ × ℝ)).contractibleSpace univ_nonempty
    unfold IsSimplyConnected
    infer_instance
  obtain ⟨L,d,e⟩ := exists_continuousOn_eqOn_exp_comp sc isOpen_univ
    (c.comp path.continuousOn (fun p _ => sweep_mem i p)) (by
      rintro ⟨p,_,eq⟩
      exact nz _ (sweep_mem i p) eq)
  exact ⟨L,continuousOn_univ.mp d,fun p => e (mem_univ p)⟩

private lemma noContinuousSlitSplitting (v : Bool → Space 2 → ℂ)
    (c : ∀ i, ContinuousOn (v i) (slitCover.W i))
    (nz : ∀ i z, z ∈ slitCover.W i → v i z ≠ 0)
    (split : ∀ i j, EqOn (fun z => v i z / v j z) (transition i j)
      (slitCover.W i ∩ slitCover.W j)) : False := by
  choose L continuousL logL using fun i => sweep_log i (v i) (c i) (nz i)
  let D (t s : ℝ) := L false (t,s) - L true (t,s)
  have quotient (t s : ℝ) :
      exp (D t s) = v false (sweep false (t,s)) / v true (sweep true (t,s)) := by
    unfold D
    rw [exp_sub,logL,logL]
  -- The period of D is constant in t because each factor returns to its
  -- initial value after one turn, and the possible periods are discrete.
  have same (i : Bool) (t : ℝ) : sweep i (t,1) = sweep i (t,0) := by
    simp [sweep,exp_two_pi_mul_I]
  have period := constantPeriod (f := fun t => D t 1 - D t 0) (by unfold D; fun_prop) (by
    intro t
    rw [exp_sub,quotient,quotient,same,same]
    rw [← quotient,div_self (exp_ne_zero _)]) 1 (-1)
  have atEnd (t s : ℝ) (e : sweep false (t,s) = sweep true (t,s)) :
      exp (D t s) = jump (sweep false (t,s)) := by
    rw [quotient,← e]
    exact split false true ⟨sweep_mem _ _,by rw [e]; exact sweep_mem _ _⟩
  have lower := constantPeriod (f := D (-1)) (by unfold D; fun_prop) (by
    intro s
    rw [atEnd _ _ (by simp [sweep])]
    simp [jump,sweep]) 1 0
  have upper := constantPeriod (f := fun s => D 1 s - s * (2 * π * I)) (by unfold D; fun_prop) (by
    intro s
    rw [exp_sub,atEnd _ _ (by simp [sweep])]
    simp [jump,sweep,exp_ne_zero]) 1 0
  simp only [ofReal_one,one_mul,ofReal_zero,zero_mul,sub_zero] at upper
  have absurd : (2 : ℂ) * π * I = 0 := by linear_combination period - upper + lower
  exact (mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero) absurd

theorem p155_l22 :
    ∃ (U : Set (Space 2)) (A : Cover U Bool), ∃ h,
      Chapter02.DomainOfHolomorphy U ∧ CousinIIData A h ∧ ¬ CousinIISolution A h := by
  refine ⟨puncturedProduct,slitCover,transition,puncturedProduct_holomorphy,slitData,?_⟩
  rintro ⟨v,d,nz,e⟩
  exact noContinuousSlitSplitting v (fun i => (d i).continuousOn) nz e
abbrev ObstructedMultiplicativeCousin := p155_l22

-- Descend a continuous solution from an arbitrary refinement. The
-- transition from the chosen finer chart to i corrects its local factor.
private lemma descendContinuousSolution {κ : Type*} (B : Cover U κ) (p : κ → ι)
    (sub : ∀ k, B.W k ⊆ A.W (p k)) (d : CousinIIData A h)
    (f : κ → Space n → ℂ) (c : ∀ k, ContinuousOn (f k) (B.W k))
    (r : ∀ k l, EqOn (fun z => exp (f k z) / exp (f l z)) (h (p k) (p l))
      (B.W k ∩ B.W l)) :
    ∃ v : ι → Space n → ℂ, (∀ i, ContinuousOn (v i) (A.W i)) ∧
      (∀ i z, z ∈ A.W i → v i z ≠ 0) ∧
      ∀ i j, EqOn (fun z => v i z / v j z) (h i j) (A.W i ∩ A.W j) := by
  classical
  have product (i j k z) (hi : z ∈ A.W i) (hj : z ∈ A.W j) (hk : z ∈ A.W k) :
      h i j z * h j k z = h i k z := by
    apply mul_right_cancel₀ (d.2.1 k i z hk hi).1
    rw [d.2.2 i j k z hi hj hk,(d.2.1 i k z hi hk).2]
  let v (i : ι) (z : Space n) := if hz : z ∈ U then
    h i (p (B.hit z hz).choose) z * exp (f (B.hit z hz).choose z) else 0
  have localEq (i k) :
      EqOn (v i) (fun z => h i (p k) z * exp (f k z)) (A.W i ∩ B.W k) := by
    intro z hz
    have hu := A.sub i hz.1
    let l := (B.hit z hu).choose
    have hl : z ∈ B.W l := (B.hit z hu).choose_spec
    have t : exp (f l z) / exp (f k z) = h (p l) (p k) z := r l k ⟨hl,hz.2⟩
    simp only [v,dif_pos hu]
    rw [← product i (p l) (p k) z hz.1 (sub l hl) (sub k hz.2),mul_assoc,← t,
      div_mul_cancel₀ _ (exp_ne_zero _)]
  refine ⟨v,fun i z hz => ?_,fun i z hz => ?_,fun i j z hz => ?_⟩
  · obtain ⟨k,hk⟩ := B.hit z (A.sub i hz)
    have localFormula := ((d.1 i (p k)).continuousOn.mono
      (inter_subset_inter (Subset.refl _) (sub k))).mul ((c k).cexp.mono inter_subset_right)
    exact ((localFormula.congr (localEq i k)).continuousAt
      (((A.op i).inter (B.op k)).mem_nhds ⟨hz,hk⟩)).continuousWithinAt
  · obtain ⟨k,hk⟩ := B.hit z (A.sub i hz)
    rw [localEq i k ⟨hz,hk⟩]
    exact mul_ne_zero (d.2.1 _ _ z hz (sub k hk)).1 (exp_ne_zero _)
  obtain ⟨k,hk⟩ := B.hit z (A.sub i hz.1)
  dsimp only
  rw [localEq i k ⟨hz.1,hk⟩,localEq j k ⟨hz.2,hk⟩]
  apply (div_eq_iff (mul_ne_zero (d.2.1 _ _ z hz.2 (sub k hk)).1 (exp_ne_zero _))).mpr
  rw [← mul_assoc,product i j (p k) z hz.1 hz.2 (sub k hk)]

-- If every integral defect vanished, the logarithms would form a
-- smooth additive cocycle. A partition of unity would split it, even
-- without any assumption on Dolbeault cohomology.
theorem p155_l31 :
    ∃ (U : Set (Space 2)) (B : Cover U U), ∃ h,
      Chapter02.DomainOfHolomorphy U ∧ CousinIIData B h ∧
      (∀ i, Convex ℝ (B.W i)) ∧
      (∃ g : U → U → Space 2 → ℂ, ∀ i j, g i j = -g j i ∧
        DifferentiableOn ℂ (g i j) (B.W i ∩ B.W j) ∧
        EqOn (fun z => exp (g i j z)) (h i j) (B.W i ∩ B.W j)) ∧
      ∀ g : U → U → Space 2 → ℂ,
        (∀ i j, ContinuousOn (g i j) (B.W i ∩ B.W j) ∧
          EqOn (fun z => exp (g i j z)) (h i j) (B.W i ∩ B.W j)) →
        ∃ i j k z, z ∈ B.W i ∧ z ∈ B.W j ∧ z ∈ B.W k ∧
          ∃ m : ℤ, m ≠ 0 ∧ g i j z + g j k z + g k i z = m * (2 * π * I) := by
  obtain ⟨B,p,b,refineCover,branch⟩ := p155_l27 slitData
  have sub (i) := (refineCover i).2.1
  let h (i j) := transition (p i) (p j)
  have d : CousinIIData B h :=
    ⟨fun i j => (slitData.1 _ _).mono (inter_subset_inter (sub i) (sub j)),
     fun i j z hi hj => slitData.2.1 _ _ z (sub i hi) (sub j hj),
     fun i j k z hi hj hk => slitData.2.2 _ _ _ z (sub i hi) (sub j hj) (sub k hk)⟩
  refine ⟨puncturedProduct,B,h,puncturedProduct_holomorphy,d,
    fun i => (refineCover i).2.2,⟨b,branch⟩,fun g logs => ?_⟩
  by_contra noDefect
  have triple (i j k z) (hi : z ∈ B.W i) (hj : z ∈ B.W j) (hk : z ∈ B.W k) :
      g i j z + g j k z + g k i z = 0 := by
    obtain ⟨m,e⟩ := p155_l30 d (g := g) (fun i j => (logs i j).2) hi hj hk
    have zero : m = 0 := Classical.byContradiction fun ne => noDefect ⟨i,j,k,z,hi,hj,hk,m,ne,e⟩
    simpa [zero] using e
  have cocycle : additive B g := by
    refine ⟨fun i j z hi hj => ?_,triple⟩
    linear_combination triple i j i z hi hj hi - triple i i i z hi hi hi / 3
  have regular (i j) := continuous_log_holo ((B.op i).inter (B.op j))
    (logs i j).1 ((d.1 i j).congr (logs i j).2)
  obtain ⟨f,s,r⟩ := lemma_4_6_4 B cocycle fun i j => holo_smooth
    ((B.op i).inter (B.op j)) (regular i j)
  have ratio (i j) : EqOn (fun z => exp (f i z) / exp (f j z)) (h i j) (B.W i ∩ B.W j) := by
    intro z hz
    dsimp only
    rw [← exp_sub,show f i z - f j z = g i j z from r i j hz]
    exact (logs i j).2 hz
  obtain ⟨v,c,nz,e⟩ := descendContinuousSolution B p sub slitData f
    (fun i => (s i).continuousOn) ratio
  exact noContinuousSlitSplitting v c nz e
abbrev UnavoidableIntegralLogarithmicDefect := p155_l31

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter04
