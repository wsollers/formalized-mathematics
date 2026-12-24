import Lebl.TastyBitsOfSeveralComplexVariables.Chapter02.Domains
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter01.Automorphisms

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter02
open Chapter01 Set Filter Metric Function Complex Real
open scoped Topology ComplexConjugate
variable {n : ℕ} {D : Set (Space n)} {f : Space n → ℂ} {x : Space n}

def average (f : Space n → ℂ) (d : ℂ → Space n) (x : Space n) :=
  circleAverage (fun t => f (x + d t)) 0 1

-- Extra coordinate for a moving contour. Only the rim must lie in D.
lemma average_diff (o : IsOpen D) (hf : DifferentiableOn ℂ f D)
    {d : ℂ → Space n} (hd : ∀ t ∈ sphere (0 : ℂ) 1, ∀ᶠ s in 𝓝 t, DifferentiableAt ℂ d s)
    (hm : ∀ t ∈ sphere (0 : ℂ) 1, x + d t ∈ D) :
    DifferentiableAt ℂ (average f d) x := by
  let A (z : Space (n+1)) := (fun i : Fin n => z i.succ) + d (z 0)
  let U := interior {z | DifferentiableAt ℂ (f ∘ A) z}
  let b (y : Space n) : Space (n+1) := Fin.cons 0 y
  let v : Space (n+1) := Pi.single 0 1
  have db : Differentiable ℂ b := by
    apply differentiable_pi.mpr
    intro i; cases i using Fin.cases <;> simp [b] <;> fun_prop
  have ea (y : Space n) (t : ℂ) : A (line (b y) v t) = y + d t := by
    ext i; simp [A,line,b,v,Pi.single_apply]
  have du : DifferentiableOn ℂ (f ∘ A) U :=
    fun _ h => (show DifferentiableAt ℂ (f ∘ A) _ from interior_subset (s := {z | DifferentiableAt ℂ (f ∘ A) z}) h).differentiableWithinAt
  have e : average f d = p041_l22 (f ∘ A) v 1 ∘ b := by
    funext y; simp [average,p041_l22,comp_def,ea]
  rw [e]
  apply DifferentiableAt.comp x _ (db x)
  apply p041_l34 isOpen_interior (of_joint isOpen_interior du) one_pos
  intro t ht
  have h0 : line (b x) v t 0 = t := by simp [line,b,v]
  have d0 : Differentiable ℂ (fun z : Space (n+1) => z 0) := by fun_prop
  have dt : Differentiable ℂ (fun z : Space (n+1) => fun i : Fin n => z i.succ) := by fun_prop
  have dA : DifferentiableAt ℂ A (line (b x) v t) :=
    (dt _).add ((show DifferentiableAt ℂ d
      (line (b x) v t 0) by rw [h0]; exact (hd t ht).self_of_nhds).comp (line (b x) v t) (d0 _))
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [dA.continuousAt.preimage_mem_nhds (o.mem_nhds
      (show A (line (b x) v t) ∈ D by rw [ea]; exact hm t ht)),
    (show ∀ᶠ z in 𝓝 (line (b x) v t), DifferentiableAt ℂ d (z 0) from
      (d0 (line (b x) v t)).continuousAt.eventually (show ∀ᶠ s in 𝓝 (line (b x) v t 0), DifferentiableAt ℂ d s by rw [h0]; exact hd t ht))] with z hz dz
  exact (hf.differentiableAt (o.mem_nhds hz)).comp z
    ((dt z).add (dz.comp z (d0 z)))

lemma average_eq (o : IsOpen D) (hf : DifferentiableOn ℂ f D)
    {d : ℂ → Space n} (hd : ∀ t ∈ closedBall (0 : ℂ) 1, DifferentiableAt ℂ d t)
    (h0 : d 0 = 0) (hm : ∀ t ∈ closedBall (0 : ℂ) 1, x + d t ∈ D) :
    average f d x = f x := by
  have H (t) (ht : t ∈ closedBall (0 : ℂ) 1) :
      DifferentiableAt ℂ (fun s => f (x + d s)) t :=
    (hf.differentiableAt (o.mem_nhds (hm t ht))).comp t ((differentiableAt_const _).add (hd t ht))
  unfold average
  rw [circleAverage_of_differentiable_on_off_countable (countable_empty)
    (by rw [abs_one]; exact fun t ht => (H t ht).continuousAt.continuousWithinAt)
    (by rw [abs_one]; exact fun t ht => H t (ball_subset_closedBall ht.1)),h0,add_zero]

variable (I : Set (Fin n)) (a b : ℝ)
def p049_l09 : Set (Space n) :=
  {z ∈ UnitPolydisc n | (∀ i ∈ I, a < ‖z i‖) ∨ (∀ i ∉ I, ‖z i‖ < b)}
abbrev HartogsFigure := @p049_l09

def p050_l12 {m : ℕ} (T : Space n → Space m) := T '' UnitPolydisc n
abbrev FigureHull := @p050_l12

-- At one step of the product Cauchy integral, the moving pole and all
-- the free parameters are packed into the last n coordinates. The first
-- coordinate runs round the integration circle.
private def circleStep (g : Space n → ℂ) (i : Fin n) (c : ℝ) (x : Space n) :=
  (2 * π * Complex.I : ℂ)⁻¹ * ∮ w in C(0, c), g (update x i w) / (w - x i)

private lemma circleStep_diff {g : Space n → ℂ} {i : Fin n} {c : ℝ}
    (op : IsOpen D) (dg : DifferentiableOn ℂ g D) (inner : ‖x i‖ < c)
    (rim : ∀ w ∈ sphere (0 : ℂ) c, update x i w ∈ D) :
    DifferentiableAt ℂ (circleStep g i c) x := by
  have pos := (norm_nonneg _).trans_lt inner
  let tail (z : Space (n+1)) : Space n := fun j => z j.succ
  let A (z : Space (n+1)) := update (tail z) i (z 0)
  let G (z : Space (n+1)) := z 0 * (g (A z) / (z 0 - tail z i))
  let W := A ⁻¹' D ∩ {z | z 0 ≠ tail z i}
  let base (y : Space n) : Space (n+1) := Fin.cons 0 y
  let v : Space (n+1) := Pi.single 0 1
  have db : Differentiable ℂ base := by
    apply differentiable_pi.mpr
    intro j; cases j using Fin.cases <;> simp [base]
    fun_prop
  have da : Differentiable ℂ A := by
    apply differentiable_pi.mpr
    intro j; by_cases h : j = i
    · simp [A,h]; fun_prop
    · simp [A,update_of_ne h,tail]; fun_prop
  have ow : IsOpen W :=
    (op.preimage da.continuous).inter (isOpen_ne_fun (by fun_prop) (by unfold tail; fun_prop))
  have dG : DifferentiableOn ℂ G W := by
    intro z hz
    have reg := (dg.differentiableAt (op.mem_nhds hz.1)).comp z (da z)
    apply DifferentiableAt.differentiableWithinAt
    unfold G
    apply DifferentiableAt.mul (by fun_prop)
    simp only [div_eq_mul_inv]
    apply DifferentiableAt.mul
    · exact reg
    · apply DifferentiableAt.inv
      · unfold tail; fun_prop
      · exact sub_ne_zero.mpr hz.2
  have eq (y : Space n) (w : ℂ) :
      line (base y) v w 0 = w ∧ tail (line (base y) v w) = y := by
    constructor
    · simp [line,base,v]
    · funext j; simp [line,tail,base,v]
  have formula : circleStep g i c = p041_l22 G v c ∘ base := by
    funext y
    rw [circleStep,Function.comp_apply,p041_l22,circleAverage_eq_circleIntegral pos.ne',
      smul_eq_mul]
    congr 1
    apply circleIntegral.integral_congr pos.le
    intro w hw
    have ne : w ≠ 0 := by
      intro h
      exact pos.ne (by simpa [mem_sphere,h] using hw)
    simp only [Function.comp_apply,sub_zero,smul_eq_mul,G,A,(eq y w).1,(eq y w).2]
    rw [inv_mul_cancel_left₀ ne]
  rw [formula]
  apply DifferentiableAt.comp x _ (db x)
  apply p041_l34 ow (of_joint ow dG) pos
  intro w hw
  refine ⟨?_,?_⟩
  · change update _ _ _ ∈ D
    rw [(eq x w).1,(eq x w).2]
    exact rim w hw
  · change line (base x) v w 0 ≠ tail (line (base x) v w) i
    rw [(eq x w).1,(eq x w).2]
    intro h
    exact inner.ne (by simpa [mem_sphere,h] using hw)

-- With no repeated indices, substituting an integration variable never
-- changes any of the remaining poles.
private lemma polesAgree {l : List (Fin n)} {r : Radius n} {x y : Space n}
    (h : ∀ j ∈ l, x j = y j) :
    p015_l76 0 r x f l = p015_l76 0 r y f l := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    have tail := ih fun j hj => h j (List.mem_cons_of_mem i hj)
    funext z
    rw [p015_l76,p015_l76,tail,h i (by simp)]

private def torusValue (r : Radius n) (f : Space n → ℂ) (l : List (Fin n)) (x : Space n) :=
  p015_l76 0 r x f l x

private lemma torusStep {l : List (Fin n)} {r : Radius n} {i : Fin n} (hi : i ∉ l) :
    torusValue r f (i :: l) = circleStep (torusValue r f l) i (r.val i) := by
  have eq (y : Space n) (w : ℂ) :
      p015_l76 0 r y f l = p015_l76 0 r (update y i w) f l :=
    polesAgree fun j hj => (update_of_ne (show j ≠ i from fun h => hi (h ▸ hj)) _ _).symm
  funext y
  simp only [torusValue,p015_l76,circleStep,Pi.zero_apply]
  congr 1
  apply circleIntegral.integral_congr (r.property i).le
  intro w _
  rw [eq y w]

-- After the integrations indexed by l, only the remaining axial
-- variables must still lie in the annulus.
private def partialRegion (c : ℝ) (l : List (Fin n)) : Set (Space n) :=
  {x ∈ UnitPolydisc n | (∀ i ∈ l, ‖x i‖ < c) ∧
    ∀ i ∈ I \ {j | j ∈ l}, a < ‖x i‖}

private lemma partialRegion_open (c : ℝ) (l : List (Fin n)) :
    IsOpen (partialRegion I a c l) := by
  refine isOpen_ball.inter (IsOpen.inter ?_ ?_)
  · change IsOpen {x : Space n | ∀ i ∈ {j | j ∈ l}, ‖x i‖ < c}
    simp only [setOf_forall]
    exact (Set.toFinite _).isOpen_biInter fun i _ => isOpen_lt (by fun_prop) continuous_const
  · change IsOpen {x : Space n | ∀ i ∈ I \ {j | j ∈ l}, a < ‖x i‖}
    simp only [setOf_forall]
    exact (Set.toFinite _).isOpen_biInter fun i _ => isOpen_lt continuous_const (by fun_prop)

private lemma torusDiff {r : Radius n} {c : ℝ} (bounds : c ∈ Ioo a 1)
    (same : ∀ j, r.val j = c) (hf : DifferentiableOn ℂ f (p049_l09 I a b))
    (l : List (Fin n)) (distinct : l.Nodup) :
    DifferentiableOn ℂ (torusValue r f l) (partialRegion I a c l) := by
  induction l with
  | nil =>
    change DifferentiableOn ℂ f _
    apply hf.mono
    intro x hx
    exact ⟨hx.1,Or.inl fun i hi => hx.2.2 i ⟨hi,by simp⟩⟩
  | cons i l ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp distinct
    rw [torusStep fresh,same]
    intro x hx
    apply DifferentiableAt.differentiableWithinAt
    apply circleStep_diff (partialRegion_open I a c l) (ih rest) (hx.2.1 i (by simp))
    intro w hw
    have modulus : ‖w‖ = c := by simpa [mem_sphere] using hw
    refine ⟨p013_l32.mpr ?_,?_,?_⟩
    · intro j
      by_cases h : j = i
      · simp [h,modulus,bounds.2]
      rw [update_of_ne h]
      exact p013_l32.mp hx.1 j
    · intro j hj
      rw [update_of_ne (show j ≠ i from fun h => fresh (h ▸ hj))]
      exact hx.2.1 j (List.mem_cons_of_mem i hj)
    · rintro j ⟨hj,notin⟩
      by_cases h : j = i
      · simp [h,modulus,bounds.1]
      rw [update_of_ne h]
      exact hx.2.2 j ⟨hj,fun hj' => (List.mem_cons.mp hj').elim h notin⟩

private lemma figure_open : IsOpen (p049_l09 I a b) := by
  have ho : IsOpen {x : Space n | ∀ i ∈ I, a < ‖x i‖} := by
    simp only [setOf_forall]; exact (Set.toFinite I).isOpen_biInter
      fun i _ => isOpen_lt continuous_const (by fun_prop)
  have ho' : IsOpen {x : Space n | ∀ i ∉ I, ‖x i‖ < b} := by
    simp only [setOf_forall]; exact (Set.toFinite Iᶜ).isOpen_biInter
      fun i _ => isOpen_lt (by fun_prop) continuous_const
  exact isOpen_ball.inter (ho.union ho')

-- On the thin arm all closed axial discs stay in the figure, so the
-- ordinary one-variable Cauchy formula undoes each integration.
private lemma torusCore {r : Radius n} (small : ∀ j, r.val j < 1)
    (hf : DifferentiableOn ℂ f (p049_l09 I a b))
    (l : List (Fin n)) (distinct : l.Nodup) (axes : ∀ j ∈ l, j ∈ I)
    (x : Space n) (unit : x ∈ UnitPolydisc n)
    (inner : ∀ j ∈ l, ‖x j‖ < r.val j) (thin : ∀ j ∉ I, ‖x j‖ < b) :
    torusValue r f l x = f x := by
  induction l generalizing x with
  | nil => rfl
  | cons i l ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp distinct
    have axis := axes i (by simp)
    have inside (w) (hw : w ∈ closedBall (0 : ℂ) (r.val i)) :
        update x i w ∈ UnitPolydisc n ∧ ∀ j ∉ I, ‖update x i w j‖ < b := by
      constructor
      · apply p013_l32.mpr
        intro j
        by_cases h : j = i
        · rw [h,update_self]
          exact (mem_closedBall_zero_iff.mp hw).trans_lt (small i)
        rw [update_of_ne h]
        exact p013_l32.mp unit j
      · intro j hj
        rw [update_of_ne (show j ≠ i from fun h => hj (h.symm ▸ axis))]
        exact thin j hj
    have reg (w) (hw : w ∈ closedBall (0 : ℂ) (r.val i)) :
        DifferentiableAt ℂ (slice f x i) w :=
      (hf.differentiableAt ((figure_open I a b).mem_nhds
        ⟨(inside w hw).1,Or.inr (inside w hw).2⟩)).comp w (update_diff x i w)
    have smooth : DiffContOnCl ℂ (slice f x i) (ball 0 (r.val i)) := by
      refine ⟨fun w hw => (reg w (ball_subset_closedBall hw)).differentiableWithinAt,?_⟩
      rw [closure_ball _ (r.property i).ne']
      exact fun w hw => (reg w hw).continuousAt.continuousWithinAt
    have formula := Chapter00.p011_l04 smooth
      (mem_ball_zero_iff.mpr (inner i (by simp)))
    rw [show slice f x i (x i) = f x by simp [slice]] at formula
    rw [torusStep fresh,circleStep,formula]
    congr 1
    apply circleIntegral.integral_congr (r.property i).le
    intro w hw
    obtain ⟨u,t⟩ := inside w (sphere_subset_closedBall hw)
    have tail := ih rest (fun j hj => axes j (List.mem_cons_of_mem i hj)) _ u
      (fun j hj => by
        rw [update_of_ne (show j ≠ i from fun h => fresh (h ▸ hj))]
        exact inner j (List.mem_cons_of_mem i hj)) t
    dsimp only
    rw [tail]
    rfl

def innerProductBox (c : ℝ) : Set (Space n) :=
  {x ∈ UnitPolydisc n | ∀ j ∈ I, ‖x j‖ < c}

private lemma innerProductBox_open (c : ℝ) : IsOpen (innerProductBox I c) := by
  have o : IsOpen {x : Space n | ∀ i ∈ I, ‖x i‖ < c} := by
    simp only [setOf_forall]
    exact (Set.toFinite I).isOpen_biInter fun i _ => isOpen_lt (by fun_prop) continuous_const
  exact isOpen_ball.inter o

-- Keep the axial coordinates fixed. The transverse slice is connected
-- and meets the thin arm, even when the axial point lies in every annulus.
private lemma fiberAgreement {g : Space n → ℂ} (positive : 0 < b)
    (hx : x ∈ UnitPolydisc n)
    (regular : ∀ y ∈ UnitPolydisc n, (∀ i ∈ I, y i = x i) →
      DifferentiableAt ℂ f y ∧ DifferentiableAt ℂ g y)
    (agree : ∀ y ∈ UnitPolydisc n, (∀ i ∈ I, y i = x i) →
      (∀ i ∉ I, ‖y i‖ < b) → f y = g y) :
    f x = g x := by
  classical
  let y (s : ℂ) (i : Fin n) := if i ∈ I then x i else s * x i
  have dy : Differentiable ℂ y := by
    apply differentiable_pi.mpr
    intro i
    by_cases h : i ∈ I
    · simp [y,h]
    · simp [y,h]
  let T := y ⁻¹' UnitPolydisc n
  have ot : IsOpen T := isOpen_ball.preimage dy.continuous
  have ct : Convex ℝ T := by
    intro p hp q hq u v hu hv huv
    have eq : y (u • p + v • q) = u • y p + v • y q := by
      funext i; by_cases hi : i ∈ I
      · simp only [y,hi,if_pos,Pi.add_apply,Pi.smul_apply,← add_smul,huv,one_smul]
      · simp [y,hi,add_mul,mul_assoc]
    change y _ ∈ UnitPolydisc n; rw [eq]; exact convex_ball _ _ hp hq hu hv huv
  have e1 : y 1 = x := by ext i; simp [y]
  have e0 : (0 : ℂ) ∈ T := by
    apply p013_l32.mpr; intro i; by_cases hi : i ∈ I <;>
      simp [y,hi,p013_l32.mp hx i]
  have fixed (s : ℂ) (i) (hi : i ∈ I) : y s i = x i := by simp [y,hi]
  have df : DifferentiableOn ℂ (f ∘ y) T :=
    fun s hs => ((regular _ hs (fixed s)).1.comp s (dy s)).differentiableWithinAt
  have dg : DifferentiableOn ℂ (g ∘ y) T :=
    fun s hs => ((regular _ hs (fixed s)).2.comp s (dy s)).differentiableWithinAt
  have near : (f ∘ y) =ᶠ[𝓝 0] (g ∘ y) := by
    filter_upwards [ot.mem_nhds e0,ball_mem_nhds (0 : ℂ) positive] with s hs small
    apply agree _ hs (fixed s)
    intro i hi
    simp only [y,if_neg hi,norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (p013_l32.mp hx i).le).trans_lt
      (mem_ball_zero_iff.mp small)
  have eq := (df.analyticOnNhd ot).eqOn_of_preconnected_of_eventuallyEq
    (dg.analyticOnNhd ot) ct.isPreconnected e0 near
  simpa [e1] using eq (x := 1) (show (1 : ℂ) ∈ T by change y 1 ∈ UnitPolydisc n; rwa [e1])

-- Pages 49–50. Any enumeration of the axial indices gives the
-- displayed integral. Each coordinate radius in r is the same c.
theorem p049_l35 (ha : a ∈ Ioo 0 1) (hb : b ∈ Ioo 0 1)
    (hf : DifferentiableOn ℂ f (p049_l09 I a b))
    {c : ℝ} (bounds : c ∈ Ioo a 1) (l : List (Fin n)) (distinct : l.Nodup)
    (axes : ∀ i, i ∈ l ↔ i ∈ I) :
    let r : Radius n := ⟨fun _ => c,fun _ => ha.1.trans bounds.1⟩
    let F := fun x => p015_l76 0 r x f l x
    DifferentiableOn ℂ F (innerProductBox I c) ∧
      EqOn F f (innerProductBox I c ∩ p049_l09 I a b) := by
  intro r F
  have df : DifferentiableOn ℂ F (innerProductBox I c) := by
    apply (torusDiff I a b (r := r) bounds (fun _ => rfl) hf l distinct).mono
    intro x hx
    exact ⟨hx.1,fun i hi => hx.2 i ((axes i).mp hi),
      fun i hi => (hi.2 ((axes i).mpr hi.1)).elim⟩
  have core (y) (hy : y ∈ innerProductBox I c) (thin : ∀ i ∉ I, ‖y i‖ < b) :
      F y = f y :=
    torusCore I a b (r := r) (fun _ => bounds.2) hf l distinct
      (fun i => (axes i).mp) y hy.1 (fun i hi => hy.2 i ((axes i).mp hi)) thin
  refine ⟨df,?_⟩
  rintro x ⟨hx,_,outer|thin⟩
  · have inside (y) (hy : y ∈ UnitPolydisc n) (fixed : ∀ i ∈ I, y i = x i) :
        y ∈ innerProductBox I c ∧ y ∈ p049_l09 I a b := by
      refine ⟨⟨hy,fun i hi => ?_⟩,hy,Or.inl fun i hi => ?_⟩
      · rw [fixed i hi]; exact hx.2 i hi
      · rw [fixed i hi]; exact outer i hi
    apply fiberAgreement I b hb.1 hx.1
    · intro y hy fixed
      obtain ⟨u,v⟩ := inside y hy fixed
      exact ⟨df.differentiableAt ((innerProductBox_open I c).mem_nhds u),
        hf.differentiableAt ((figure_open I a b).mem_nhds v)⟩
    · exact fun y hy fixed => core y (inside y hy fixed).1
  · exact core x hx thin

abbrev HartogsProductIntegral := @p049_l35

-- In several axial dimensions one fixed inner product and the original
-- figure need not cover the polydisc. Take every a < c < 1. Uniqueness
-- on the transverse fibres makes the integral independent of c.
theorem theorem_2_1_4 (ha : a ∈ Ioo 0 1) (hb : b ∈ Ioo 0 1)
    (hf : DifferentiableOn ℂ f (p049_l09 I a b)) :
    p048_l32 (p049_l09 I a b) (UnitPolydisc n) f := by
  classical
  let l := I.toFinset.toList
  have axes (i) : i ∈ l ↔ i ∈ I := by simp [l]
  have distinct : l.Nodup := Finset.nodup_toList _
  have fill (c) (hc : c ∈ Ioo a 1) :
      ∃ G : Space n → ℂ, DifferentiableOn ℂ G (innerProductBox I c) ∧
        EqOn G f (innerProductBox I c ∩ p049_l09 I a b) :=
    ⟨_,p049_l35 I a b ha hb hf hc l distinct axes⟩
  choose G hG using fill
  have unique (x : Space n) {c d} (hc : c ∈ Ioo a 1) (hd : d ∈ Ioo a 1)
      (xc : x ∈ innerProductBox I c) (xd : x ∈ innerProductBox I d) :
      G c hc x = G d hd x := by
    have inside {y} (hy : y ∈ UnitPolydisc n) (fixed : ∀ i ∈ I, y i = x i)
        {e} (xe : x ∈ innerProductBox I e) : y ∈ innerProductBox I e :=
      ⟨hy,fun i hi => by rw [fixed i hi]; exact xe.2 i hi⟩
    apply fiberAgreement I b hb.1 xc.1
    · intro y hy fixed
      exact ⟨(hG c hc).1.differentiableAt
        ((innerProductBox_open I c).mem_nhds (inside hy fixed xc)),
        (hG d hd).1.differentiableAt
        ((innerProductBox_open I d).mem_nhds (inside hy fixed xd))⟩
    · intro y hy fixed thin
      have hit : y ∈ p049_l09 I a b := ⟨hy,Or.inr thin⟩
      exact ((hG c hc).2 ⟨inside hy fixed xc,hit⟩).trans
        ((hG d hd).2 ⟨inside hy fixed xd,hit⟩).symm
  have cover (x : Space n) (hx : x ∈ UnitPolydisc n) :
      ∃ c ∈ Ioo a 1, x ∈ innerProductBox I c := by
    obtain ⟨c,low,high⟩ := exists_between (max_lt ha.2 (mem_ball_zero_iff.mp hx))
    obtain ⟨ac,xc⟩ := max_lt_iff.mp low
    exact ⟨c,⟨ac,high⟩,hx,fun i _ => (norm_le_pi_norm x i).trans_lt xc⟩
  choose c bounds inside using cover
  let F (x : Space n) := if h : x ∈ UnitPolydisc n then G (c x h) (bounds x h) x else 0
  refine ⟨fun _ hx => hx.1,F,?_,?_⟩
  · intro x hx
    have near := (innerProductBox_open I _).mem_nhds (inside x hx)
    apply DifferentiableAt.differentiableWithinAt
    refine ((hG _ (bounds x hx)).1.differentiableAt near).congr_of_eventuallyEq ?_
    filter_upwards [near] with y hy
    simp only [F,dif_pos hy.1]
    exact unique y _ _ (inside y hy.1) hy
  · intro x hx
    simp only [F,dif_pos hx.1]
    exact (hG _ (bounds x hx.1)).2 ⟨inside x hx.1,hx⟩
abbrev HartogsExtension := @theorem_2_1_4

section RealPlane

def realPlaneComplement : Set (Space 2) :=
  {x | (x 0).im ≠ 0 ∨ (x 1).im ≠ 0}

lemma realPlaneComplement_open : IsOpen realPlaneComplement :=
  (isOpen_ne_fun (continuous_im.comp (continuous_apply 0)) continuous_const).union
    (isOpen_ne_fun (continuous_im.comp (continuous_apply 1)) continuous_const)

-- The new transverse coordinate is twice the difference between
-- −i(w − p₂) and (z − p₁)² + 1/4. Above real z the missing plane
-- can meet neither the axial annulus nor the thin transverse disc.
private def bentFigure (p z : Space 2) : Space 2 :=
  ![p 0 + z 0, p 1 + Complex.I * ((z 0)^2 + 1/4 + (z 1)/2)]

private def straighten (p w : Space 2) : Space 2 :=
  ![w 0 - p 0, 2 * (-Complex.I * (w 1 - p 1) - (w 0 - p 0)^2 - 1/4)]

private lemma bentFigure_maps {p : Space 2} (hp : p ∉ realPlaneComplement) :
    MapsTo (bentFigure p) (p049_l09 {0} (3/4) (1/4)) realPlaneComplement := by
  simp only [realPlaneComplement,mem_setOf_eq,not_or,not_not] at hp
  intro z hz
  by_cases e : (z 0).im = 0
  · right
    have positive : 0 < (z 0).re ^ 2 + 1/4 + (z 1).re/2 := by
      have low := neg_le_abs (z 1).re |>.trans (abs_re_le_norm _)
      rcases hz.2 with annulus | thin
      · have big := annulus 0 (mem_singleton _)
        have small := (norm_le_pi_norm z 1).trans_lt (mem_ball_zero_iff.mp hz.1)
        have re : ((z 0).re : ℂ) = z 0 := by apply Complex.ext <;> simp [e]
        have bound : 3/4 < |(z 0).re| := by
          rwa [← Real.norm_eq_abs,← Complex.norm_real,re]
        nlinarith [sq_abs (z 0).re]
      · have small := thin 1 (by simp)
        nlinarith [sq_nonneg (z 0).re]
    have value : (bentFigure p z 1).im = (z 0).re ^ 2 + 1/4 + (z 1).re/2 := by
      simp [bentFigure,hp.2,pow_two,e]
    exact value.trans_ne positive.ne'
  · left
    simpa [bentFigure,hp.1] using e

-- For a nonreal first coordinate the entire transverse fibre lies in
-- the original open set. Thus the filled figure agrees with f there.
private lemma realPlane_local {p : Space 2} (hp : p ∉ realPlaneComplement)
    {f : Space 2 → ℂ} (df : DifferentiableOn ℂ f realPlaneComplement) :
    ∃ G : Space 2 → ℂ, ∀ᶠ w in 𝓝 p,
      DifferentiableAt ℂ G w ∧ ((w 0).im ≠ 0 → G w = f w) := by
  have dt : Differentiable ℂ (bentFigure p) := by
    apply differentiable_pi.mpr
    intro i; fin_cases i <;> simp [bentFigure] <;> fun_prop
  have ds : Differentiable ℂ (straighten p) := by
    apply differentiable_pi.mpr
    intro i; fin_cases i <;> simp [straighten] <;> fun_prop
  have rightInverse (w) : bentFigure p (straighten p w) = w := by
    funext i; fin_cases i <;> simp [bentFigure,straighten]
    ring_nf
    simp [I_sq]
  have center : straighten p p ∈ UnitPolydisc 2 := by
    apply mem_ball_zero_iff.mpr
    apply (pi_norm_lt_iff one_pos).mpr
    intro i; fin_cases i <;> norm_num [straighten]
  obtain ⟨_,F,dF,eq⟩ := theorem_2_1_4 {0} (3/4) (1/4) (by constructor <;> norm_num)
    (by constructor <;> norm_num) (df.comp dt.differentiableOn (bentFigure_maps hp))
  refine ⟨F ∘ straighten p,?_⟩
  filter_upwards [(ds p).continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds center)]
    with w hw
  refine ⟨(dF.differentiableAt (isOpen_ball.mem_nhds hw)).comp w (ds w),?_⟩
  intro nonreal
  have agree : F (straighten p w) = (f ∘ bentFigure p) (straighten p w) := by
    refine fiberAgreement {0} (1/4) (by norm_num) hw ?_ ?_
    · intro y hy fixed
      have good : bentFigure p y ∈ realPlaneComplement := by
        left
        have first : bentFigure p y 0 = w 0 := by
          simp [bentFigure,fixed 0 (mem_singleton _),straighten]
        rwa [first]
      exact ⟨dF.differentiableAt (isOpen_ball.mem_nhds hy),
        (df.differentiableAt (realPlaneComplement_open.mem_nhds good)).comp y (dt y)⟩
    · exact fun y hy _ thin => eq (show y ∈ p049_l09 {0} (3/4) (1/4) from ⟨hy,.inr thin⟩)
  simpa only [Function.comp_apply,rightInverse] using agree

-- Recover the value on the plane by approaching through points with
-- nonreal first coordinate. Each local extension has this same limit,
-- so agreement on overlaps needs no further choice of coordinates.
theorem exercise_2_1_10 {f : Space 2 → ℂ} (df : DifferentiableOn ℂ f realPlaneComplement) :
    p048_l32 realPlaneComplement univ f := by
  let shift (w : Space 2) (t : ℝ) := w + t • (![Complex.I,0] : Space 2)
  have tend (w) : Tendsto (shift w) (𝓝[≠] 0) (𝓝 w) := by
    have c : Continuous (shift w) := by unfold shift; fun_prop
    exact (show Tendsto (shift w) (𝓝 0) (𝓝 w) by simpa only [shift,zero_smul,add_zero] using c.tendsto 0).mono_left
      nhdsWithin_le_nhds
  let F (w) := limUnder (𝓝[≠] 0) (f ∘ shift w)
  have eq : EqOn F f realPlaneComplement := fun w hw =>
    ((df.differentiableAt (realPlaneComplement_open.mem_nhds hw)).continuousAt.tendsto.comp
      (tend w)).limUnder_eq
  refine ⟨subset_univ _,F,fun p _ => ?_,eq⟩
  apply DifferentiableAt.differentiableWithinAt
  by_cases hp : p ∈ realPlaneComplement
  · refine (df.differentiableAt (realPlaneComplement_open.mem_nhds hp)).congr_of_eventuallyEq ?_
    filter_upwards [realPlaneComplement_open.mem_nhds hp] with w hw using eq hw
  obtain ⟨G,agree⟩ := realPlane_local hp df
  -- The extension is holomorphic throughout its patch.
  refine agree.self_of_nhds.1.congr_of_eventuallyEq ?_
  filter_upwards [eventually_eventually_nhds.mpr agree] with w hw
  apply Tendsto.limUnder_eq
  have nonreal : ∀ᶠ t in 𝓝[≠] (0 : ℝ), (shift w t 0).im ≠ 0 := by
    by_cases h : (w 0).im = 0
    · filter_upwards [self_mem_nhdsWithin] with t ht
      change (w 0 + t • Complex.I).im ≠ 0
      simpa [Complex.real_smul,h] using (show t ≠ 0 from ht)
    · exact (tend w).eventually
        ((show Continuous (fun x : Space 2 => (x 0).im) by fun_prop).continuousAt.eventually_ne h)
  refine (hw.self_of_nhds.1.continuousAt.tendsto.comp (tend w)).congr' ?_
  filter_upwards [nonreal,(tend w).eventually hw] with t ht h using h.2 ht

abbrev ExtendAcrossRealPlane := @exercise_2_1_10

end RealPlane

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter02
