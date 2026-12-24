import Lebl.TastyBitsOfSeveralComplexVariables.Chapter04.Dolbeault
import Mathlib.LinearAlgebra.Quotient.Basic

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter04
open Chapter01 Complex Filter Set Function
open scoped Topology ComplexConjugate ContDiff
variable {n p q : ℕ} {U V : Set (Space n)}

def p138_l15 (U : Set (Space n)) (k : ℕ) :=
  (p : Fin (k+1)) → Biform U p.val (k-p.val)
abbrev TotalForm := @p138_l15

lemma conjugate_bar {x : Space n} {f : Space n → ℂ} (d : DifferentiableAt ℝ f x)
    (i : Fin n) : conj (B i (fun z => conj (f z)) x) = DzAt i f x := by
  have e : fderiv ℝ (fun z => conj (f z)) x =
      conjCLE.toContinuousLinearMap.comp (fderiv ℝ f x) :=
    (conjCLE.toContinuousLinearMap.hasFDerivAt.comp x d.hasFDerivAt).fderiv
  simp [B,p132_l37,barred,e,DzAt,p132_l28,map_ofNat]
  <;> ring

def flipColumn (a : Block n → Column n) (S : Block n) : Column n :=
  fun T z => conj (a T S z)

lemma flipped_d (a : Block n → Column n) (o : IsOpen U)
    (d : ∀ T S, ContDiffOn ℝ ∞ (a T S) U) (T S) {x} (hx : x ∈ U) :
    UnbarredExterior a T S x = (-1:ℂ)^S.card * conj (db (flipColumn a S) T x) := by
  unfold UnbarredExterior p138_l18 db p138_l30
  rw [map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul,show conj (signAt T i) = signAt T i by simp [signAt]]
  rw [← conjugate_bar (((d (T.erase i) S).contDiffAt (o.mem_nhds hx)).differentiableAt
    (by simp))]
  rfl

theorem p138_l40_unbarred (o : IsOpen U) {a : Block n → Column n}
    (t : ∀ T, degree U q (a T)) (s : ∀ T, T.card ≠ p → ∀ S, EqOn (a T S) 0 U) :
    (∀ T, degree U q (UnbarredExterior a T)) ∧
      ∀ T, T.card ≠ p+1 → ∀ S, EqOn (UnbarredExterior a T S) 0 U := by
  have h (S) : degree U p (flipColumn a S) :=
    ⟨fun T => conjCLE.contDiff.comp_contDiffOn ((t T).1 S),
      fun T b x hx => by simp [flipColumn,s T b S hx]⟩
  have e (T S) := fun x (hx : x ∈ U) => flipped_d a o (fun T => (t T).1) T S hx
  constructor
  · refine fun T => ⟨fun S => ?_,fun S b x hx => ?_⟩
    · exact (contDiffOn_const.mul (conjCLE.contDiff.comp_contDiffOn
        ((p138_l40 o (h S)).1 T))).congr (fun x hx => e T S x hx)
    rw [e T S x hx]
    have z : db (flipColumn a S) T x = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      rw [bar_zero_on o (show EqOn (flipColumn a S (T.erase i)) 0 U from
        fun y hy => by simp [flipColumn,(t _).2 S b hy]) i hx,mul_zero]
    simp [z]
  intro T b S x hx
  rw [e T S x hx,(p138_l40 o (h S)).2 T b hx]
  simp
abbrev UnbarredRaisesDegree := @p138_l40_unbarred

theorem exercise_4_4_2_unbarred (o : IsOpen U) {a : Block n → Column n}
    (t : ∀ T, degree U q (a T)) (s : ∀ T, T.card ≠ p → ∀ S, EqOn (a T S) 0 U)
    (T S) {x} (hx : x ∈ U) :
    UnbarredExterior (UnbarredExterior a) T S x = 0 := by
  have d (T) : ContDiffOn ℝ ∞ (flipColumn a S T) U :=
    conjCLE.contDiff.comp_contDiffOn ((t T).1 S)
  have h : degree U p (flipColumn a S) :=
    ⟨d,fun T b y hy => by simp [flipColumn,s T b S hy]⟩
  have e (R) : flipColumn (UnbarredExterior a) S R =ᶠ[𝓝 x]
      (((-1:ℂ)^S.card • db (flipColumn a S)) R) := by
    filter_upwards [o.mem_nhds hx] with y hy
    simp [flipColumn,flipped_d a o (fun T => (t T).1) R S hy]
  rw [flipped_d _ o (fun R => ((p138_l40_unbarred o t s).1 R).1) T S hx,
    db_local e,db_smul o _ (p138_l40 o h) T hx,exercise_4_4_2 o d T hx]
  simp
abbrev UnbarredSquaredZero := @exercise_4_4_2_unbarred

lemma degree_local {a : Column n} (h : ∀ x ∈ U, ∃ V ∈ 𝓝 x, degree V q a) :
    degree U q a := by
  constructor
  · intro S x hx
    obtain ⟨V,b,r⟩ := h x hx
    exact ((r.1 S).contDiffAt b).contDiffWithinAt
  intro S e x hx
  obtain ⟨V,b,r⟩ := h x hx
  exact r.2 S e (mem_of_mem_nhds b)

lemma vanish_at_slot (o : IsOpen U) (i : Slot n p) :
    Subsingleton (Dolbeault o p q) ↔ Subsingleton (Dolbeault o 0 q) := by
  refine ⟨fun h => ⟨fun a b => funext fun j => ?_⟩, fun h => (exercise_4_4_6 o).mp h p⟩
  exact congrFun (h.elim (fun _ => a j) (fun _ => b j)) i

theorem exercise_4_4_7 (o : IsOpen U) :
    Subsingleton (Dolbeault o p q) ↔
      ∀ x ∈ U, Subsingleton (Dolbeault (o.connectedComponentIn (x := x)) p q) := by
  classical
  cases isEmpty_or_nonempty (Slot n p) with
  | inl h =>
    have t {V : Set (Space n)} (o : IsOpen V) : Subsingleton (Dolbeault o p q) :=
      ⟨fun _ _ => funext fun i => isEmptyElim i⟩
    exact ⟨fun _ _ _ => t _,fun _ => t _⟩
  | inr h =>
    obtain ⟨i⟩ := h
    simp_rw [vanish_at_slot _ i,p139_l07]
    constructor
    · intro solve x hx a d
      let C := connectedComponentIn U x
      let b : Column n := fun S => C.indicator (a S)
      have c : IsOpen C := o.connectedComponentIn
      have outside (y) (hy : y ∈ U) (ny : y ∉ C) :
          ∃ V ∈ 𝓝 y, ∀ S, EqOn (b S) 0 V := by
        refine ⟨connectedComponentIn U y,o.connectedComponentIn.mem_nhds (mem_connectedComponentIn hy),
          fun S z hz => indicator_of_notMem (s := C) ?_ _⟩
        intro q
        apply ny
        rw [show C = connectedComponentIn U y from
          (connectedComponentIn_eq q).trans (connectedComponentIn_eq hz).symm]
        exact mem_connectedComponentIn hy
      have eq (S) : EqOn (b S) (a S) C := fun _ hz => indicator_of_mem hz _
      have cl : Cycle U q b := by
        constructor
        · apply degree_local
          intro y hy
          by_cases t : y ∈ C
          · exact ⟨C,c.mem_nhds t,fun S => (d.1.1 S).congr (eq S),
              fun S z => (eq S).trans (d.1.2 S z)⟩
          obtain ⟨V,w,l⟩ := outside y hy t
          exact ⟨V,w,fun S => contDiffOn_const.congr (l S),fun S _ => l S⟩
        intro S y hy
        by_cases t : y ∈ C
        · exact (db_local (fun T => (eq T).eventuallyEq_of_mem (c.mem_nhds t)) S).trans
            (d.2 S t)
        obtain ⟨V,w,l⟩ := outside y hy t
        exact (db_local (d := 0) (fun T => (l T).eventuallyEq_of_mem w) S).trans (db_zero S)
      obtain ⟨u,v,m⟩ := solve b cl
      have sub := connectedComponentIn_subset U x
      exact ⟨u,graded_restrict v sub,fun S => ((m S).mono sub).trans (eq S)⟩
    intro solve a d
    let J := {C : Set (Space n) // ∃ x ∈ U, C = connectedComponentIn U x}
    have localSol (C : J) : Boundary C.val q a := by
      obtain ⟨x,hx,e⟩ := C.property
      rw [e]
      exact solve x hx a (cycle_restrict d (connectedComponentIn_subset U x))
    choose u v e using localSol
    choose b m using fun S => glue (fun C : J => C.val) (fun C => u C S) (by
      intro C D z hz
      obtain ⟨x,hx,h⟩ := C.property
      obtain ⟨y,hy,k⟩ := D.property
      have a := connectedComponentIn_eq (show z ∈ connectedComponentIn U x from h ▸ hz.1)
      have t := connectedComponentIn_eq (show z ∈ connectedComponentIn U y from k ▸ hz.2)
      rw [show C = D from Subtype.ext (h.trans (a.trans (t.symm.trans k.symm)))])
    refine ⟨b,degree_local (fun x hx => ?_),fun S x hx => ?_⟩
    · let C : J := ⟨_,x,hx,rfl⟩
      exact ⟨C.val,o.connectedComponentIn.mem_nhds (mem_connectedComponentIn hx),
        fun S => ((v C).1 S).congr (m S C),fun S t => (m S C).trans ((v C).2 S t)⟩
    let C : J := ⟨_,x,hx,rfl⟩
    have w : x ∈ C.val := mem_connectedComponentIn hx
    exact (db_local (fun T => (m T C).eventuallyEq_of_mem (o.connectedComponentIn.mem_nhds w))
      S).trans (e C S w)
abbrev ComponentwiseVanishing := @exercise_4_4_7

namespace Pullback
variable {F G : Space n → Space n} {x : Space n} {f : Space n → ℂ}

def gradient (f : Space n → ℂ) (x : Space n) : Space n := fun i => B i f x
def conjugateCoord (F : Space n → Space n) (i : Fin n) (x : Space n) := conj (F x i)
def rows (F : Space n → Space n) (x : Space n) : Fin n → Space n :=
  fun i => gradient (conjugateCoord F i) x

private lemma evaluated (d : DifferentiableAt ℂ F x) (a : DifferentiableAt ℝ f (F x))
    (j : Fin n) :
    B j (f ∘ F) x =
      let v := fderiv ℂ F x (axis j 1)
      (fderiv ℝ f (F x) v + I * fderiv ℝ f (F x) (I • v)) / 2 := by
  unfold B p132_l37 barred
  rw [(a.hasFDerivAt.comp x (d.restrictScalars ℝ).hasFDerivAt).fderiv,d.fderiv_restrictScalars ℝ]
  have e : axis j I = I • axis j 1 := by
    funext i
    simp [axis_eq,Pi.single_apply]
  simp only [e,ContinuousLinearMap.comp_apply,ContinuousLinearMap.coe_restrictScalars',map_smul]

lemma jacobian (d : DifferentiableAt ℂ F x) (i j : Fin n) :
    rows F x i j = conj (fderiv ℂ F x (axis j 1) i) := by
  let L : Space n →L[ℝ] ℂ := conjCLE.toContinuousLinearMap.comp (ContinuousLinearMap.proj i)
  change B j (L ∘ F) x = _
  rw [evaluated d L.differentiableAt,L.hasFDerivAt.fderiv]
  simp [L]
  ring_nf
  rw [I_sq]
  ring

-- In the real chain rule only the barred terms survive. These are the
-- entries in the conjugate Jacobian, which vary with the base point.
lemma chain (d : DifferentiableAt ℂ F x) (a : DifferentiableAt ℝ f (F x)) :
    gradient (f ∘ F) x = ∑ i, B i f (F x) • rows F x i := by
  funext j
  rw [gradient,evaluated d a j,Finset.sum_apply]
  dsimp only
  rw [p132_l18 a,p132_l18 a,Finset.mul_sum,← Finset.sum_add_distrib,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.smul_apply,smul_eq_mul,jacobian d]
  simp
  ring_nf
  rw [I_sq]
  ring

private lemma conjugateSmooth (o : IsOpen U) (d : DifferentiableOn ℂ F U) (i) :
    ContDiffOn ℝ ∞ (conjugateCoord F i) U :=
  conjCLE.contDiff.comp_contDiffOn (holo_smooth o
    (differentiableOn_pi.mp d i))

lemma leftRows (o : IsOpen U) (v : IsOpen V) (d : DifferentiableOn ℂ F U)
    (e : DifferentiableOn ℂ G V) (m : MapsTo F U V) (l : LeftInvOn G F U) (hx : x ∈ U)
    (i : Fin n) : ∑ j, rows G (F x) i j • rows F x j = Pi.single i 1 := by
  have a := ((conjugateSmooth v e i).contDiffAt (v.mem_nhds (m hx))).differentiableAt
    (by simp)
  change (∑ j, B j (conjugateCoord G i) (F x) • rows F x j) = _
  rw [← chain (d.differentiableAt (o.mem_nhds hx)) a]
  have agree : (conjugateCoord G i) ∘ F =ᶠ[𝓝 x] fun z => conj (z i) := by
    filter_upwards [o.mem_nhds hx] with z hz
    simp [conjugateCoord,l hz]
  funext j
  rw [gradient,bar_local agree,bar_conj_coord]
  simp [Pi.single_apply,eq_comm]

def field (F : Space n → Space n) (S : Block n) : Column n :=
  fun T x => blade (rows F x) S T

private lemma product {a : Column n} (o : IsOpen U) (c : Cycle U q a)
    (hf : DifferentiableAt ℝ f x) (hx : x ∈ U) (T : Block n) :
    db (fun S y => f y * a S y) T x = prepend (gradient f x) (fun S => a S x) T := by
  have zero : db a T x = 0 := c.2 T hx
  calc
    _ = prepend (gradient f x) (fun S => a S x) T + f x * db a T x := by
      simp only [db,p138_l30,prepend_apply,gradient,Finset.mul_sum,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [bar_mul hf (der_at o c.1 hx _)]
      ring
    _ = _ := by rw [zero,mul_zero,add_zero]

-- Each coordinate blade pulls back to a closed form. Indeed, after
-- moving a factor to the front it is the barred differential of the
-- corresponding conjugate coordinate times the remaining closed form.
lemma closed_field (o : IsOpen U) (d : DifferentiableOn ℂ F U) (S : Block n) :
    Cycle U S.card (field F S) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    have homogeneous (T : Block n) (ne : T.card ≠ S.card) :
        EqOn (field F S T) 0 U := fun _ _ => blade_degree _ _ _ ne
    rcases S.eq_empty_or_nonempty with rfl|⟨i,hi⟩
    · have constant : field F ∅ = fun T _ => (Pi.single ∅ 1 : Coeff n) T := by
        funext T y
        exact congrFun (empty (rows F y)) T
      refine ⟨⟨fun T => ?_,homogeneous⟩,fun T y _ => ?_⟩
      · rw [constant]
        exact contDiffOn_const
      rw [constant]
      simp [db,p138_l30,B,p132_l37,barred]
    have tail := ih _ (Finset.erase_ssubset hi)
    have smooth := conjugateSmooth o d i
    let b : Column n := fun T y => (signAt S i * conjugateCoord F i y) * field F (S.erase i) T y
    have regular : degree U (S.erase i).card b :=
      ⟨fun T => (contDiffOn_const.mul smooth).mul (tail.1.1 T),fun T ne y hy => by
        unfold b
        rw [tail.1.2 T ne hy]
        simp⟩
    have eq (T) : EqOn (field F S T) (db b T) U := by
      intro y hy
      have a := (smooth.contDiffAt (o.mem_nhds hy)).differentiableAt (by simp)
      have de : DifferentiableAt ℝ (fun w => signAt S i * conjugateCoord F i w) y :=
        differentiableAt_const _ |>.mul a
      unfold b
      rw [product o tail de hy T]
      simp only [field,front (rows F y) S i hi,Pi.smul_apply,prepend_apply,rows,
        gradient,bar_smul a,smul_eq_mul,Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    refine ⟨⟨fun T => ((p138_l40 o regular).1 T).congr (eq T),homogeneous⟩,fun T y hy => ?_⟩
    rw [db_local (fun K => (eq K).eventuallyEq_of_mem (o.mem_nhds hy)) T]
    exact exercise_4_4_2 o regular.1 T hy

def pull (F : Space n → Space n) : Column n →ₗ[ℂ] Column n where
  toFun a T x := action (rows F x) (fun S => a S (F x)) T
  map_add' a b := by
    funext T x
    exact congrFun (map_add (action (rows F x))
      (fun S => a S (F x)) (fun S => b S (F x))) T
  map_smul' r a := by
    funext T x
    exact congrFun (map_smul (action (rows F x)) r (fun S => a S (F x))) T

lemma pull_apply (F : Space n → Space n) (a : Column n) (T : Block n) (x : Space n) :
    pull F a T x = ∑ S, a S (F x) * field F S T x := by
  change action (rows F x) (fun S => a S (F x)) T = _
  rw [action_apply,Finset.sum_apply]
  rfl

private lemma smoothMap (o : IsOpen U) (d : DifferentiableOn ℂ F U) :
    ContDiffOn ℝ ∞ F U :=
  contDiffOn_pi.mpr fun i => holo_smooth o (differentiableOn_pi.mp d i)

lemma pull_degree {a : Column n} (o : IsOpen U) (d : DifferentiableOn ℂ F U)
    (m : MapsTo F U V) (h : degree V q a) : degree U q (pull F a) := by
  refine ⟨fun T => ?_,fun T ne x hx => ?_⟩
  · simp_rw [show pull F a T = fun y => ∑ S, a S (F y) * field F S T y from
      funext (pull_apply F a T)]
    exact ContDiffOn.sum fun S _ =>
      ((h.1 S).comp (smoothMap o d) m).mul ((closed_field o d S).1.1 T)
  rw [pull_apply]
  apply Finset.sum_eq_zero
  intro S _
  by_cases e : S.card = q
  · rw [show field F S T x = 0 from blade_degree _ _ _ (by rwa [e]),mul_zero]
  rw [h.2 S e (m hx)]
  simp

private lemma decompose (a : Column n) (x : Space n) :
    (fun S => db a S x) = ∑ S, prepend (gradient (a S) x) (Pi.single S 1) := by
  funext T
  rw [Finset.sum_apply]
  simp only [prepend_apply,gradient]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp [Pi.single_apply]

lemma commute {a : Column n} (o : IsOpen U) (v : IsOpen V)
    (d : DifferentiableOn ℂ F U) (m : MapsTo F U V) (h : degree V q a)
    (T : Block n) (hx : x ∈ U) :
    db (pull F a) T x = pull F (db a) T x := by
  have df := d.differentiableAt (o.mem_nhds hx)
  have da (S) := der_at v h (m hx) S
  let term (S T : Block n) (y : Space n) := (a S ∘ F) y * field F S T y
  have smooth (S T) : DifferentiableAt ℝ (term S T) x :=
    ((da S).comp x (df.restrictScalars ℝ)).mul (der_at o (closed_field o d S).1 hx T)
  have sum : db (pull F a) T x = ∑ S, db (term S) T x := by
    simp only [db,p138_l30]
    rw [Finset.sum_comm (s := Finset.univ)]
    apply Finset.sum_congr rfl
    intro i _
    rw [show pull F a (T.erase i) = fun y => ∑ S, term S (T.erase i) y from
      funext (pull_apply F a _),bar_sum _ _ (fun S _ => smooth S _) i,Finset.mul_sum]
  rw [sum]
  change _ = action (rows F x) (fun S => db a S (F x)) T
  rw [decompose,map_sum,Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro S _
  unfold term
  rw [product o (closed_field o d S) ((da S).comp x (df.restrictScalars ℝ)) hx T,
    chain df (da S),move,action_single]
  rfl

lemma pull_cycle {a : Column n} (o : IsOpen U) (v : IsOpen V)
    (d : DifferentiableOn ℂ F U) (m : MapsTo F U V) (h : Cycle V q a) :
    Cycle U q (pull F a) := by
  refine ⟨pull_degree o d m h.1,fun T y hy => ?_⟩
  rw [commute o v d m h.1 T hy,pull_apply]
  exact Finset.sum_eq_zero fun S _ => by rw [h.2 S (m hy)]; simp

lemma pull_boundary {a : Column n} (o : IsOpen U) (v : IsOpen V)
    (d : DifferentiableOn ℂ F U) (m : MapsTo F U V) (h : Boundary V q a) :
    Boundary U q (pull F a) := by
  obtain ⟨b,k,r⟩ := h
  refine ⟨pull F b,pull_degree o d m k,fun T y hy => ?_⟩
  rw [commute o v d m k T hy,pull_apply,pull_apply]
  exact Finset.sum_congr rfl fun S _ => by rw [r S (m hy)]

def cycles (o : IsOpen U) (v : IsOpen V)
    (d : DifferentiableOn ℂ F U) (m : MapsTo F U V) (q : ℕ) :
    exercise_4_4_4_closed v q →ₗ[ℂ] exercise_4_4_4_closed o q :=
  ((pull F).comp (exercise_4_4_4_closed v q).subtype).codRestrict _
    (fun a => pull_cycle o v d m a.property)

abbrev ColumnQuotient (o : IsOpen U) (q : ℕ) :=
  (exercise_4_4_4_closed o q) ⧸ coboundaries o q

def induced (o : IsOpen U) (v : IsOpen V)
    (d : DifferentiableOn ℂ F U) (m : MapsTo F U V) (q : ℕ) :
    ColumnQuotient v q →ₗ[ℂ] ColumnQuotient o q :=
  (coboundaries v q).mapQ (coboundaries o q) (cycles o v d m q) fun _ h =>
    ⟨pull_degree o d m h.1,pull_boundary o v d m h.2⟩

-- Representatives are ambient functions, so the composite need only
-- agree with the original on U. Its difference is the boundary of zero.
lemma inverse (o : IsOpen U) (v : IsOpen V)
    (d : DifferentiableOn ℂ F U) (e : DifferentiableOn ℂ G V)
    (m : MapsTo F U V) (s : MapsTo G V U) (l : LeftInvOn G F U) (q : ℕ) :
    LeftInverse (induced o v d m q) (induced v o e s q) := by
  intro a
  obtain ⟨b,rfl⟩ := Submodule.Quotient.mk_surjective (coboundaries o q) a
  change Submodule.Quotient.mk (cycles o v d m q (cycles v o e s q b)) =
    (Submodule.Quotient.mk b : ColumnQuotient o q)
  apply (Submodule.Quotient.eq _).mpr
  let diff := cycles o v d m q (cycles v o e s q b) - b
  have valid : Cycle U q diff.val := diff.property
  refine ⟨valid.1,0,grade_zero,fun T x hx => ?_⟩
  change db 0 T x = action (rows F x)
    (action (rows G (F x)) (fun S => b.val S (G (F x)))) T - b.val T x
  rw [cancel _ _ (leftRows o v d e m l hx),l hx,db_zero,sub_self]

-- A (p,q)-form is a family of barred q-columns indexed by the
-- unbarred p-blocks. For a vector-space isomorphism one can transport
-- each column separately and keep the same unbarred basis labels.
def equivalence (o : IsOpen U) (v : IsOpen V)
    (d : DifferentiableOn ℂ F U) (e : DifferentiableOn ℂ G V)
    (m : MapsTo F U V) (s : MapsTo G V U) (l : LeftInvOn G F U) (r : LeftInvOn F G V)
    (p q : ℕ) : Dolbeault v p q ≃ₗ[ℂ] Dolbeault o p q := by
  let col : ColumnQuotient v q ≃ₗ[ℂ] ColumnQuotient o q := {
    toLinearMap := induced o v d m q
    invFun := induced v o e s q
    left_inv := inverse v o e d s m r q
    right_inv := inverse o v d e m s l q }
  exact LinearEquiv.piCongrRight fun _ : Slot n p => col

end Pullback

theorem exercise_4_4_5 (u : Chapter00.p006_l08 U) (v : Chapter00.p006_l08 V)
    {F G : Space n → Space n} (h : definition_1_4_1 U V F G) (p q : ℕ) :
    Nonempty (Dolbeault u.1 p q ≃ₗ[ℂ] Dolbeault v.1 p q) := by
  obtain ⟨d,e,m,s,l,r⟩ := h
  exact ⟨Pullback.equivalence v.1 u.1 ((Chapter01.map_iff v.1).mp e)
    ((Chapter01.map_iff u.1).mp d) s m r l p q⟩
abbrev BiholomorphicDolbeaultIsomorphism := @exercise_4_4_5

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter04
