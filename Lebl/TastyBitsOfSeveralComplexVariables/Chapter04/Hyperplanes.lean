import Lebl.TastyBitsOfSeveralComplexVariables.Chapter04.Patching
import Mathlib.Data.Fin.Embedding

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter04
open Chapter01 Set Function Filter Complex
open scoped ContDiff Topology
variable {n p q : ℕ} {U : Set (Space (n+1))} {V : Set (Space n)} {c : ℂ}

def face (c : ℂ) (x : Space n) : Space (n+1) := Fin.cons c x
def drop (z : Space (n+1)) : Space n := fun i => z i.succ

@[simp] lemma drop_cons (c : ℂ) (y : Space n) : drop (Fin.cons c y) = y := by
  funext i; simp [drop]
def liftSet (s : Block n) := s.map (Fin.succEmb n)

lemma face_diff (c : ℂ) : Differentiable ℂ (face (n := n) c) := by
  apply differentiable_pi.mpr
  intro i; cases i using Fin.cases <;> simp [face] <;> fun_prop

lemma face_smooth (c : ℂ) : ContDiff ℝ ∞ (face (n := n) c) := by
  apply contDiff_pi.mpr
  intro i; cases i using Fin.cases <;> simp [face] <;> fun_prop

lemma face_open (o : IsOpen U) (c : ℂ) : IsOpen (face c ⁻¹' U) := o.preimage (face_diff c).continuous

lemma liftSet_inj : Injective (liftSet (n := n)) := Finset.map_injective _
lemma liftSet_card (S : Block n) : (liftSet S).card = S.card := Finset.card_map _
lemma liftSet_sign (S : Block n) (i : Fin n) : signAt (liftSet S) i.succ = signAt S i := by
  simp [liftSet,signAt,Finset.filter_map,comp_def]

lemma bar_slice {m} {f : Space m → ℂ} {x} (d : DifferentiableAt ℝ f x) (i) :
    B i f x = Chapter00.Dbar (slice f x i) (x i) := by
  unfold Chapter00.Dbar Chapter00.p007_l61
  rw [slice_diff d]
  rfl

lemma bar_face {f : Space (n+1) → ℂ} {x : Space n} (d : DifferentiableAt ℝ f (face c x)) (i) :
    B i (f ∘ face c) x = B i.succ f (face c x) := by
  have e : slice (f ∘ face c) x i = slice f (face c x) i.succ := by
    funext w
    apply congrArg f
    funext j
    cases j using Fin.cases with
    | zero => simp [face,update_of_ne (Ne.symm (Fin.succ_ne_zero i))]
    | succ j => by_cases t : j = i <;> simp [face,t,update_of_ne]
  rw [bar_slice (d.comp x ((face_diff c x).restrictScalars ℝ)),e,bar_slice d]
  simp [face]

def p147_l34 (c : ℂ) (a : Column (n+1)) : Column n :=
  fun S => a (liftSet S) ∘ face c
abbrev TangentialTrace := @p147_l34

lemma trace_db {a : Column (n+1)} (o : IsOpen U) (h : degree U q a) (c : ℂ) :
    degree (face c ⁻¹' U) q (p147_l34 c a) ∧
      ∀ S, EqOn (db (p147_l34 c a) S) (p147_l34 c (db a) S) (face c ⁻¹' U) := by
  refine ⟨⟨fun S => (h.1 _).comp (face_smooth c).contDiffOn (mapsTo_preimage _ _),
    fun S t x hx => h.2 _ (by rwa [liftSet_card]) hx⟩,fun S x hx => ?_⟩
  change _ = db a (S.map (Fin.succEmb n)) (face c x)
  unfold db p138_l30
  rw [Finset.sum_map]
  apply Finset.sum_congr rfl
  intro i _
  change signAt S i * B i (a (liftSet (S.erase i)) ∘ face c) x =
    signAt (liftSet S) i.succ * B i.succ (a ((S.map (Fin.succEmb n)).erase (Fin.succEmb n i)))
      (face c x)
  rw [liftSet_sign,bar_face (der_at o h hx _),← Finset.map_erase]
  rfl

def liftSlot (S : Slot n p) : Slot (n+1) p := ⟨liftSet S.val,(liftSet_card _).trans S.property⟩

theorem exercise_4_5_6 (o : IsOpen U) (a : Biform U p q) (c : ℂ) (T : Slot n p) :
    degree (face c ⁻¹' U) q (p147_l34 c (a.val (liftSlot T))) ∧
      ∀ S, EqOn (db (p147_l34 c (a.val (liftSlot T))) S)
        (p147_l34 c (db (a.val (liftSlot T))) S) (face c ⁻¹' U) :=
  trace_db o (a.property _) c
abbrev TraceCommutesWithBar := @exercise_4_5_6

open Classical in
def liftColumn (a : Column n) : Column (n+1) :=
  fun T => if e : ∃ S, liftSet S = T then a e.choose ∘ drop else 0

lemma lift_coeff (a : Column n) (S) : liftColumn a (liftSet S) = a S ∘ drop := by
  have e : ∃ T, liftSet T = liftSet S := ⟨S,rfl⟩
  simp [liftColumn,e,liftSet_inj e.choose_spec]

lemma no_normal (a : Column n) {T} (h : (0 : Fin (n+1)) ∈ T) : liftColumn a T = 0 := by
  have e : ¬ ∃ S, liftSet S = T := by
    rintro ⟨S,rfl⟩
    simp [liftSet] at h
  simp [liftColumn,e]

lemma tangent {T : Block (n+1)} (h : (0 : Fin (n+1)) ∉ T) : ∃ S, liftSet S = T := by
  refine ⟨Finset.univ.filter (fun i : Fin n => i.succ ∈ T),?_⟩
  ext i
  cases i using Fin.cases <;> simp [liftSet,h]

lemma face_drop (x : Space (n+1)) : face (x 0) (drop x) = x := by
  funext i; cases i using Fin.cases <;> simp [face,drop]

lemma lift_closed (o : IsOpen V) {a : Column n} (h : Cycle V q a) :
    Cycle (drop ⁻¹' V) q (liftColumn a) := by
  have w : IsOpen (drop ⁻¹' V) := o.preimage (by unfold drop; fun_prop)
  have d : degree (drop ⁻¹' V) q (liftColumn a) := by
    constructor
    · intro T
      by_cases m : 0 ∈ T
      · rw [no_normal _ m]; exact contDiffOn_const
      obtain ⟨S,rfl⟩ := tangent m
      rw [lift_coeff]
      exact (h.1.1 S).comp (by unfold drop; fun_prop) (mapsTo_preimage _ _)
    intro T t
    by_cases m : 0 ∈ T
    · rw [no_normal _ m]; exact fun _ _ => rfl
    obtain ⟨S,rfl⟩ := tangent m
    rw [lift_coeff]
    exact fun x hx => h.1.2 S (by rwa [liftSet_card] at t) hx
  refine ⟨d,fun T x hx => ?_⟩
  by_cases m : 0 ∈ T
  · apply Finset.sum_eq_zero
    intro i hi
    by_cases t : i = 0
    · subst i
      obtain ⟨S,e⟩ := tangent (Finset.notMem_erase 0 T)
      rw [bar_slice (der_at w d hx _),← e,lift_coeff]
      have eq : slice (a S ∘ drop) x 0 = fun _ => a S (drop x) := by
        funext z; apply congrArg (a S); funext j; simp [drop]
      simp [eq,Chapter00.Dbar,Chapter00.p007_l61]
    rw [no_normal a (Finset.mem_erase.mpr ⟨Ne.symm t,m⟩)]
    simp [B,p132_l37,barred]
  obtain ⟨S,rfl⟩ := tangent m
  have id : p147_l34 (x 0) (liftColumn a) = a := by
    funext T y; simp [p147_l34,lift_coeff,drop,face]
  have r := (trace_db w d (x 0)).2 S (show drop x ∈ face (x 0) ⁻¹' (drop ⁻¹' V) by
    rw [mem_preimage,face_drop]; exact hx)
  rw [id,h.2 S hx,p147_l34,comp_apply,face_drop] at r
  exact r.symm

lemma extend_column (o : IsOpen U) (c : ℂ)
    (van : Subsingleton (Dolbeault o 0 (q+1))) {a : Column n}
    (h : Cycle (face c ⁻¹' U) q a) :
    ∃ b, Cycle U q b ∧ ∀ S, EqOn (p147_l34 c b S) (a S) (face c ⁻¹' U) := by
  let W := U ∩ drop ⁻¹' (face c ⁻¹' U)
  have w : IsOpen W := o.inter ((face_open o c).preimage (by unfold drop; fun_prop))
  have hit (x) (hx : x ∈ U) (t : x 0 - c = 0) : x ∈ W :=
    ⟨hx,by rw [mem_preimage,mem_preimage,← sub_eq_zero.mp t,face_drop]; exact hx⟩
  obtain ⟨b,d,e⟩ := p148_l26 o w inter_subset_left
    (f := fun x => x 0 - c) (by fun_prop) hit van
    (cycle_restrict (lift_closed (face_open o c) h) inter_subset_right)
  refine ⟨b,d,fun S x hx => ?_⟩
  rw [p147_l34,comp_apply,e _ _ hx (by simp [face]),lift_coeff]
  simp [drop,face]

theorem theorem_4_5_3_coordinate (o : IsOpen U) (c : ℂ)
    (van : Subsingleton (Dolbeault o p (q+1))) (a : Slot n p → Column n)
    (h : ∀ T, Cycle (face c ⁻¹' U) q (a T)) :
    ∃ b : Slot (n+1) p → Column (n+1), (∀ T, Cycle U q (b T)) ∧
      ∀ T S, EqOn (p147_l34 c (b (liftSlot T)) S) (a T S) (face c ⁻¹' U) := by
  classical
  choose u d e using fun T => extend_column o c
    ((vanish_at_slot o (liftSlot T)).mp van) (h T)
  let b (R : Slot (n+1) p) := if s : ∃ T, liftSlot T = R then u s.choose else 0
  refine ⟨b,fun R => ?_,fun T S => ?_⟩
  · unfold b; split
    · exact d _
    exact ⟨grade_zero,fun S _ _ => db_zero S⟩
  have l : ∃ R, liftSlot R = liftSlot T := ⟨T,rfl⟩
  have v : l.choose = T := Subtype.ext (liftSet_inj (congrArg Subtype.val l.choose_spec))
  simpa only [b,dif_pos l,v] using e T S
abbrev CoordinateClosedExtension := @theorem_4_5_3_coordinate

lemma descend_column (o : IsOpen U) (c : ℂ)
    (low : Subsingleton (Dolbeault o 0 (q+1))) (high : Subsingleton (Dolbeault o 0 (q+2))) :
    Subsingleton (Dolbeault (face_open o c) 0 (q+1)) := by
  apply (p139_l07 _).mpr
  intro a h
  obtain ⟨b,d,t⟩ := extend_column o c high h
  obtain ⟨v,u,e⟩ := (p139_l07 _).mp low _ d
  obtain ⟨g,w⟩ := trace_db o u c
  refine ⟨_,g,fun S x hx => (w S hx).trans ?_⟩
  exact (e (liftSet S) hx).trans (t S hx)

theorem corollary_4_5_4_coordinate (o : IsOpen U) (c : ℂ)
    (low : Subsingleton (Dolbeault o p (q+1))) (high : Subsingleton (Dolbeault o p (q+2))) :
    Subsingleton (Dolbeault (face_open o c) p (q+1)) := by
  cases isEmpty_or_nonempty (Slot n p) with
  | inl h => exact ⟨fun _ _ => funext fun i => isEmptyElim i⟩
  | inr h =>
    obtain ⟨T⟩ := h
    exact (vanish_at_slot _ T).mpr (descend_column o c
      ((vanish_at_slot _ (liftSlot T)).mp low) ((vanish_at_slot _ (liftSlot T)).mp high))
abbrev ConsecutiveVanishingDescends := @corollary_4_5_4_coordinate

theorem corollary_4_5_5_coordinate (o : IsOpen U) (c : ℂ)
    (h : ∀ q, 1 ≤ q → q ≤ n → Subsingleton (Dolbeault o 0 q)) :
    ∀ j, 1 ≤ j → j < n → Subsingleton (Dolbeault (face_open o c) 0 j) := by
  rintro (_|j) p t
  · omega
  exact corollary_4_5_4_coordinate o c (h _ p (by omega)) (h _ (by omega) (by omega))
abbrev IntermediateVanishingDescends := @corollary_4_5_5_coordinate

theorem p148_l03 (o : IsOpen U) (c : ℂ) (van : Subsingleton (Dolbeault o 0 1))
    {f : Space n → ℂ} (h : DifferentiableOn ℂ f (face c ⁻¹' U)) :
    ∃ F, DifferentiableOn ℂ F U ∧ EqOn (F ∘ face c) f (face c ⁻¹' U) := by
  let a : Column n := fun T => if T = ∅ then f else 0
  have d : degree (face c ⁻¹' U) 0 a := by
    refine ⟨fun T => ?_,fun T t => ?_⟩
    · unfold a; split
      · exact holo_smooth (face_open o c) h
      exact contDiffOn_const
    simp [a,show T ≠ ∅ by simpa using t,EqOn]
  have t := (p139_l13 (face_open o c) d).mpr (by simpa [a] using h)
  obtain ⟨b,g,e⟩ := extend_column o c van t
  exact ⟨b ∅,(p139_l13 o g.1).mp g,by simpa [p147_l34,liftSet,a] using e ∅⟩
abbrev CoordinateFunctionExtension := @p148_l03

-- Extend the specified identification between two embedded copies of
-- the flat to a linear automorphism of the ambient finite-dimensional space.
lemma adaptedFrame {k m : ℕ} (A : AffineChart k m)
    (embed : Space k →ₗ[ℂ] Space m) (inj : Injective embed) :
    ∃ L : Space m ≃L[ℂ] Space m, ∀ z, L (embed z) = A.axes z := by
  let e := LinearEquiv.ofInjective embed inj
  let f := LinearEquiv.ofInjective A.axes.toLinearMap A.left.injective
  obtain ⟨L,h⟩ := Submodule.exists_linearEquiv_restrict_eq (e.symm.trans f)
  refine ⟨L.toContinuousLinearEquiv,fun z => ?_⟩
  have eq := h (e z)
  rw [LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply] at eq
  exact eq.symm

def insertZero (n : ℕ) : Space n →ₗ[ℂ] Space (n+1) where
  toFun := face 0
  map_add' x y := by funext i; cases i using Fin.cases <;> simp [face]
  map_smul' c x := by funext i; cases i using Fin.cases <;> simp [face]

lemma insertZero_injective (n : ℕ) : Injective (insertZero n) :=
  (show LeftInverse drop (insertZero n) from fun x => drop_cons 0 x).injective

namespace Adapted
variable {m : ℕ} {D : Set (Space m)}

def forward (b : Space m) (L : Space m ≃L[ℂ] Space m) (z : Space m) := b + L z
def backward (b : Space m) (L : Space m ≃L[ℂ] Space m) (z : Space m) := L.symm (z-b)

lemma left (b : Space m) (L : Space m ≃L[ℂ] Space m) :
    LeftInverse (backward b L) (forward b L) := fun z => by simp [backward,forward]
lemma right (b : Space m) (L : Space m ≃L[ℂ] Space m) :
    LeftInverse (forward b L) (backward b L) := fun z => by simp [backward,forward]

lemma forward_diff (b : Space m) (L : Space m ≃L[ℂ] Space m) :
    Differentiable ℂ (forward b L) := by unfold forward; fun_prop
lemma backward_diff (b : Space m) (L : Space m ≃L[ℂ] Space m) :
    Differentiable ℂ (backward b L) := by unfold backward; fun_prop
lemma back_mem (b : Space m) (L : Space m ≃L[ℂ] Space m) :
    MapsTo (backward b L) D (forward b L ⁻¹' D) := fun z hz => by
  rw [mem_preimage,right b L z]
  exact hz

lemma opened (o : IsOpen D) (b : Space m) (L : Space m ≃L[ℂ] Space m) :
    IsOpen (forward b L ⁻¹' D) := o.preimage (forward_diff b L).continuous

lemma transfer (o : IsOpen D) (b : Space m) (L : Space m ≃L[ℂ] Space m)
    (h : Subsingleton (Dolbeault o p q)) : Subsingleton (Dolbeault (opened o b L) p q) := by
  let e := Pullback.equivalence (opened o b L) o (forward_diff b L).differentiableOn
    (backward_diff b L).differentiableOn (mapsTo_preimage _ _) (back_mem b L)
    (fun _ _ => left b L _) (fun _ _ => right b L _) p q
  exact ⟨fun x y => e.symm.injective (h.elim _ _)⟩

lemma vanishing_congr {X Y : Set (Space m)} {x : IsOpen X} {y : IsOpen Y}
    (eq : X = Y) (v : Subsingleton (Dolbeault x p q)) : Subsingleton (Dolbeault y p q) := by
  subst Y
  exact v

end Adapted

theorem corollary_4_5_4 (o : IsOpen U) (A : AffineChart n (n+1))
    (low : Subsingleton (Dolbeault o p (q+1))) (high : Subsingleton (Dolbeault o p (q+2))) :
    Subsingleton (Dolbeault (p149_l03 A o) p (q+1)) := by
  obtain ⟨L,axes⟩ := adaptedFrame A (insertZero n) (insertZero_injective n)
  have flat : face 0 ⁻¹' (Adapted.forward A.origin L ⁻¹' U) = place A ⁻¹' U := by
    ext z
    change A.origin + L (insertZero n z) ∈ U ↔ A.origin + A.axes z ∈ U
    rw [axes]
  exact Adapted.vanishing_congr flat (corollary_4_5_4_coordinate (Adapted.opened o A.origin L) 0
    (Adapted.transfer o A.origin L low) (Adapted.transfer o A.origin L high))
abbrev AffineConsecutiveVanishingDescends := @corollary_4_5_4

theorem corollary_4_5_5 (o : IsOpen U) (A : AffineChart n (n+1))
    (h : ∀ q, 1 ≤ q → q ≤ n → Subsingleton (Dolbeault o 0 q)) :
    ∀ j, 1 ≤ j → j < n → Subsingleton (Dolbeault (p149_l03 A o) 0 j) := by
  rintro (_|j) lower upper
  · omega
  exact corollary_4_5_4 o A (h _ lower (by omega)) (h _ (by omega) (by omega))
abbrev AffineIntermediateVanishingDescends := @corollary_4_5_5

namespace Adapted
open Pullback
variable {m : ℕ} {D : Set (Space m)}

-- The unbarred indices transform by the minors of the constant linear
-- part. The barred columns already carry the conjugate Jacobian.
def matrix (L : Space m ≃L[ℂ] Space m) (i j : Fin m) :=
  L (Pi.single j 1) i

private lemma inverseMatrix (L : Space m ≃L[ℂ] Space m) (i : Fin m) :
    ∑ j, matrix L.symm i j • matrix L j = Pi.single i 1 := by
  funext k
  have expansion : ∑ j, matrix L j k • (Pi.single j 1 : Space m) = L (Pi.single k 1) := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply,matrix]
  have e := congrArg (fun v => L.symm v i) expansion
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
    ContinuousLinearEquiv.symm_apply_apply] at e
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  simpa [matrix,mul_comm,Pi.single_apply,eq_comm] using e

private lemma minors (L : Space m ≃L[ℂ] Space m) (T R : Slot m p) :
    ∑ S : Slot m p, blade (matrix L.symm) R.val S.val * blade (matrix L) S.val T.val =
      if T = R then 1 else 0 := by
  have e := congrFun (Pullback.cancel _ _ (inverseMatrix L)
    (Pi.single R.val 1 : Coeff m)) T.val
  rw [action_single,action_apply,Finset.sum_apply] at e
  let g (S : Block m) := blade (matrix L.symm) R.val S * blade (matrix L) S T.val
  have zero : ∑ S : {S : Block m // ¬ S.card = p}, g S.val = 0 := by
    apply Finset.sum_eq_zero
    intro S _
    have ne : S.val.card ≠ R.val.card := by rw [R.property]; exact S.property
    unfold g
    rw [blade_degree _ _ _ ne,zero_mul]
  have split := Fintype.sum_subtype_add_sum_subtype (fun S : Block m => S.card = p) g
  rw [zero,add_zero] at split
  refine split.trans ?_
  simp only [Pi.smul_apply,smul_eq_mul,Pi.single_apply] at e
  simpa only [g,Subtype.val_inj] using e

def transform (F : Space m → Space m) (L : Space m ≃L[ℂ] Space m)
    (a : Slot m p → Column m) (T : Slot m p) : Column m :=
  ∑ S : Slot m p, blade (matrix L) S.val T.val • pull F (a S)

lemma transform_closed {E : Set (Space m)} {F : Space m → Space m}
    (o : IsOpen D) (v : IsOpen E) (d : DifferentiableOn ℂ F D) (maps : MapsTo F D E)
    (L : Space m ≃L[ℂ] Space m) {a : Slot m p → Column m}
    (c : ∀ S, Cycle E q (a S)) (T : Slot m p) :
    Cycle D q (transform F L a T) := by
  apply (exercise_4_4_4_closed o q).sum_mem
  exact fun S _ => (exercise_4_4_4_closed o q).smul_mem _ (pull_cycle o v d maps (c S))

lemma transform_inverse (o : IsOpen D) (b : Space m) (L : Space m ≃L[ℂ] Space m)
    (a : Slot m p → Column m) (T : Slot m p) (K : Block m)
    {x : Space m} (hx : x ∈ forward b L ⁻¹' D) :
    transform (forward b L) L (transform (backward b L) L.symm a) T K x = a T K x := by
  have inv (R : Slot m p) : pull (forward b L) (pull (backward b L) (a R)) K x = a R K x := by
    change action (rows (forward b L) x) (action (rows (backward b L) (forward b L x))
      (fun S => a R S (backward b L (forward b L x)))) K = _
    rw [Pullback.cancel _ _ (leftRows (opened o b L) o (forward_diff b L).differentiableOn
      (backward_diff b L).differentiableOn (mapsTo_preimage _ _) (fun _ _ => left b L _) hx),
      left b L x]
  simp only [transform,map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
    inv,Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    _ = ∑ R : Slot m p, (if T = R then 1 else 0 : ℂ) * a R K x := by
      apply Finset.sum_congr rfl
      intro R _
      rw [← minors L T R,Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by simp

end Adapted

-- Apply Lebl's tangential restriction in the specified adapted frame.
-- Both index blocks are transformed before the normal index is dropped.
def affineTrace (b : Space (n+1)) (L : Space (n+1) ≃L[ℂ] Space (n+1))
    (a : Slot (n+1) p → Column (n+1)) (T : Slot n p) : Column n :=
  p147_l34 0 (Adapted.transform (Adapted.forward b L) L a (liftSlot T))

lemma adaptedExtension (o : IsOpen U) (A : AffineChart n (n+1))
    (L : Space (n+1) ≃L[ℂ] Space (n+1)) (axes : ∀ z, L (insertZero n z) = A.axes z)
    (van : Subsingleton (Dolbeault o p (q+1))) (a : Slot n p → Column n)
    (h : ∀ T, Cycle (place A ⁻¹' U) q (a T)) :
    ∃ b : Slot (n+1) p → Column (n+1), (∀ T, Cycle U q (b T)) ∧
      ∀ T S, EqOn (affineTrace A.origin L b T S) (a T S) (place A ⁻¹' U) := by
  have flat : face 0 ⁻¹' (Adapted.forward A.origin L ⁻¹' U) = place A ⁻¹' U := by
    ext z
    change A.origin + L (insertZero n z) ∈ U ↔ A.origin + A.axes z ∈ U
    rw [axes]
  obtain ⟨u,closed,trace⟩ := theorem_4_5_3_coordinate (Adapted.opened o A.origin L) 0
    (Adapted.transfer o A.origin L van) a (by rw [flat]; exact h)
  refine ⟨Adapted.transform (Adapted.backward A.origin L) L.symm u,
    Adapted.transform_closed o (Adapted.opened o A.origin L)
      (Adapted.backward_diff A.origin L).differentiableOn (Adapted.back_mem A.origin L)
      _ closed,fun T S z hz => ?_⟩
  have member : z ∈ face 0 ⁻¹' (Adapted.forward A.origin L ⁻¹' U) := by rwa [flat]
  exact (Adapted.transform_inverse o A.origin L u (liftSlot T) (liftSet S)
    (x := face 0 z) member).trans (trace T S member)

theorem theorem_4_5_3 (o : IsOpen U) (A : AffineChart n (n+1))
    (van : Subsingleton (Dolbeault o p (q+1))) (a : Slot n p → Column n)
    (h : ∀ T, Cycle (place A ⁻¹' U) q (a T)) :
    ∃ L : Space (n+1) ≃L[ℂ] Space (n+1), (∀ z, L (insertZero n z) = A.axes z) ∧
      ∃ b : Slot (n+1) p → Column (n+1), (∀ T, Cycle U q (b T)) ∧
        ∀ T S, EqOn (affineTrace A.origin L b T S) (a T S) (place A ⁻¹' U) := by
  obtain ⟨L,axes⟩ := adaptedFrame A (insertZero n) (insertZero_injective n)
  exact ⟨L,axes,adaptedExtension o A L axes van a h⟩
abbrev ClosedExtensionFromAffineHyperplane := @theorem_4_5_3

namespace Adapted

def equation (b : Space (n+1)) (L : Space (n+1) ≃L[ℂ] Space (n+1)) (z : Space (n+1)) :=
  backward b L z 0

lemma equation_diff (b : Space (n+1)) (L : Space (n+1) ≃L[ℂ] Space (n+1)) :
    Differentiable ℂ (equation b L) :=
  differentiable_pi.mp (backward_diff b L) 0

lemma equation_zero (A : AffineChart n (n+1)) (L : Space (n+1) ≃L[ℂ] Space (n+1))
    (axes : ∀ z, L (insertZero n z) = A.axes z) (x : Space (n+1)) :
    equation A.origin L x = 0 ↔ x ∈ range (place A) := by
  have framed (z : Space n) : place A z = forward A.origin L (face 0 z) := by
    change A.origin + A.axes z = A.origin + L (insertZero n z)
    rw [axes]
  constructor
  · intro zero
    let y := backward A.origin L x
    refine ⟨drop y,?_⟩
    rw [framed,← show y 0 = 0 from zero,face_drop]
    exact right A.origin L x
  rintro ⟨z,rfl⟩
  rw [framed,equation,left A.origin L]
  rfl

lemma trace_congr (A : AffineChart n (n+1)) (L : Space (n+1) ≃L[ℂ] Space (n+1))
    (axes : ∀ z, L (insertZero n z) = A.axes z)
    {b c : Slot (n+1) p → Column (n+1)}
    (agree : ∀ T S x, x ∈ U → equation A.origin L x = 0 → b T S x = c T S x)
    (T : Slot n p) (S : Block n) :
    EqOn (affineTrace A.origin L b T S) (affineTrace A.origin L c T S) (place A ⁻¹' U) := by
  intro z hz
  have framed : forward A.origin L (face 0 z) = place A z := by
    change A.origin + L (insertZero n z) = A.origin + A.axes z
    rw [axes]
  have zero := (equation_zero A L axes (place A z)).mpr (mem_range_self _)
  simp only [affineTrace,p147_l34,comp_apply,transform,Finset.sum_apply,Pi.smul_apply,
    Pullback.pull_apply,framed]
  apply Finset.sum_congr rfl
  intro R _
  congr 1
  exact Finset.sum_congr rfl fun K _ => by rw [agree R K _ hz zero]

end Adapted

-- Extend on each hyperplane first. Separate their defining equations
-- by the two strict modulus inequalities. The correction for their
-- product preserves every ambient coefficient on the two zero sets.
theorem exercise_4_5_5 (o : IsOpen U) (A B : AffineChart n (n+1))
    (disjoint : Disjoint (range (place A) ∩ U) (range (place B) ∩ U))
    (van : Subsingleton (Dolbeault o p (q+1))) (a b : Slot n p → Column n)
    (ha : ∀ T, Cycle (place A ⁻¹' U) q (a T)) (hb : ∀ T, Cycle (place B ⁻¹' U) q (b T)) :
    ∃ L M : Space (n+1) ≃L[ℂ] Space (n+1),
      (∀ z, L (insertZero n z) = A.axes z) ∧ (∀ z, M (insertZero n z) = B.axes z) ∧
      ∃ u : Slot (n+1) p → Column (n+1), (∀ T, Cycle U q (u T)) ∧
        (∀ T S, EqOn (affineTrace A.origin L u T S) (a T S) (place A ⁻¹' U)) ∧
        (∀ T S, EqOn (affineTrace B.origin M u T S) (b T S) (place B ⁻¹' U)) := by
  obtain ⟨L,axes,v,cv,ev⟩ := theorem_4_5_3 o A van a ha
  obtain ⟨M,axes',w,cw,ew⟩ := theorem_4_5_3 o B van b hb
  have separate (z) (hz : z ∈ U) (left : Adapted.equation A.origin L z = 0)
      (right : Adapted.equation B.origin M z = 0) : False :=
    disjoint_left.mp disjoint ⟨(Adapted.equation_zero A L axes z).mp left,hz⟩
      ⟨(Adapted.equation_zero B M axes' z).mp right,hz⟩
  choose u closed l r using fun T : Slot (n+1) p =>
    exercise_4_5_5_neighborhoods o o o (Subset.refl _) (Subset.refl _)
      (Adapted.equation_diff A.origin L).differentiableOn
      (Adapted.equation_diff B.origin M).differentiableOn
      (fun z hz h => ⟨hz,separate z hz h⟩) (fun z hz h => ⟨hz,fun e => separate z hz e h⟩)
      ((vanish_at_slot o T).mp van) (cv T) (cw T)
  exact ⟨L,M,axes,axes',u,closed,
    fun T S => (Adapted.trace_congr A L axes l T S).trans (ev T S),
    fun T S => (Adapted.trace_congr B M axes' r T S).trans (ew T S)⟩
abbrev SimultaneousAffineClosedExtension := @exercise_4_5_5

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter04
