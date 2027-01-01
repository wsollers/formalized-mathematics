import Kinsey.TopologyOfSurfaces.Chapter05.TreeCatalogue
import Kinsey.TopologyOfSurfaces.Chapter05.Valence
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Tauto

noncomputable section
namespace Kinsey.TopologyOfSurfaces.Chapter05
open Chapter01 Drawing Drawing.Point TreeCatalogue Set Topology Function Filter

namespace TreeMarks

private def LeftTail (S : Set ℝ) := ∃ r : ℝ, 0 < r ∧ Iio (-r) ⊆ S
private def RightTail (S : Set ℝ) := ∃ r : ℝ, 0 < r ∧ Ioi r ⊆ S
private def lo (t : ℝ) := -Real.exp (-t)

private lemma lower (S : Set ℝ) : LeftTail (lo ⁻¹' S) ↔ LeftTail S := by
  constructor
  · rintro ⟨r,_,h⟩
    refine ⟨_,Real.exp_pos r,?_⟩
    intro t ht
    change t < -Real.exp r at ht
    have lt : Real.exp r < -t := by linarith
    have pos := (Real.exp_pos r).trans lt
    have member := h (show -Real.log (-t) < -r from neg_lt_neg ((Real.lt_log_iff_exp_lt pos).mpr lt))
    simpa only [mem_preimage,lo,neg_neg,Real.exp_log pos] using member
  rintro ⟨r,hr,h⟩
  refine ⟨r,hr,?_⟩
  intro t ht
  apply h
  change t < -r at ht
  exact neg_lt_neg (show r < Real.exp (-t) by linarith [Real.add_one_le_exp (-t)])

private lemma upper (S : Set ℝ) : RightTail (Real.exp ⁻¹' S) ↔ RightTail S := by
  constructor
  · rintro ⟨r,_,h⟩
    refine ⟨_,Real.exp_pos r,?_⟩
    intro t ht
    have pos := (Real.exp_pos r).trans ht
    have member := h (show r < Real.log t from (Real.lt_log_iff_exp_lt pos).mpr ht)
    simpa only [mem_preimage,Real.exp_log pos] using member
  rintro ⟨r,hr,h⟩
  refine ⟨r,hr,?_⟩
  intro t ht
  exact h (show r < Real.exp t from (show r < t from ht).trans (by
    linarith [Real.add_one_le_exp t]))

-- The two new ends meeting the mark take the place of an ordinary
-- interval about zero. The other two ends retain the original tails.
private lemma splitLine (S : Set ℝ) :
    IsOpen S ↔ IsOpen (lo ⁻¹' S) ∧ IsOpen (Real.exp ⁻¹' S) ∧
      (0 ∈ S → RightTail (lo ⁻¹' S) ∧ LeftTail (Real.exp ⁻¹' S)) := by
  constructor
  · intro opened
    refine ⟨opened.preimage ((Real.continuous_exp.comp continuous_neg).neg),
      opened.preimage Real.continuous_exp,fun zero => ?_⟩
    obtain ⟨a,b,⟨ha,hb⟩,inside⟩ := mem_nhds_iff_exists_Ioo_subset.mp (opened.mem_nhds zero)
    obtain ⟨c,hc⟩ := Filter.mem_atBot_sets.mp
      (Real.tendsto_exp_atBot (gt_mem_nhds (lt_min (neg_pos.mpr ha) hb)))
    let r := max 1 (-c)
    have pos : 0 < r := zero_lt_one.trans_le (le_max_left _ _)
    have bound : -r ≤ c := by linarith [show -c ≤ r from le_max_right _ _]
    constructor
    · refine ⟨r,pos,?_⟩
      intro t ht
      have small : Real.exp (-t) < min (-a) b := hc _ ((neg_lt_neg (show r < t from ht)).le.trans bound)
      exact inside (show -Real.exp (-t) ∈ Ioo a b from
        ⟨by linarith [(lt_min_iff.mp small).1],(neg_neg_of_pos (Real.exp_pos _)).trans hb⟩)
    · refine ⟨r,pos,?_⟩
      intro t ht
      have small : Real.exp t < min (-a) b := hc _ ((show t < -r from ht).le.trans bound)
      exact inside (show Real.exp t ∈ Ioo a b from
        ⟨ha.trans (Real.exp_pos _),(lt_min_iff.mp small).2⟩)
  rintro ⟨left,right,mid⟩
  have openLo : IsOpenMap lo := (Homeomorph.neg ℝ).isOpenMap.comp
    (Real.isOpenEmbedding_exp.isOpenMap.comp (Homeomorph.neg ℝ).isOpenMap)
  apply isOpen_iff_mem_nhds.mpr
  intro t ht
  rcases lt_trichotomy t 0 with lt | rfl | gt
  · have eq : lo (-Real.log (-t)) = t := by
      simp only [lo,neg_neg,Real.exp_log (neg_pos.mpr lt)]
    exact mem_of_superset ((openLo _ left).mem_nhds
      ⟨_,show lo (-Real.log (-t)) ∈ S by rwa [eq],eq⟩) (image_preimage_subset _ _)
  · obtain ⟨⟨r,_,hr⟩,s,_,hs⟩ := mid ht
    apply mem_of_superset (Ioo_mem_nhds (neg_neg_of_pos (Real.exp_pos (-r))) (Real.exp_pos (-s)))
    intro u hu
    rcases lt_trichotomy u 0 with lt | rfl | gt
    · have pos := neg_pos.mpr lt
      have small : Real.log (-u) < -r := (Real.log_lt_iff_lt_exp pos).mpr
        (by linarith [show -Real.exp (-r) < u from hu.1])
      have hit := hr (show r < -Real.log (-u) by linarith)
      simpa only [mem_preimage,lo,neg_neg,Real.exp_log pos] using hit
    · exact ht
    · have hit := hs (show Real.log u < -s from (Real.log_lt_iff_lt_exp gt).mpr hu.2)
      simpa only [mem_preimage,Real.exp_log gt] using hit
  · exact mem_of_superset ((Real.isOpenEmbedding_exp.isOpenMap _ right).mem_nhds
      ⟨_,show Real.exp (Real.log t) ∈ S by rwa [Real.exp_log gt],Real.exp_log gt⟩)
      (image_preimage_subset _ _)

private def Trace {X : Type} (U : Set X) (f : ℝ → X) (x y : X) :=
  IsOpen (f ⁻¹' U) ∧ (x ∈ U → LeftTail (f ⁻¹' U)) ∧ (y ∈ U → RightTail (f ⁻¹' U))

private lemma splitTrace {X : Type} (U : Set X) (f : ℝ → X) (x y : X) :
    Trace U f x y ↔ Trace U (f ∘ lo) x (f 0) ∧ Trace U (f ∘ Real.exp) (f 0) y := by
  unfold Trace
  simp only [preimage_comp]
  rw [splitLine (f ⁻¹' U),lower,upper,mem_preimage]
  tauto

variable {A B : Drawing}

private lemma traceTest (U : Set A.Point) :
    IsOpen U ↔ ∀ i, Trace U (edge i) (node (ports A i false)) (node (ports A i true)) := by
  change A.OpenDrawing U ↔ _
  constructor
  · exact fun h i => ⟨h.1 i,h.2 (i,false),h.2 (i,true)⟩
  intro h
  refine ⟨fun i => (h i).1,?_⟩
  rintro ⟨i,b⟩
  cases b
  · exact (h i).2.1
  · exact (h i).2.2

-- `none` names the inserted vertex and the new right half-edge.
private def cut (d : Fin A.strokes) : Option (Fin A.strokes) → Bool → Option (Fin A.vertices)
  | none, false => none
  | none, true => some (ports A d true)
  | some i, false => some (ports A i false)
  | some i, true => if i = d then none else some (ports A i true)

private def vertex (d : Fin A.strokes) : Option (Fin A.vertices) → A.Point
  | none => edge d 0
  | some i => node i

private def stroke (d : Fin A.strokes) : Option (Fin A.strokes) → ℝ → A.Point
  | none => edge d ∘ Real.exp
  | some i => if i = d then edge d ∘ lo else edge i

private def eraseMark (d : Fin A.strokes) (v : Fin B.vertices ≃ Option (Fin A.vertices))
    (e : Fin B.strokes ≃ Option (Fin A.strokes)) : B.Point → A.Point
  | node i => vertex (A := A) d (v i)
  | edge i t => stroke (A := A) d (e i) t

private lemma remove (d : Fin A.strokes) (v : Fin B.vertices ≃ Option (Fin A.vertices))
    (e : Fin B.strokes ≃ Option (Fin A.strokes))
    (inc : ∀ i b, v (ports B i b) = cut (A := A) d (e i) b) :
    ∃ h : B.Point ≃ₜ A.Point, ∀ i, h (node i) = vertex (A := A) d (v i) := by
  let f := eraseMark (A := A) (B := B) d v e
  let g : A.Point → B.Point
    | node i => node (v.symm (some i))
    | edge i t =>
      if i ≠ d then edge (e.symm (some i)) t
      else if t < 0 then edge (e.symm (some d)) (-Real.log (-t))
      else if 0 < t then edge (e.symm none) (Real.log t)
      else node (v.symm none)
  have back : LeftInverse g f := by
    intro p
    cases p with
    | node i =>
      obtain ⟨a,rfl⟩ := v.symm.surjective i
      cases a <;> simp [g,f,eraseMark,vertex]
    | edge i t =>
      obtain ⟨a,rfl⟩ := e.symm.surjective i
      cases a with
      | none => simp [g,f,eraseMark,stroke,Real.exp_pos,not_lt.mpr (Real.exp_pos t).le]
      | some j =>
        by_cases eq : j = d
        · subst j
          simp [g,f,eraseMark,stroke,lo,Real.exp_pos]
        · simp [g,f,eraseMark,stroke,eq]
  have forth : RightInverse g f := by
    intro p
    cases p with
    | node i => simp [g,f,eraseMark,vertex]
    | edge i t =>
      by_cases eq : i = d
      · subst i
        rcases lt_trichotomy t 0 with h | rfl | h
        · simp [g,f,eraseMark,stroke,lo,h,Real.exp_log (neg_pos.mpr h),-Real.log_neg_eq_log]
        · simp [g,f,eraseMark,vertex]
        · simp [g,f,eraseMark,stroke,h,not_lt.mpr h.le,Real.exp_log h]
      · simp [g,f,eraseMark,stroke,eq]
  have quotient : IsQuotientMap f := by
    refine ⟨isCoinducing_iff.mpr ?_,forth.surjective⟩
    intro U
    rw [traceTest (f ⁻¹' U),traceTest U]
    let T (a : Option (Fin A.strokes)) := Trace U (stroke (A := A) d a)
      (vertex (A := A) d (cut (A := A) d a false)) (vertex (A := A) d (cut (A := A) d a true))
    have rewriteTest (i : Fin B.strokes) :
        Trace (f ⁻¹' U) (edge i) (node (ports B i false)) (node (ports B i true)) ↔ T (e i) := by
      change Trace U (stroke (A := A) d (e i)) (vertex (A := A) d (v (ports B i false)))
        (vertex (A := A) d (v (ports B i true))) ↔ _
      rw [inc,inc]
    simp_rw [rewriteTest]
    refine (e.surjective.forall (p := T)).symm.trans ?_
    have both : Trace U (edge d) (node (ports A d false)) (node (ports A d true)) ↔
        T (some d) ∧ T none := by
      simpa [T,stroke,cut,vertex] using
        splitTrace U (edge d) (node (ports A d false)) (node (ports A d true))
    constructor
    · intro h i
      by_cases eq : i = d
      · subst i; exact both.mpr ⟨h _,h _⟩
      simpa [T,stroke,cut,vertex,eq] using h (some i)
    · intro h a
      cases a with
      | none => exact (both.mp (h d)).2
      | some i =>
        by_cases eq : i = d
        · subst i; exact (both.mp (h d)).1
        simpa [T,stroke,cut,vertex,eq] using h i
  exact ⟨(isHomeomorph_iff_isQuotientMap_injective.mpr ⟨quotient,back.injective⟩).homeomorph f,
    fun i => rfl⟩

private def shift (c : ℝ) : A.Point → A.Point
  | node i => node i
  | edge i t => edge i (t+c)

private lemma shift_cont (c : ℝ) : Continuous (shift (A := A) c) := by
  refine continuous_def.mpr fun U h => ?_
  change A.OpenDrawing U at h
  change A.OpenDrawing _
  have translate : Continuous (fun t : ℝ => t+c) := continuous_id.add continuous_const
  refine ⟨fun i => (h.1 i).preimage translate,?_⟩
  rintro ⟨i,b⟩ inside
  obtain ⟨r,pos,tail⟩ := h.2 (i,b) inside
  refine ⟨r+|c|,add_pos_of_pos_of_nonneg pos (abs_nonneg _),?_⟩
  intro t ht
  change edge i (t+c) ∈ U
  apply tail
  cases b
  · change t < -(r+|c|) at ht
    change t+c < -r
    linarith [le_abs_self c]
  · change r+|c| < t at ht
    change r < t+c
    linarith [neg_le_abs c]

private def slide (A : Drawing) (c : ℝ) : A.Point ≃ₜ A.Point where
  toFun := shift c
  invFun := shift (-c)
  left_inv := by intro p; cases p <;> simp [shift]
  right_inv := by intro p; cases p <;> simp [shift]
  continuous_toFun := shift_cont _
  continuous_invFun := shift_cont _

private def splitAt (A : Drawing) (d : Fin A.strokes) : Drawing where
  vertices := A.vertices+1
  strokes := A.strokes+1
  attach p := (finSuccEquiv A.vertices).symm
    (cut (A := A) d (finSuccEquiv A.strokes p.1) p.2)

def marked (A : Drawing) := Set.range (node (G := A))

-- Work in the current drawing, not the original coordinates: after
-- each insertion the next point can lie on either new half-edge.
private lemma addMark (x : A.Point) :
    ∃ (B : Drawing) (h : B.Point ≃ₜ A.Point), h '' marked B = insert x (marked A) := by
  cases x with
  | node i =>
    refine ⟨A,Homeomorph.refl _,?_⟩
    exact (Set.image_id _).trans (Set.insert_eq_of_mem (show node i ∈ marked A from ⟨i,rfl⟩)).symm
  | edge d c =>
    let B := splitAt A d
    let v : Fin B.vertices ≃ Option (Fin A.vertices) := finSuccEquiv _
    let e : Fin B.strokes ≃ Option (Fin A.strokes) := finSuccEquiv _
    have inc : ∀ i b, v (ports B i b) = cut (A := A) d (e i) b :=
      fun i b => v.apply_symm_apply _
    obtain ⟨h,hn⟩ := remove (A := A) (B := B) d v e inc
    refine ⟨B,h.trans (slide A c),?_⟩
    have atMark (a : Option (Fin A.vertices)) :
        (h.trans (slide A c)) (node (v.symm a)) = shift c (vertex (A := A) d a) := by
      change shift c (h (node (v.symm a))) = _
      rw [hn,v.apply_symm_apply]
    ext x
    constructor
    · rintro ⟨_,⟨i,rfl⟩,rfl⟩
      obtain ⟨a,rfl⟩ := v.symm.surjective i
      rw [atMark]
      cases a with
      | none => exact Or.inl (by simp [shift,vertex])
      | some i => exact Or.inr ⟨i,rfl⟩
    · rintro (rfl | ⟨i,rfl⟩)
      · exact ⟨_,⟨v.symm none,rfl⟩,by rw [atMark]; simp [shift,vertex]⟩
      · exact ⟨_,⟨v.symm (some i),rfl⟩,atMark (some i)⟩

private lemma markAll (s : Set A.Point) (hs : s.Finite) :
    ∃ (B : Drawing) (h : B.Point ≃ₜ A.Point), h '' marked B = s ∪ marked A := by
  induction s, hs using Set.Finite.induction_on with
  | empty =>
    refine ⟨A,Homeomorph.refl _,?_⟩
    rw [empty_union]
    exact Set.image_id _
  | @insert x s _ _ ih =>
    obtain ⟨B,h,eq⟩ := ih
    obtain ⟨C,f,hf⟩ := addMark (h.symm x)
    refine ⟨C,f.trans h,?_⟩
    change (h ∘ f) '' marked C = _
    rw [Set.image_comp,hf,Set.image_insert_eq,h.apply_symm_apply,eq,Set.insert_union]

-- Away from the old nodes the old open edges are disjoint open sets.
-- A new open edge is connected, so it cannot visit two such sets.
def Refines (h : B.Point ≃ₜ A.Point) : Prop :=
  marked A ⊆ h '' marked B ∧
    ∀ i, ∃ j, ∀ t, ∃ s, h (edge i t) = edge j s

private lemma refines_of_marks (h : B.Point ≃ₜ A.Point) (contains : marked A ⊆ h '' marked B) :
    Refines h := by
  refine ⟨contains,fun i => ?_⟩
  let f : ℝ → A.Point := h ∘ edge i
  have hits (t : ℝ) : ∃ j s, f t = edge j s := by
    cases eq : f t with
    | edge j s => exact ⟨j,s,rfl⟩
    | node v =>
      obtain ⟨_,⟨w,rfl⟩,hw⟩ := contains (show node v ∈ marked A from ⟨v,rfl⟩)
      have impossible : node (G := B) w = edge i t := h.injective (hw.trans eq.symm)
      cases impossible
  choose j s hj using hits
  have opened (k : Fin A.strokes) : IsOpen {t | j t = k} := by
    have eq : {t | j t = k} = f ⁻¹' (edge k '' Set.univ) := by
      ext t
      simp [hj,eq_comm]
    rw [eq]
    exact (edge_open k isOpen_univ).preimage (h.continuous.comp (edge_continuous i))
  have cl : IsClopen {t | j t = j 0} := by
    refine ⟨isOpen_compl_iff.mp ?_,opened _⟩
    apply isOpen_iff_forall_mem_open.mpr
    intro t ht
    exact ⟨{u | j u = j t},fun u hu same => ht ((show j u = j t from hu).symm.trans same),
      opened (j t),rfl⟩
  have all := cl.eq_univ ⟨0,rfl⟩
  refine ⟨j 0,fun t => ⟨s t,?_⟩⟩
  have same : j t = j 0 := Set.eq_univ_iff_forall.mp all t
  exact (hj t).trans (by rw [same])

end TreeMarks

open TreeMarks

theorem p101_l28 {A B : Drawing} (e : A.Point ≃ₜ B.Point) (ha : Graph A) :
    ∃ (C : Drawing) (h : C.Point ≃ₜ A.Point), Graph C ∧
      h '' marked C = marked A ∪ e.symm '' marked B ∧
      Refines h ∧ Refines (h.trans e) := by
  have finite : (e.symm '' marked B).Finite := (Set.finite_range (node (G := B))).image e.symm
  obtain ⟨C,h,hc⟩ := markAll (A := A) _ finite
  rw [Set.union_comm] at hc
  have first : marked A ⊆ h '' marked C := by rw [hc]; exact Set.subset_union_left
  have second : marked B ⊆ (h.trans e) '' marked C := by
    intro x hx
    obtain ⟨y,hy,eq⟩ := (show e.symm x ∈ h '' marked C by
      rw [hc]; exact Or.inr ⟨x,hx,rfl⟩)
    exact ⟨y,hy,(congrArg e eq).trans (e.apply_symm_apply x)⟩
  obtain ⟨_,⟨i,rfl⟩,_⟩ := first (show node ⟨0,ha.1⟩ ∈ marked A from ⟨⟨0,ha.1⟩,rfl⟩)
  letI : PreconnectedSpace A.Point := ha.2
  exact ⟨C,h,⟨(Nat.zero_le i.val).trans_lt i.isLt,
    h.symm.surjective.denseRange.preconnectedSpace h.symm.continuous⟩,
    hc,refines_of_marks h first,refines_of_marks _ second⟩
abbrev CommonEdgeSubdivision := @p101_l28

namespace TreeMarks

-- Forgetting the names of the vertices and the orientations of the
-- strokes must not create new topological types.
private lemma reverseTrace {X : Type} (U : Set X) (f : ℝ → X) (x y : X) :
    Trace U (fun t => f (-t)) y x ↔ Trace U f x y := by
  have rev (g : ℝ → X) (a b : X) (h : Trace U g a b) :
      Trace U (fun t => g (-t)) b a := by
    refine ⟨h.1.preimage continuous_neg,?_,?_⟩
    · intro hb
      obtain ⟨r,pos,tail⟩ := h.2.2 hb
      exact ⟨r,pos,fun t ht => tail (show r < -t by linarith [show t < -r from ht])⟩
    · intro ha
      obtain ⟨r,pos,tail⟩ := h.2.1 ha
      exact ⟨r,pos,fun t ht => tail (neg_lt_neg (show r < t from ht))⟩
  exact ⟨fun h => by simpa only [neg_neg] using rev _ _ _ h,rev _ _ _⟩

private def turn (b : Bool) (t : ℝ) := if b then -t else t

private lemma realize {A B : Drawing} (iso : Isomorphic A B) : Nonempty (A.Point ≃ₜ B.Point) := by
  obtain ⟨v,e,h⟩ := iso
  have orient (i : Fin A.strokes) : ∃ b : Bool,
      v (ports A i false) = ports B (e i) b ∧ v (ports A i true) = ports B (e i) (!b) := by
    rcases h i with p | p
    · exact ⟨false,p⟩
    · exact ⟨true,p⟩
  choose b hb using orient
  let f : A.Point → B.Point
    | node i => node (v i)
    | edge i t => edge (e i) (turn (b i) t)
  let g : B.Point → A.Point
    | node i => node (v.symm i)
    | edge i t => edge (e.symm i) (turn (b (e.symm i)) t)
  have twice (c : Bool) (t : ℝ) : turn c (turn c t) = t := by cases c <;> simp [turn]
  have back : LeftInverse g f := by intro p; cases p <;> simp [f,g,twice]
  have forth : RightInverse g f := by intro p; cases p <;> simp [f,g,twice]
  have quotient : IsQuotientMap f := by
    refine ⟨isCoinducing_iff.mpr ?_,forth.surjective⟩
    intro U
    rw [traceTest (f ⁻¹' U),traceTest U]
    refine Iff.trans ?_ (e.surjective.forall (p := fun j =>
      Trace U (edge j) (node (ports B j false)) (node (ports B j true)))).symm
    apply forall_congr'
    intro i
    change Trace U (fun t => edge (e i) (turn (b i) t))
      (node (v (ports A i false))) (node (v (ports A i true))) ↔ _
    rw [(hb i).1,(hb i).2]
    cases b i
    · exact Iff.rfl
    · exact reverseTrace U (edge (e i)) _ _
  exact ⟨(isHomeomorph_iff_isQuotientMap_injective.mpr ⟨quotient,back.injective⟩).homeomorph f⟩

private abbrev fork := entry 4 ⟨2,by decide⟩
private abbrev long := entry 5 ⟨3,by decide⟩
private abbrev branched := entry 5 ⟨4,by decide⟩

private def edges : Fin 5 ≃ Option (Fin 4) :=
  Equiv.ofBijective ![some 0,some 1,some 2,some 3,none]
    (by unfold Bijective Injective Surjective; decide)

private lemma longArm : Nonempty (long.Point ≃ₜ fork.Point) := by
  let v : Fin 6 ≃ Option (Fin 5) := Equiv.ofBijective
    ![some 0,some 1,some 2,some 3,none,some 4] (by unfold Bijective Injective Surjective; decide)
  obtain ⟨h,_⟩ := remove (A := fork) (B := long) (show Fin 4 from 3) v edges (by unfold v edges; decide +kernel)
  exact ⟨h⟩

private lemma twoArms : Nonempty (branched.Point ≃ₜ fork.Point) := by
  let v : Fin 6 ≃ Option (Fin 5) := Equiv.ofBijective
    ![some 0,some 1,none,some 3,some 4,some 2] (by unfold Bijective Injective Surjective; decide)
  obtain ⟨h,_⟩ := remove (A := fork) (B := branched) (show Fin 4 from 1) v edges (by unfold v edges; decide +kernel)
  exact ⟨h⟩

end TreeMarks

open TreeMarks

theorem table_5_1_counterexample :
    ∃ i j : Index 5, i ≠ j ∧ ¬ Isomorphic (entry 5 i) (entry 5 j) ∧
      Nonempty ((entry 5 i).Point ≃ₜ (entry 5 j).Point) := by
  obtain ⟨a⟩ := longArm
  obtain ⟨b⟩ := twoArms
  let i : Index 5 := ⟨3,by decide⟩
  let j : Index 5 := ⟨4,by decide⟩
  have ne : i ≠ j := by unfold i j; decide
  have hj := exercise_5_2.2.1 5 j
  obtain ⟨_,_,unique⟩ := exercise_5_2.2.2 5 (entry 5 j) hj.2 hj.1
  have self : Isomorphic (entry 5 j) (entry 5 j) :=
    ⟨Equiv.refl _,Equiv.refl _,fun _ => Or.inl ⟨rfl,rfl⟩⟩
  exact ⟨i,j,ne,fun iso => ne ((unique i iso).trans (unique j self).symm),⟨a.trans b.symm⟩⟩
abbrev DifferentTreesWithHomeomorphicRealizations := table_5_1_counterexample

-- An extra tree outside the displayed row cannot restore the count:
-- every family of six pairwise different spaces would exhaust the row.
theorem table_5_1_bound (T : Fin 6 → Drawing) (trees : ∀ k, Tree (T k))
    (order : ∀ k, (T k).vertices = 6) :
    ∃ k l, k ≠ l ∧ Nonempty ((T k).Point ≃ₜ (T l).Point) := by
  have reps (k : Fin 6) : ∃ i : Index 5, Isomorphic (entry 5 i) (T k) :=
    (exercise_5_2.2.2 5 _ (trees k) (order k)).exists
  choose r hr using reps
  let h (k : Fin 6) : (entry 5 (r k)).Point ≃ₜ (T k).Point := Classical.choice (realize (hr k))
  by_contra none
  have inj : Injective r := by
    intro k l eq
    by_contra ne
    have other : Nonempty ((entry 5 (r k)).Point ≃ₜ (T l).Point) := by
      rw [eq]; exact ⟨h l⟩
    obtain ⟨g⟩ := other
    exact none ⟨k,l,ne,⟨(h k).symm.trans g⟩⟩
  have onto : Surjective r := Finite.surjective_of_injective (f := (show Fin 6 → Fin 6 from r)) inj
  obtain ⟨i,j,ne,_,⟨same⟩⟩ := table_5_1_counterexample
  obtain ⟨k,rfl⟩ := onto i
  obtain ⟨l,rfl⟩ := onto j
  exact none ⟨k,l,fun eq => ne (congrArg r eq),⟨((h k).symm.trans same).trans (h l)⟩⟩
abbrev SixTreesCannotAllBeTopologicallyDistinct := table_5_1_bound

end Kinsey.TopologyOfSurfaces.Chapter05
