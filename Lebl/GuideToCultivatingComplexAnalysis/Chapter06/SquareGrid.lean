import Mathlib.Topology.MetricSpace.Thickening
import Lebl.GuideToCultivatingComplexAnalysis.Chapter06.Collars
import Lebl.GuideToCultivatingComplexAnalysis.Chapter04.Primitives

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter06
open Set Metric Filter Complex Chapter01 Chapter02 Chapter03 Chapter04
open scoped Topology Real Classical

namespace Grid
variable {V U K : Set ℂ}

def chain (L : List (Track V)) : Chain V := L.map fun t => (1,t)
def changeAlong (h : ℂ → ℝ) (t : Track V) := h (t.curve t.stop) - h (t.curve t.start)
def Balanced (L : List (Track V)) := ∀ h, (L.map (changeAlong h)).sum = 0

lemma next {t : Track V} {L : List (Track V)} (balanced : Balanced (t::L)) (openEnd : ¬ t.closed) :
    ∃ u ∈ L, u.curve u.start = t.curve t.stop := by
  by_contra! missing
  let h : ℂ → ℝ := fun z => if z = t.curve t.stop then 1 else 0
  have nonneg : 0 ≤ (L.map (changeAlong h)).sum := by
    apply List.sum_nonneg
    intro a ha
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ha
    simp [changeAlong,h,missing u hu]
    split <;> norm_num
  have zero := balanced h
  rw [List.map_cons,List.sum_cons,
    show changeAlong h t = 1 by simp [changeAlong,h,show t.curve t.start ≠ t.curve t.stop from openEnd]] at zero
  linarith

/-- Pair incoming and outgoing sides. Joining the two tracks preserves every
line integral on the ambient set, including at a vertex of valence four. -/
lemma cycleOfBalanced (L : List (Track V)) (balanced : Balanced L) : Cycle (chain L) := by
  induction L using (measure (fun s : List (Track V) => s.length)).wf.induction with
  | h L ih =>
    cases L with
    | nil => exact ⟨[],fun _ _ => rfl,by simp⟩
    | cons t tail =>
      by_cases closed : t.closed
      · have rest : Balanced tail := by
          intro h
          have eq := balanced h
          simpa [changeAlong,show t.curve t.start = t.curve t.stop from closed] using eq
        obtain ⟨B,same,loops⟩ := ih tail (show tail.length < (t::tail).length by simp) rest
        refine ⟨(1,t)::B,?_,?_⟩
        · intro f c
          change ((1:ℤ):ℂ) * t.run f + Along (chain tail) f = _
          rw [same f c]
          rfl
        intro w hw
        rcases List.mem_cons.mp hw with rfl|other
        · exact closed
        exact loops _ other
      obtain ⟨u,hu,connect⟩ := next balanced closed
      let rest := tail.erase u
      have perm : tail.Perm (u::rest) := List.perm_cons_erase hu
      have first : Linked V (t.curve t.start) (t.curve t.stop) [(1,t)] := .single t
      have second : Linked V (t.curve t.stop) (u.curve u.stop) [(1,u)] := by
        rw [← connect]; exact .single u
      obtain ⟨q,left,right,joined⟩ := p059_l45 (first.append second)
      have short : (q::rest).length < (t::tail).length := by
        have len := perm.length_eq
        simp only [List.length_cons] at *
        omega
      have remain : Balanced (q::rest) := by
        intro h
        have eq := balanced h
        rw [List.map_cons,List.sum_cons,(perm.map _).sum_eq,List.map_cons,List.sum_cons] at eq
        rw [List.map_cons,List.sum_cons]
        simp only [changeAlong,left,right,connect] at eq ⊢
        linarith
      obtain ⟨B,same,loops⟩ := ih _ short remain
      refine ⟨B,?_,loops⟩
      intro f c
      have join := joined f c
      simp [Along,p058_l90] at join
      rw [← same f c]
      have eq : Along (chain tail) f = Along (chain (u::rest)) f :=
        ((perm.map (fun t => ((1:ℤ),t))).map (fun w : ℤ × Track V => (w.1:ℂ) * w.2.run f)).sum_eq
      change ((1:ℤ):ℂ) * t.run f + Along (chain tail) f = _
      rw [eq]
      simp [Along,p058_l90,chain,← join,add_assoc]

lemma cutFree {a b : ℂ} (p : ℂ) (distinct : a ≠ b)
    (away : ∀ t ∈ Icc (0:ℝ) 1, Edge a b t - p ∈ slitPlane) :
    side a b (poleAt p) = log (b-p) - log (a-p) := by
  let S := {z : ℂ | z-p ∈ slitPlane}
  have primitive : Primitive (fun z => log (z-p)) (poleAt p) S := by
    intro z hz
    simpa [poleAt] using! (hasDerivAt_log hz).comp z ((hasDerivAt_id' z).sub_const p)
  have cont : ContinuousOn (poleAt p) S := by
    intro z hz
    exact ((continuousAt_id.sub continuousAt_const).inv₀ (slitPlane_ne_zero hz)).continuousWithinAt
  simpa [side,Edge,definition_3_1_12] using theorem_3_2_3 (p060_l03 distinct)
    (show MapsTo (Edge a b) (Icc 0 1) S from away) cont primitive

lemma otherCut {a b : ℂ} (p : ℂ) (distinct : a ≠ b)
    (away : ∀ t ∈ Icc (0:ℝ) 1, p - Edge a b t ∈ slitPlane) :
    side a b (poleAt p) = log (p-b) - log (p-a) := by
  let S := {z : ℂ | p-z ∈ slitPlane}
  have primitive : Primitive (fun z => log (p-z)) (poleAt p) S := by
    intro z hz
    have h := (hasDerivAt_log hz).comp z ((hasDerivAt_id' z).const_sub p)
    apply h.congr_deriv
    unfold poleAt
    rw [← neg_sub z p,inv_neg]
    ring
  have cont : ContinuousOn (poleAt p) S := by
    intro z hz
    have ne : z-p ≠ 0 := sub_ne_zero.mpr (sub_ne_zero.mp (slitPlane_ne_zero hz)).symm
    exact ((continuousAt_id.sub continuousAt_const).inv₀ ne).continuousWithinAt
  simpa [side,Edge,definition_3_1_12] using theorem_3_2_3 (p060_l03 distinct)
    (show MapsTo (Edge a b) (Icc 0 1) S from away) cont primitive

lemma logDown {z p : ℂ} (h : z.im < p.im) :
    log (p-z) = log (z-p) + π*I := by
  rw [← neg_sub z p,Complex.log,Complex.log,norm_neg,
    arg_neg_eq_arg_add_pi_of_im_neg (by simpa using sub_neg.mpr h),ofReal_add]
  ring

lemma logUp {z p : ℂ} (h : p.im < z.im) :
    log (p-z) = log (z-p) - π*I := by
  rw [← neg_sub z p,Complex.log,Complex.log,norm_neg,
    arg_neg_eq_arg_sub_pi_of_im_pos (by simpa using sub_pos.mpr h),ofReal_sub]
  ring

def pt (x y : ℝ) : ℂ := ⟨x,y⟩

lemma horizontal {x u y : ℝ} (p : ℂ) (lt : x < u) (off : p.im ≠ y) :
    side (pt x y) (pt u y) (poleAt p) = log (pt u y-p) - log (pt x y-p) := by
  apply cutFree p (fun e => lt.ne (congrArg re e))
  intro t _
  apply mem_slitPlane_iff.mpr
  right
  simp [Edge,definition_3_1_12,pt]
  intro same
  apply off
  linarith

/-- On a vertical segment left of the pole, switch the branch cut.
The two endpoint arguments acquire opposite shifts exactly when the
segment crosses the leftward ray from the pole. -/
lemma vertical {x y v : ℝ} (p : ℂ) (lt : y < v) (off : p.re ≠ x)
    (bottom : p.im ≠ y) (top : p.im ≠ v) :
    side (pt x y) (pt x v) (poleAt p) = log (pt x v-p) - log (pt x y-p) -
      if x < p.re ∧ y < p.im ∧ p.im < v then τ else 0 := by
  have distinct : pt x y ≠ pt x v := fun e => lt.ne (congrArg im e)
  rcases lt_or_gt_of_ne off with left|right
  · rw [if_neg (by exact fun h => left.not_gt h.1),sub_zero]
    apply cutFree p distinct
    intro t _
    apply mem_slitPlane_iff.mpr
    left
    simp [Edge,definition_3_1_12,pt]
    linarith
  rw [otherCut p distinct (by
    intro t _
    apply mem_slitPlane_iff.mpr
    left
    simp [Edge,definition_3_1_12,pt]
    linarith)]
  rcases lt_or_gt_of_ne bottom with below|above
  · rw [if_neg (fun h => below.not_gt h.2.1),logUp (z := pt x v) (below.trans lt),
      logUp (z := pt x y) below]
    ring
  rcases lt_or_gt_of_ne top with inside|higher
  · rw [if_pos ⟨right,above,inside⟩,logUp (z := pt x v) inside,logDown (z := pt x y) above]
    unfold τ; ring
  rw [if_neg (fun h => higher.not_gt h.2.2),logDown (z := pt x v) higher,logDown (z := pt x y) above]
  ring

abbrev Cell := ℤ × ℤ
def nextX (c : Cell) : Cell := (c.1+1,c.2)
def nextY (c : Cell) : Cell := (c.1,c.2+1)
def prevX (c : Cell) : Cell := (c.1-1,c.2)
def prevY (c : Cell) : Cell := (c.1,c.2-1)
def level (r : ℝ) (i : ℤ) := (i:ℝ)*r
def corner (r : ℝ) (c : Cell) := pt (level r c.1) (level r c.2)
def box (r : ℝ) (c : Cell) :=
  {z : ℂ | z.re ∈ Icc (level r c.1) (level r (c.1+1)) ∧
    z.im ∈ Icc (level r c.2) (level r (c.2+1))}
def clear (r : ℝ) (z : ℂ) := ∀ i : ℤ, z.re ≠ level r i ∧ z.im ≠ level r i

def edges (r : ℝ) (c : Cell) (F : ℂ → ℂ → ℂ) :=
  F (corner r c) (corner r (nextX c)) + F (corner r (nextX c)) (corner r (nextY (nextX c))) -
  F (corner r (nextY c)) (corner r (nextX (nextY c))) - F (corner r c) (corner r (nextY c))

lemma step {r : ℝ} (pos : 0 < r) (i : ℤ) : level r i < level r (i+1) := by
  simp [level,add_mul,pos]

lemma square {r : ℝ} (pos : 0 < r) (c : Cell) (z : ℂ) (off : clear r z) :
    edges r c (fun a b => side a b (poleAt z)) = if z ∈ box r c then τ else 0 := by
  have x := step pos c.1
  have y := step pos c.2
  have l := (off c.1).1
  have m := (off (c.1+1)).1
  have b := (off c.2).2
  have t := (off (c.2+1)).2
  simp only [edges,corner,nextX,nextY,horizontal z x b,horizontal z x t,
    vertical z y l b t,vertical z y m b t,box,mem_setOf_eq,mem_Icc]
  split_ifs <;> first | ring1 | exfalso; grind

abbrev Segment := ℂ × ℂ

def exposed (S : Finset Cell) (neighbor : Cell) (a b : ℂ) : List Segment :=
  if neighbor ∈ S then [] else [(a,b)]
def boundary (r : ℝ) (S : Finset Cell) (c : Cell) :=
  exposed S (prevY c) (corner r c) (corner r (nextX c)) ++
  exposed S (nextX c) (corner r (nextX c)) (corner r (nextY (nextX c))) ++
  exposed S (nextY c) (corner r (nextX (nextY c))) (corner r (nextY c)) ++
  exposed S (prevX c) (corner r (nextY c)) (corner r c)
def fence (r : ℝ) (S : Finset Cell) := S.toList.flatMap (boundary r S)

lemma internal (S : Finset Cell) (up down : Cell → Cell)
    (l : Function.LeftInverse down up) (h : Function.RightInverse down up)
    (F : Cell → ℂ) :
    (∑ c ∈ S, if up c ∈ S then F (up c) else 0) =
      ∑ c ∈ S, if down c ∈ S then F c else 0 := by
  rw [← Finset.sum_filter,← Finset.sum_filter]
  apply Finset.sum_bij (fun c _ => up c)
  · intro c hc
    obtain ⟨a,b⟩ := Finset.mem_filter.mp hc
    exact Finset.mem_filter.mpr ⟨b,by rwa [l c]⟩
  · exact fun _ _ _ _ e => l.injective e
  · intro c hc
    obtain ⟨a,b⟩ := Finset.mem_filter.mp hc
    exact ⟨down c,Finset.mem_filter.mpr ⟨b,by rwa [h c]⟩,h c⟩
  exact fun _ _ => rfl

/-- The two orientations of each internal edge sum to zero. -/
lemma cancellation (r : ℝ) (S : Finset Cell) (F : ℂ → ℂ → ℂ)
    (reverse : ∀ a b, F a b = - F b a) :
    ((fence r S).map fun e => F e.1 e.2).sum = ∑ c ∈ S, edges r c F := by
  let H := fun c => F (corner r c) (corner r (nextX c))
  let V := fun c => F (corner r c) (corner r (nextY c))
  have vert := internal S nextX prevX (by intro c; simp [nextX,prevX])
    (by intro c; simp [nextX,prevX]) V
  have horiz := internal S nextY prevY (by intro c; simp [nextY,prevY])
    (by intro c; simp [nextY,prevY]) H
  have onSide (c : Cell) (a b : ℂ) :
      ((exposed S c a b).map fun e => F e.1 e.2).sum = F a b - if c ∈ S then F a b else 0 := by
    unfold exposed; split <;> simp
  have each (c : Cell) :
      ((boundary r S c).map fun e => F e.1 e.2).sum =
        edges r c F + (if nextY c ∈ S then H (nextY c) else 0) -
        (if prevY c ∈ S then H c else 0) - (if nextX c ∈ S then V (nextX c) else 0) +
        (if prevX c ∈ S then V c else 0) := by
    simp only [boundary,List.map_append,List.sum_append,onSide,edges,H,V]
    rw [reverse (corner r (nextX (nextY c))) (corner r (nextY c)),
        reverse (corner r (nextY c)) (corner r c)]
    split_ifs <;> ring
  unfold fence
  have flat (L : List Cell) :
      ((L.flatMap (boundary r S)).map fun e => F e.1 e.2).sum =
        (L.map fun c => ((boundary r S c).map fun e => F e.1 e.2).sum).sum := by
    induction L with
    | nil => rfl
    | cons c L ih => simp only [List.flatMap_cons,List.map_append,List.sum_append,ih,
        List.map_cons,List.sum_cons]
  rw [flat]
  simp only [each]
  rw [← List.sum_toFinset _ S.nodup_toList,Finset.toList_toFinset]
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,vert,horiz]
  abel

variable {r : ℝ} {S : Finset Cell}
def Chosen (r : ℝ) (K : Set ℂ) (S : Finset Cell) :=
  ∀ c, c ∈ S ↔ ∃ z ∈ K, z ∈ box r c

lemma rangeBound (pos : 0 < r) {x R : ℝ} (h : |x| ≤ R) {i : ℤ}
    (mem : x ∈ Icc (level r i) (level r (i+1))) :
    i ∈ Icc (⌊-R/r⌋-1) ⌈R/r⌉ := by
  obtain ⟨lo,hi⟩ := abs_le.mp h
  have left := (le_div_iff₀ pos).mp (Int.floor_le (-R/r))
  have right := (div_le_iff₀ pos).mp (Int.le_ceil (R/r))
  constructor
  · have upper := mem.2
    unfold level at upper
    have bound : (⌊-R/r⌋:ℝ) ≤ ((i+1:ℤ):ℝ) :=
      le_of_mul_le_mul_right (left.trans (lo.trans upper)) pos
    have : ⌊-R/r⌋ ≤ i+1 := by exact_mod_cast bound
    omega
  exact_mod_cast (show (i : ℝ) ≤ (⌈R/r⌉:ℝ) from
    le_of_mul_le_mul_right (mem.1.trans (hi.trans right)) pos)

lemma selectCells (pos : 0 < r) (compact : IsCompact K) : ∃ S, Chosen r K S := by
  obtain ⟨R,size⟩ := isBounded_iff_forall_norm_le.mp compact.isBounded
  let J := Icc (⌊-R/r⌋-1) ⌈R/r⌉
  let B := {c | ∃ z ∈ K, z ∈ box r c}
  have within : B ⊆ J ×ˢ J := by
    rintro c ⟨z,hz,x,y⟩
    exact ⟨rangeBound pos ((abs_re_le_norm z).trans (size z hz)) x,
      rangeBound pos ((abs_im_le_norm z).trans (size z hz)) y⟩
  have finite : B.Finite := ((finite_Icc _ _).prod (finite_Icc _ _)).subset within
  exact ⟨finite.toFinset,fun c => finite.mem_toFinset⟩

lemma diameter {c : Cell} {z w : ℂ} (a : z ∈ box r c) (b : w ∈ box r c) :
    dist z w ≤ 2*r := by
  have length {i : ℤ} {x y : ℝ} (h : x ∈ Icc (level r i) (level r (i+1)))
      (k : y ∈ Icc (level r i) (level r (i+1))) : |x-y| ≤ r := by
    simp only [mem_Icc,level,Int.cast_add,Int.cast_one] at h k
    rw [abs_le]; constructor <;> linarith
  rw [dist_eq_norm,two_mul]
  apply (norm_le_abs_re_add_abs_im _).trans
  rw [sub_re,sub_im]
  exact add_le_add (length a.1 b.1) (length a.2 b.2)

lemma convexBox (r : ℝ) (c : Cell) : Convex ℝ (box r c) :=
  ((convex_Icc _ _).linear_preimage reLm).inter ((convex_Icc _ _).linear_preimage imLm)

lemma pair {c d : Cell} {a b : ℂ} (chosen : Chosen r K S)
    (contained : ∀ c ∈ S, box r c ⊆ U) (member : c ∈ S)
    (left : a ∈ box r c ∧ a ∈ box r d) (right : b ∈ box r c ∧ b ∈ box r d)
    (unselected : d ∉ S) : MapsTo (Edge a b) (Icc 0 1) (U \ K) := by
  intro t ht
  have first := (convexBox _ _).segment_subset left.1 right.1 (edgeMem ht)
  have last := (convexBox _ _).segment_subset left.2 right.2 (edgeMem ht)
  exact ⟨contained _ member first,fun hit => unselected ((chosen _).mpr ⟨_,hit,last⟩)⟩

lemma unitEdge (pos : 0 < r) (chosen : Chosen r K S)
    (contained : ∀ c ∈ S, box r c ⊆ U) (e : Segment) (he : e ∈ fence r S) :
    e.1 ≠ e.2 ∧ MapsTo (Edge e.1 e.2) (Icc 0 1) (U \ K) := by
  obtain ⟨c,hc,he⟩ := List.mem_flatMap.mp he
  rw [Finset.mem_toList] at hc
  have showSide {a b : ℂ} {d : Cell} (h : e ∈ exposed S d a b) :
      d ∉ S ∧ e = (a,b) := by
    unfold exposed at h; split at h <;> simp_all only [List.not_mem_nil,List.mem_singleton,not_false_eq_true,true_and]
  simp only [boundary,List.mem_append] at he
  rcases he with ((bottom|right)|top)|left
  · obtain ⟨missing,rfl⟩ := showSide bottom
    refine ⟨fun h => (step pos c.1).ne (congrArg re h),pair chosen contained hc ?_ ?_ missing⟩ <;>
      simp only [box,corner,nextX,prevY,pt,mem_setOf_eq,mem_Icc,level,
        Int.cast_add,Int.cast_one,Int.cast_sub] <;> (repeat' constructor) <;> linarith
  · obtain ⟨missing,rfl⟩ := showSide right
    refine ⟨fun h => (step pos c.2).ne (congrArg im h),pair chosen contained hc ?_ ?_ missing⟩ <;>
      simp only [box,corner,nextX,nextY,pt,mem_setOf_eq,mem_Icc,level,
        Int.cast_add,Int.cast_one] <;> (repeat' constructor) <;> linarith
  · obtain ⟨missing,rfl⟩ := showSide top
    refine ⟨fun h => (step pos c.1).ne' (congrArg re h),pair chosen contained hc ?_ ?_ missing⟩ <;>
      simp only [box,corner,nextX,nextY,pt,mem_setOf_eq,mem_Icc,level,
        Int.cast_add,Int.cast_one] <;> (repeat' constructor) <;> linarith
  · obtain ⟨missing,rfl⟩ := showSide left
    refine ⟨fun h => (step pos c.2).ne' (congrArg im h),pair chosen contained hc ?_ ?_ missing⟩ <;>
      simp only [box,corner,nextY,prevX,pt,mem_setOf_eq,mem_Icc,level,
        Int.cast_add,Int.cast_one,Int.cast_sub] <;> (repeat' constructor) <;> linarith

lemma realize (L : List Segment) (safe : ∀ e ∈ L, e.1 ≠ e.2 ∧ MapsTo (Edge e.1 e.2) (Icc 0 1) (U \ K))
    (ambient : U \ K ⊆ V) :
    ∃ P : List (Track V), trace (chain P) ⊆ U \ K ∧
      (∀ h, (P.map (changeAlong h)).sum = (L.map fun e => h e.2 - h e.1).sum) ∧
      ∀ f, Along (chain P) f = (L.map fun e => side e.1 e.2 f).sum := by
  induction L with
  | nil => exact ⟨[],by simp [chain,trace],fun _ => rfl,fun _ => rfl⟩
  | cons e L ih =>
    obtain ⟨ne,inside⟩ := safe e List.mem_cons_self
    obtain ⟨P,subset,ends,lines⟩ := ih fun w hw => safe w (List.mem_cons_of_mem e hw)
    let t : Track V := ⟨0,1,Edge e.1 e.2,p060_l03 ne,fun _ hz => ambient (inside hz)⟩
    refine ⟨t::P,?_,?_,?_⟩
    · intro z hz
      obtain ⟨w,hw,hit⟩ := mem_iUnion₂.mp hz
      change w ∈ (1,t)::chain P at hw
      rcases List.mem_cons.mp hw with rfl|old
      · exact inside.image_subset hit
      exact subset (mem_iUnion₂.mpr ⟨_,old,hit⟩)
    · intro h
      rw [List.map_cons,List.sum_cons,ends]
      simp [changeAlong,t,Edge,definition_3_1_12]
    intro f
    change ((1:ℤ):ℂ)*t.run f + Along (chain P) f = _
    rw [lines]; simp [t,Track.run,side]

lemma balances (r : ℝ) (S : Finset Cell) (h : ℂ → ℝ) :
    ((fence r S).map fun e => h e.2 - h e.1).sum = 0 := by
  have cancel := cancellation r S (fun a b => (↑(h b - h a) : ℂ))
    (by intro a b; push_cast; ring)
  have zero (c : Cell) : edges r c (fun a b => (↑(h b - h a) : ℂ)) = 0 := by
    simp only [edges,nextX,nextY,ofReal_sub]; abel
  simp only [zero,Finset.sum_const_zero] at cancel
  apply ofReal_injective
  change ofRealHom ((fence r S).map fun e => h e.2 - h e.1).sum = (0 : ℂ)
  rw [map_list_sum,List.map_map]
  exact cancel

lemma asCycle (pos : 0 < r) (chosen : Chosen r K S)
    (contained : ∀ c ∈ S, box r c ⊆ U) (ambient : U \ K ⊆ V) :
    ∃ A : Chain V, Cycle A ∧ trace A ⊆ U \ K ∧
      ∀ f, Along A f = ∑ c ∈ S, edges r c (fun a b => side a b f) := by
  obtain ⟨P,inside,ends,lines⟩ := realize _ (unitEdge pos chosen contained) ambient
  refine ⟨chain P,cycleOfBalanced _ ?_,inside,fun f => (lines f).trans
    (cancellation r S (fun a b => side a b f) (fun a b => p060_l04 a b))⟩
  intro h
  rw [ends]
  exact balances r S h

def coreBox (r : ℝ) (c : Cell) :=
  {z : ℂ | z.re ∈ Ioo (level r c.1) (level r (c.1+1)) ∧
    z.im ∈ Ioo (level r c.2) (level r (c.2+1))}

lemma strict {i : ℤ} {x : ℝ} (pos : 0 < r)
    (hx : x ∈ Ioo (level r i) (level r (i+1))) (j : ℤ) :
    x ≠ level r j ∧ (x ∈ Icc (level r j) (level r (j+1)) ↔ j = i) := by
  have mono : StrictMono (level r) := strictMono_int_of_lt_succ (step pos)
  rcases lt_trichotomy j i with left|same|right
  · have h := lt_of_le_of_lt (mono.monotone (show j+1 ≤ i by omega)) hx.1
    exact ⟨((mono left).trans hx.1).ne',iff_of_false (fun k => h.not_ge k.2) left.ne⟩
  · subst j
    exact ⟨hx.1.ne',iff_of_true (Ioo_subset_Icc_self hx) rfl⟩
  have h := hx.2.trans_le (mono.monotone (show i+1 ≤ j by omega))
  exact ⟨h.ne,iff_of_false (fun k => h.not_ge k.1) right.ne'⟩

lemma indexInside (pos : 0 < r) {A : Chain V}
    (sum : ∀ f, Along A f = ∑ c ∈ S, edges r c (fun a b => side a b f))
    {z : ℂ} {c : Cell} (hz : z ∈ coreBox r c) :
    Winding A z = if c ∈ S then 1 else 0 := by
  have x := strict pos hz.1
  have y := strict pos hz.2
  have off : clear r z := fun i => ⟨(x i).1,(y i).1⟩
  have only (d : Cell) : z ∈ box r d ↔ d = c :=
    ((x d.1).2.and (y d.2).2).trans Prod.ext_iff.symm
  rw [Winding,definition_4_1_1,sum]
  simp only [square pos _ z off,only,Finset.sum_ite_eq']
  split
  · exact inv_mul_cancel₀ tau_ne
  exact mul_zero _

lemma boxAt (pos : 0 < r) (z : ℂ) : ∃ c, z ∈ box r c := by
  have mem (x : ℝ) : x ∈ Icc (level r ⌊x/r⌋) (level r (⌊x/r⌋+1)) := by
    refine ⟨(le_div_iff₀ pos).mp (Int.floor_le _),?_⟩
    simpa [level] using ((div_lt_iff₀ pos).mp (Int.lt_floor_add_one (x/r))).le
  exact ⟨(⌊z.re/r⌋,⌊z.im/r⌋),mem _,mem _⟩

lemma approach {z : ℂ} {c : Cell} (pos : 0 < r) (hz : z ∈ box r c) :
    z ∈ closure (coreBox r c) := by
  let pack : ℝ × ℝ → ℂ := fun p => pt p.1 p.2
  have cont : Continuous pack := by
    have eq : pack = fun p => (↑p.1:ℂ) + p.2*I := by
      funext p; exact (re_add_im (pack p)).symm
    rw [eq]; fun_prop
  let J (i : ℤ) := Ioo (level r i) (level r (i+1))
  have maps : MapsTo pack (J c.1 ×ˢ J c.2) (coreBox r c) := fun _ h => h
  have near := maps.closure cont
  unfold J at near
  rw [closure_prod_eq,closure_Ioo (step pos _).ne,closure_Ioo (step pos _).ne] at near
  exact near (x := (z.re,z.im)) hz

/-- Approach points on deleted edges or grid vertices through the interior
of any incident cell. The surviving trace is closed, so the index is locally
constant at each of the points at which it is required. -/
lemma indexClosed (pos : 0 < r) {A : Chain V} (cycle : Cycle A)
    (sum : ∀ f, Along A f = ∑ c ∈ S, edges r c (fun a b => side a b f))
    {z : ℂ} (away : z ∉ trace A) {c : Cell} (hz : z ∈ box r c) :
    Winding A z = if c ∈ S then 1 else 0 := by
  have near := connectedComponentIn_mem_nhds ((traceCompact A).isClosed.isOpen_compl.mem_nhds
    (show z ∈ (trace A)ᶜ from away))
  obtain ⟨w,hw,inside⟩ := mem_closure_iff_nhds.mp (approach pos hz) _ near
  exact ((proposition_4_1_3 cycle away).1 _ hw).symm.trans (indexInside pos sum inside)

end Grid
open Grid

/-- 160:44–46. The alternative square-grid proof of Lemma 6.3.7. -/
theorem p160_l44 {U K V : Set ℂ} (opened : IsOpen U) (compact : IsCompact K)
    (subset : K ⊆ U) (ambient : U \ K ⊆ V) : surrounds U K V := by
  obtain ⟨δ,positive,thick⟩ := compact.exists_cthickening_subset_open opened subset
  let r := δ/2
  have pos : 0 < r := half_pos positive
  obtain ⟨S,chosen⟩ := selectCells pos compact
  have contained (c) (hc : c ∈ S) : box r c ⊆ U := by
    obtain ⟨w,hw,cell⟩ := (chosen c).mp hc
    intro z hz
    apply thick
    exact mem_cthickening_of_dist_le _ _ _ _ hw
      ((diameter hz cell).trans_eq (show 2*r = δ by unfold r; ring))
  obtain ⟨A,cycle,traceInside,sum⟩ := asCycle pos chosen contained ambient
  refine ⟨A,⟨cycle,?_⟩,traceInside,?_,?_⟩
  · intro z off
    obtain ⟨c,hc⟩ := boxAt pos z
    rw [indexClosed pos cycle sum off hc]
    split <;> simp
  · intro z outside
    obtain ⟨c,hc⟩ := boxAt pos z
    have off : z ∉ trace A := fun h => outside (traceInside h).1
    rw [indexClosed pos cycle sum off hc,if_neg (fun member => outside (contained c member hc))]
  intro z hz
  obtain ⟨c,hc⟩ := boxAt pos z
  have off : z ∉ trace A := fun h => (traceInside h).2 hz
  exact ⟨off,(indexClosed pos cycle sum off hc).trans (if_pos ((chosen c).mpr ⟨z,hz,hc⟩))⟩

abbrev SquareGridSurroundingCycle := @p160_l44

end Lebl.GuideToCultivatingComplexAnalysis.Chapter06
