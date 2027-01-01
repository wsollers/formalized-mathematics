import Kinsey.TopologyOfSurfaces.Chapter04.Arcs
import Kinsey.TopologyOfSurfaces.Chapter04.Polygons

namespace Kinsey.TopologyOfSurfaces.Chapter04.Words
open Chapter03 Set Topology Function Metric
noncomputable section

private abbrev D := Chapter01.Disc
private abbrev I := unitInterval

abbrev Word := List Mark

def toward (b : Bool) (t : I) : I := if b then t else unitInterval.symm t

lemma toward_true (t : I) : toward true t = t := rfl
lemma toward_false (t : I) : toward false t = unitInterval.symm t := rfl
lemma toward_twice (b : Bool) (t : I) : toward b (toward b t) = t := by
  cases b
  · exact unitInterval.symm_symm t
  · rfl

/-- The rim point `z` of a polygon reading `w` lies at parameter `t` of an edge labelled `c`. -/
def Marks (w : Word) (z : D) (c : ℕ) (t : I) : Prop :=
  ∃ i b, w[i]? = some ⟨c,b⟩ ∧ z = side w.length i (toward b t)

/-- Sides with the same label are glued with their arrows in agreement. -/
def pairing (W : List Word) (x y : Fin W.length × D) : Prop :=
  ∃ c t, Marks (W.get x.1) x.2 c t ∧ Marks (W.get y.1) y.2 c t

/-- The space pasted from polygons whose sides are labelled by the words in the list. -/
abbrev Pasted (W : List Word) := Quot (pairing W)
abbrev Same (W V : List Word) := Nonempty (Pasted W ≃ₜ Pasted V)

def tile (W : List Word) (j : Fin W.length) : C(D,Pasted W) :=
  ⟨fun z => Quot.mk _ (j,z),continuous_quot_mk.comp (by fun_prop)⟩

lemma tile_cover (W : List Word) (x : Pasted W) : ∃ j z, tile W j z = x := by
  obtain ⟨⟨j,z⟩,rfl⟩ := Quot.exists_rep x
  exact ⟨j,z,rfl⟩

instance (w : Word) (R : List Word) : Nonempty (Pasted (w :: R)) :=
  ⟨tile (w :: R) 0 (Chapter01.rim 1)⟩

variable {Z : Type*} [TopologicalSpace Z]

/-- A map of the polygon whose values on the rim depend only on the labelled edges. -/
def Reads (w : Word) (g : D → Z) (e : ℕ → I → Z) : Prop :=
  ∀ z c t, Marks w z c t → g z = e c t

omit [TopologicalSpace Z] in
lemma reads_of {w : Word} {g : D → Z} {e : ℕ → I → Z}
    (h : ∀ i c b, w[i]? = some ⟨c,b⟩ → ∀ t, g (side w.length i t) = e c (toward b t)) :
    Reads w g e := by
  rintro z c t ⟨i,b,hi,rfl⟩
  rw [h i c b hi,toward_twice]

omit [TopologicalSpace Z] in
lemma Reads.at {w : Word} {g : D → Z} {e : ℕ → I → Z} (h : Reads w g e)
    {i c b} (hi : w[i]? = some ⟨c,b⟩) (t : I) :
    g (side w.length i t) = e c (toward b t) :=
  h _ _ _ ⟨i,b,hi,by rw [toward_twice]⟩

def paste (W : List Word) (g : ∀ _ : Fin W.length, C(D,Z)) (e : ℕ → I → Z)
    (h : ∀ j, Reads (W.get j) (g j) e) : C(Pasted W,Z) :=
  ⟨Quot.lift (fun x => g x.1 x.2) (by
    rintro x y ⟨c,t,hx,hy⟩
    exact (h _ _ _ _ hx).trans (h _ _ _ _ hy).symm),
   continuous_quot_lift _ (continuous_prod_of_discrete_left.mpr fun j => (g j).continuous)⟩

lemma paste_tile (W : List Word) (g : ∀ _ : Fin W.length, C(D,Z)) (e : ℕ → I → Z)
    (h : ∀ j, Reads (W.get j) (g j) e) (j : Fin W.length) (z : D) :
    paste W g e h (tile W j z) = g j z := rfl

open Classical in
def edge (W : List Word) [Nonempty (Pasted W)] (c : ℕ) (t : I) : Pasted W :=
  if h : ∃ x : Fin W.length × D, Marks (W.get x.1) x.2 c t then Quot.mk _ h.choose
  else Classical.arbitrary _

lemma tile_reads (W : List Word) [Nonempty (Pasted W)] (j : Fin W.length) :
    Reads (W.get j) (tile W j) (edge W) := by
  intro z c t h
  have ex : ∃ x : Fin W.length × D, Marks (W.get x.1) x.2 c t := ⟨(j,z),h⟩
  rw [edge,dif_pos ex]
  exact Quot.sound ⟨c,t,h,ex.choose_spec⟩

lemma same_of {W V : List Word} (f : C(Pasted W,Pasted V)) (g : C(Pasted V,Pasted W))
    (h : ∀ j z, g (f (tile W j z)) = tile W j z)
    (k : ∀ j z, f (g (tile V j z)) = tile V j z) : Same W V := by
  refine ⟨⟨⟨f,g,fun x => ?_,fun x => ?_⟩,f.continuous,g.continuous⟩⟩
  · obtain ⟨j,z,rfl⟩ := tile_cover W x
    exact h j z
  · obtain ⟨j,z,rfl⟩ := tile_cover V x
    exact k j z

lemma Same.refl (W : List Word) : Same W W := ⟨.refl _⟩
lemma Same.symm {W V : List Word} (h : Same W V) : Same V W := h.map Homeomorph.symm
lemma Same.trans {W V U : List Word} (h : Same W V) (k : Same V U) : Same W U :=
  h.elim fun a => k.map fun b => a.trans b

def stack (w : Word) (R : List Word) (a : C(D,Z)) (g : ∀ _ : Fin R.length, C(D,Z))
    (e : ℕ → I → Z) (h : Reads w a e) (k : ∀ j, Reads (R.get j) (g j) e) :
    C(Pasted (w :: R),Z) :=
  paste (w :: R) (Fin.cons (α := fun _ => C(D,Z)) a g) e (Fin.cases h k)

def top (w : Word) (R : List Word) : C(D,Pasted (w :: R)) := tile (w :: R) ⟨0,Nat.succ_pos _⟩
def under (w : Word) (R : List Word) (j : Fin R.length) : C(D,Pasted (w :: R)) :=
  tile (w :: R) j.succ

lemma stack_top (w : Word) (R : List Word) (a : C(D,Z)) (g : ∀ _ : Fin R.length, C(D,Z))
    (e : ℕ → I → Z) (h : Reads w a e) (k : ∀ j, Reads (R.get j) (g j) e) (z : D) :
    stack w R a g e h k (top w R z) = a z := rfl
lemma stack_under (w : Word) (R : List Word) (a : C(D,Z)) (g : ∀ _ : Fin R.length, C(D,Z))
    (e : ℕ → I → Z) (h : Reads w a e) (k : ∀ j, Reads (R.get j) (g j) e) (j) (z : D) :
    stack w R a g e h k (under w R j z) = g j z := rfl

lemma top_reads (w : Word) (R : List Word) : Reads w (top w R) (edge (w :: R)) :=
  tile_reads (w :: R) ⟨0,Nat.succ_pos _⟩
lemma under_reads (w : Word) (R : List Word) (j : Fin R.length) :
    Reads (R.get j) (under w R j) (edge (w :: R)) := tile_reads (w :: R) j.succ

/-- Repositioning the first polygon without disturbing its labelled edges. -/
lemma turn {w v : Word} (R : List Word) (u : D ≃ₜ D)
    (h : ∀ z c t, Marks w z c t ↔ Marks v (u z) c t) : Same (w :: R) (v :: R) := by
  let f := stack w R ((top v R).comp ⟨u,u.continuous⟩) (under v R) (edge (v :: R))
    (fun z c t m => top_reads v R _ _ _ ((h z c t).mp m)) (under_reads v R)
  let g := stack v R ((top w R).comp ⟨u.symm,u.symm.continuous⟩) (under w R) (edge (w :: R))
    (fun z c t m => top_reads w R _ _ _ ((h _ c t).mpr (by
      change Marks v (u (u.symm z)) c t
      rwa [u.apply_symm_apply])))
    (under_reads w R)
  refine same_of f g ?_ ?_ <;> intro j z <;> refine Fin.cases ?_ (fun j => ?_) j
  · exact congrArg (top w R) (u.symm_apply_apply z)
  · rfl
  · exact congrArg (top v R) (u.apply_symm_apply z)
  · rfl

lemma get_append {A B : Word} {i : ℕ} {m : Mark} :
    (A ++ B)[i]? = some m ↔ A[i]? = some m ∨ ∃ j, i = A.length + j ∧ B[j]? = some m := by
  rcases lt_or_ge i A.length with h | h
  · rw [List.getElem?_append_left h]
    refine ⟨Or.inl,?_⟩
    rintro (a | ⟨j,rfl,_⟩)
    · exact a
    · omega
  · rw [List.getElem?_append_right h]
    constructor
    · exact fun a => Or.inr ⟨i-A.length,by omega,a⟩
    · rintro (a | ⟨j,rfl,a⟩)
      · obtain ⟨b,_⟩ := List.getElem?_eq_some_iff.mp a
        omega
      · rwa [Nat.add_sub_cancel_left]

lemma get_lt {A : Word} {i : ℕ} {m : Mark} (h : A[i]? = some m) : i < A.length :=
  (List.getElem?_eq_some_iff.mp h).1

lemma get_single {a m : Mark} {i : ℕ} : [a][i]? = some m ↔ i = 0 ∧ m = a := by
  cases i <;> simp [eq_comm]

/-- The label `d` does not occur in the word. -/
def Free (d : ℕ) (w : Word) : Prop := ∀ m ∈ w, m.label ≠ d

lemma Free.at {d : ℕ} {w : Word} (h : Free d w) {i c : ℕ} {b : Bool} (hi : w[i]? = some ⟨c,b⟩) : c ≠ d :=
  h _ (List.mem_of_getElem? hi)

/-- Two maps defined on the halves of a cut polygon and agreeing on the cut. -/
lemma sew {u v : C(D,D)} (ui : Injective u) (vi : Injective v)
    (cover : ∀ z, z ∈ range u ∨ z ∈ range v) (f g : C(D,Z))
    (agree : ∀ x y, u x = v y → f x = g y) :
    ∃ h : C(D,Z), (∀ x, h (u x) = f x) ∧ ∀ y, h (v y) = g y := by
  let q : C(D ⊕ D,D) := ⟨Sum.elim u v,u.continuous.sumElim v.continuous⟩
  have hq : IsQuotientMap q := IsQuotientMap.of_surjective_continuous (by
    intro z
    rcases cover z with ⟨x,rfl⟩ | ⟨x,rfl⟩
    · exact ⟨.inl x,rfl⟩
    · exact ⟨.inr x,rfl⟩) q.continuous
  let k : C(D ⊕ D,Z) := ⟨Sum.elim f g,f.continuous.sumElim g.continuous⟩
  have comp : ∀ a b, q a = q b → k a = k b := by
    rintro (a | a) (b | b) h
    · exact congrArg f (ui h)
    · exact agree a b h
    · exact (agree b a h.symm).symm
    · exact congrArg g (vi h)
  exact ⟨hq.lift k comp,fun x => DFunLike.congr_fun (hq.lift_comp k comp) (.inl x),
    fun x => DFunLike.congr_fun (hq.lift_comp k comp) (.inr x)⟩

/-- Cutting a polygon along a chord and labelling the two sides of the cut. -/
theorem cut {A B : Word} {R : List Word} {d : ℕ} (hA : A ≠ []) (hB : B ≠ [])
    (fA : Free d A) (fB : Free d B) (fR : ∀ w ∈ R, Free d w) :
    Same ((A ++ B) :: R) ((A ++ [Mark.mk d true]) :: (B ++ [Mark.mk d false]) :: R) := by
  obtain ⟨u,v,ui,vi,cover,meet,chord,us,vs⟩ :=
    halves (List.length_pos_iff.mpr hA) (List.length_pos_iff.mpr hB)
  have lA : (A ++ [Mark.mk d true]).length = A.length + 1 := by simp
  have lB : (B ++ [Mark.mk d false]).length = B.length + 1 := by simp
  have lAB : (A ++ B).length = A.length + B.length := by simp
  let V := (A ++ [Mark.mk d true]) :: (B ++ [Mark.mk d false]) :: R
  let p := top (A ++ [Mark.mk d true]) ((B ++ [Mark.mk d false]) :: R)
  let q : C(D,Pasted V) := under (A ++ [Mark.mk d true]) ((B ++ [Mark.mk d false]) :: R) ⟨0,Nat.succ_pos _⟩
  have pr : Reads (A ++ [Mark.mk d true]) p (edge V) := top_reads _ _
  have qr : Reads (B ++ [Mark.mk d false]) q (edge V) :=
    under_reads (A ++ [Mark.mk d true]) ((B ++ [Mark.mk d false]) :: R) ⟨0,Nat.succ_pos _⟩
  obtain ⟨h,hu,hv⟩ := sew ui vi cover p q (by
    intro x y e
    obtain ⟨t,rfl,rfl⟩ := meet x y e
    have a := pr.at (i := A.length) (c := d) (b := true)
      (get_append.mpr (.inr ⟨0,rfl,rfl⟩)) t
    have b := qr.at (i := B.length) (c := d) (b := false)
      (get_append.mpr (.inr ⟨0,rfl,rfl⟩)) (unitInterval.symm t)
    rw [lA] at a
    rw [lB] at b
    rw [a,b,toward_false,unitInterval.symm_symm,toward_true])
  let e (c : ℕ) (t : I) : Pasted ((A ++ B) :: R) := if c = d then
    top (A ++ B) R (u (side (A.length+1) A.length t)) else edge ((A ++ B) :: R) c t
  have tr := top_reads (A ++ B) R
  have fr : Reads (A ++ [Mark.mk d true]) ((top (A ++ B) R).comp u) e := reads_of (by
    intro i c b hi t
    rw [lA]
    rcases get_append.mp hi with hi | ⟨j,rfl,hj⟩
    · have := tr.at (get_append.mpr (.inl hi) : (A ++ B)[i]? = _) t
      rw [lAB] at this
      change top _ _ (u _) = _
      rw [us i (get_lt hi),this]
      exact (if_neg (fA.at hi)).symm
    · obtain ⟨rfl,he⟩ := get_single.mp hj
      obtain ⟨rfl,rfl⟩ := Mark.mk.inj he
      exact (if_pos rfl).symm)
  have gr : Reads (B ++ [Mark.mk d false]) ((top (A ++ B) R).comp v) e := reads_of (by
    intro i c b hi t
    rw [lB]
    rcases get_append.mp hi with hi | ⟨j,rfl,hj⟩
    · have := tr.at (get_append.mpr (.inr ⟨i,rfl,hi⟩) : (A ++ B)[A.length+i]? = _) t
      rw [lAB] at this
      change top _ _ (v _) = _
      rw [vs i (get_lt hi),this]
      exact (if_neg (fB.at hi)).symm
    · obtain ⟨rfl,he⟩ := get_single.mp hj
      obtain ⟨rfl,rfl⟩ := Mark.mk.inj he
      refine Eq.trans ?_ (if_pos rfl).symm
      change top _ _ (v _) = _
      rw [toward_false,chord,unitInterval.symm_symm]
      rfl)
  have rr (j : Fin R.length) : Reads (R.get j) (under (A ++ B) R j) e := by
    intro z c t m
    have hc : c ≠ d := by
      obtain ⟨i,b,hi,_⟩ := m
      exact Free.at (fR _ (List.get_mem R j)) hi
    exact (under_reads _ _ j z c t m).trans (if_neg hc).symm
  have hr : Reads (A ++ B) h (edge V) := reads_of (by
    intro i c b hi t
    rw [lAB]
    rcases get_append.mp hi with hi | ⟨j,rfl,hj⟩
    · rw [← us i (get_lt hi),hu,← pr.at (get_append.mpr (.inl hi)) t,lA]
    · rw [← vs j (get_lt hj),hv,← qr.at (get_append.mpr (.inl hj)) t,lB])
  let f : C(Pasted ((A ++ B) :: R),Pasted V) := stack (A ++ B) R h
    (fun j => under (A ++ [Mark.mk d true]) ((B ++ [Mark.mk d false]) :: R) j.succ) (edge V) hr
    (fun j => under_reads (A ++ [Mark.mk d true]) ((B ++ [Mark.mk d false]) :: R) j.succ)
  let g : C(Pasted V,Pasted ((A ++ B) :: R)) := stack (A ++ [Mark.mk d true]) ((B ++ [Mark.mk d false]) :: R)
    ((top (A ++ B) R).comp u)
    (Fin.cons (α := fun _ => C(D,Pasted ((A ++ B) :: R))) ((top (A ++ B) R).comp v)
      (under (A ++ B) R)) e fr (Fin.cases gr rr)
  refine same_of f g ?_ ?_
  · intro j z
    refine Fin.cases ?_ (fun j => ?_) j
    · change g (h z) = top _ _ z
      rcases cover z with ⟨x,rfl⟩ | ⟨x,rfl⟩
      · rw [hu]; rfl
      · rw [hv]; rfl
    · rfl
  · intro j z
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => ?_) j) j
    · exact hu z
    · exact hv z
    · rfl

/-- Two adjacent sides with cancelling arrows can be zipped shut. -/
theorem zip {B : Word} {R : List Word} {a : ℕ} (hB : B ≠ []) (fB : Free a B)
    (fR : ∀ w ∈ R, Free a w) :
    Same ((B ++ [Mark.mk a true,Mark.mk a false]) :: R) (B :: R) := by
  obtain ⟨q,qs,qk,qe,qi⟩ := folding (List.length_pos_iff.mpr hB)
  have lB : (B ++ [Mark.mk a true,Mark.mk a false]).length = B.length + 2 := by simp
  have hq : IsQuotientMap q := IsQuotientMap.of_surjective_continuous qs q.continuous
  have tr := top_reads (B ++ [Mark.mk a true,Mark.mk a false]) R
  have pair (t : I) : top (B ++ [Mark.mk a true,Mark.mk a false]) R (side (B.length+2) B.length t) =
      top (B ++ [Mark.mk a true,Mark.mk a false]) R
        (side (B.length+2) (B.length+1) (unitInterval.symm t)) := by
    have x := tr.at (i := B.length) (c := a) (b := true)
      (get_append.mpr (.inr ⟨0,rfl,rfl⟩)) t
    have y := tr.at (i := B.length+1) (c := a) (b := false)
      (get_append.mpr (.inr ⟨1,rfl,rfl⟩)) (unitInterval.symm t)
    rw [lB] at x y
    rw [x,y,toward_false,unitInterval.symm_symm,toward_true]
  have comp : ∀ x y, q x = q y →
      top (B ++ [Mark.mk a true,Mark.mk a false]) R x = top (B ++ [Mark.mk a true,Mark.mk a false]) R y := by
    intro x y h
    rcases qk x y h with rfl | ⟨t,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
    · rfl
    · exact pair t
    · exact (pair t).symm
  let h := hq.lift _ comp
  have hh (x) : h (q x) = top (B ++ [Mark.mk a true,Mark.mk a false]) R x :=
    DFunLike.congr_fun (hq.lift_comp _ comp) x
  have hr : Reads B h (edge ((B ++ [Mark.mk a true,Mark.mk a false]) :: R)) := reads_of (by
    intro i c b hi t
    rw [← qi i (get_lt hi),hh,← tr.at (get_append.mpr (.inl hi)) t,lB])
  let e (c : ℕ) (t : I) : Pasted (B :: R) := if c = a then
    top B R (q (side (B.length+2) B.length t)) else edge (B :: R) c t
  have gr : Reads (B ++ [Mark.mk a true,Mark.mk a false]) ((top B R).comp q) e := reads_of (by
    intro i c b hi t
    rw [lB]
    rcases get_append.mp hi with hi | ⟨j,rfl,hj⟩
    · change top _ _ (q _) = _
      rw [qi i (get_lt hi),(top_reads B R).at hi]
      exact (if_neg (fB.at hi)).symm
    · rcases j with _ | _ | j
      · obtain ⟨rfl,rfl⟩ := Mark.mk.inj (Option.some.inj hj)
        exact (if_pos rfl).symm
      · obtain ⟨rfl,rfl⟩ := Mark.mk.inj (Option.some.inj hj)
        refine Eq.trans ?_ (if_pos rfl).symm
        change top _ _ (q _) = _
        rw [toward_false,qe,unitInterval.symm_symm]
      · simp at hj)
  have rr (j : Fin R.length) : Reads (R.get j) (under B R j) e := by
    intro z c t m
    have hc : c ≠ a := by
      obtain ⟨i,b,hi,_⟩ := m
      exact Free.at (fR _ (List.get_mem R j)) hi
    exact (under_reads _ _ j z c t m).trans (if_neg hc).symm
  let f := stack (B ++ [Mark.mk a true,Mark.mk a false]) R ((top B R).comp q) (under B R) e gr rr
  let g := stack B R h (under (B ++ [Mark.mk a true,Mark.mk a false]) R) _ hr (under_reads _ R)
  refine same_of f g ?_ ?_ <;> intro j z <;> refine Fin.cases ?_ (fun j => ?_) j
  · exact hh z
  · rfl
  · change f (h z) = top _ _ z
    obtain ⟨x,rfl⟩ := qs z
    rw [hh]
    rfl
  · rfl

end
end Kinsey.TopologyOfSurfaces.Chapter04.Words
