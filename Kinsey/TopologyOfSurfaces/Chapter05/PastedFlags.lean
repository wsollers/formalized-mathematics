import Kinsey.TopologyOfSurfaces.Chapter05.PastedCells
import Kinsey.TopologyOfSurfaces.Chapter05.FlagTables

/-! Regular polyhedra as piles of polygons pasted along their sides, and their flags: a side with
one of its ends. -/

namespace Kinsey.TopologyOfSurfaces.Chapter05
open Set Topology Function Chapter04 Chapter04.Words FlagTables
open scoped Classical
noncomputable section

/-- A regular polyhedron as the book assembles it: polygons with `n` sides each, the sides pasted in
pairs, and `m` corners coming together at every vertex. -/
structure RegularPile (W : List Word) (n m : ℕ) : Prop where
  some : W ≠ []
  sides : ∀ w ∈ W, w.length = n
  pairs : ∀ f : Slice W, (Finset.univ.filter fun g => (letter W g).label = (letter W f).label).card = 2
  meet : ∀ f : Slice W, (Finset.univ.filter fun g => nook W g = nook W f).card = m

variable {W : List Word} {n m : ℕ}

/-- The side before a given one. -/
def before (f : Slice W) : Slice W := ⟨f.1,⟨(f.2.val+((W.get f.1).length-1))%(W.get f.1).length,
  Nat.mod_lt _ (Nat.zero_lt_of_lt f.2.isLt)⟩⟩

lemma follow_iterate (k : ℕ) (f : Slice W) : (follow W)^[k] f =
    ⟨f.1,⟨(f.2.val+k)%(W.get f.1).length,Nat.mod_lt _ (Nat.zero_lt_of_lt f.2.isLt)⟩⟩ := by
  induction k with
  | zero => exact congrArg (Sigma.mk f.1) (Fin.ext (Nat.mod_eq_of_lt f.2.isLt).symm)
  | succ k ih =>
    rw [iterate_succ_apply',ih]
    exact congrArg (Sigma.mk f.1) (Fin.ext (by
      change ((f.2.val+k)%_+1)%_ = (f.2.val+(k+1))%_
      rw [Nat.mod_add_mod,add_assoc]))

lemma follow_round (f : Slice W) : (follow W)^[(W.get f.1).length] f = f := by
  rw [follow_iterate]
  exact congrArg (Sigma.mk f.1) (Fin.ext (by
    change (f.2.val+_)%_ = _
    rw [Nat.add_mod_right,Nat.mod_eq_of_lt f.2.isLt]))

lemma before_follow (f : Slice W) : before (follow W f) = f := by
  have h := f.2.isLt
  refine congrArg (Sigma.mk f.1) (Fin.ext ?_)
  change ((f.2.val+1)%(W.get f.1).length+((W.get f.1).length-1))%(W.get f.1).length = _
  rw [Nat.mod_add_mod,show f.2.val+1+((W.get f.1).length-1) = f.2.val+(W.get f.1).length by omega,
    Nat.add_mod_right,Nat.mod_eq_of_lt h]

lemma follow_before (f : Slice W) : follow W (before f) = f := by
  have h := f.2.isLt
  refine congrArg (Sigma.mk f.1) (Fin.ext ?_)
  change ((f.2.val+((W.get f.1).length-1))%(W.get f.1).length+1)%(W.get f.1).length = _
  rw [Nat.mod_add_mod,show f.2.val+((W.get f.1).length-1)+1 = f.2.val+(W.get f.1).length by omega,
    Nat.add_mod_right,Nat.mod_eq_of_lt h]

namespace RegularPile
variable (h : RegularPile W n m)
include h

lemma len (f : Slice W) : (W.get f.1).length = n := h.sides _ (W.get_mem _)

lemma partner (f : Slice W) : ∃ g, g ≠ f ∧ (letter W g).label = (letter W f).label ∧
    ∀ k, (letter W k).label = (letter W f).label → k = f ∨ k = g := by
  obtain ⟨a,b,ab,e⟩ := Finset.card_eq_two.mp (h.pairs f)
  have mem (k) : (letter W k).label = (letter W f).label ↔ k = a ∨ k = b := by
    have := Finset.ext_iff.mp e k
    simpa using this
  rcases (mem f).mp rfl with rfl | rfl
  · exact ⟨b,ab.symm,(mem b).mpr (.inr rfl),fun k hk => (mem k).mp hk⟩
  · exact ⟨a,ab,(mem a).mpr (.inl rfl),fun k hk => ((mem k).mp hk).symm⟩

/-- The side pasted to a given one. -/
def mate (f : Slice W) : Slice W := (h.partner f).choose

lemma mate_ne (f : Slice W) : h.mate f ≠ f := (h.partner f).choose_spec.1
lemma mate_label (f : Slice W) : (letter W (h.mate f)).label = (letter W f).label := (h.partner f).choose_spec.2.1
lemma mate_only {f k : Slice W} (e : (letter W k).label = (letter W f).label) : k = f ∨ k = h.mate f :=
  (h.partner f).choose_spec.2.2 k e

lemma mate_mate (f : Slice W) : h.mate (h.mate f) = f :=
  ((h.mate_only (h.mate_label f).symm).resolve_left (h.mate_ne f).symm).symm

omit h in
lemma before_ne : ∀ b : Bool, (!b) ≠ b := by decide

/-- The neighbours of a flag: the other end, the other side at the same corner, the pasted side. -/
def move : ℕ → Spot W → Spot W
  | 0, x => (x.1,!x.2)
  | 1, x => if x.2 then (follow W x.1,false) else (before x.1,true)
  | _, x => (h.mate x.1,x.2 ^^ ((letter W x.1).along ^^ (letter W (h.mate x.1)).along))

lemma move_back (a : ℕ) : Involutive (h.move a) := by
  rintro ⟨f,b⟩
  match a with
  | 0 => exact Prod.ext rfl (Bool.not_not b)
  | 1 =>
    cases b
    · exact Prod.ext (follow_before f) rfl
    · exact Prod.ext (before_follow f) rfl
  | a+2 =>
    refine Prod.ext (h.mate_mate f) ?_
    change ((b ^^ ((letter W f).along ^^ (letter W (h.mate f)).along)) ^^
      ((letter W (h.mate f)).along ^^ (letter W (h.mate (h.mate f))).along)) = b
    rw [h.mate_mate]
    generalize (letter W f).along = p
    generalize (letter W (h.mate f)).along = q
    revert b p q
    decide

lemma move_ne (a : ℕ) (x : Spot W) : h.move a x ≠ x := by
  obtain ⟨f,b⟩ := x
  match a with
  | 0 => exact fun e => before_ne b (congrArg Prod.snd e)
  | 1 =>
    cases b
    · exact fun e => absurd (show true = false from congrArg Prod.snd e) (by decide)
    · exact fun e => absurd (show false = true from congrArg Prod.snd e) (by decide)
  | a+2 => exact fun e => h.mate_ne f (congrArg Prod.fst e)

lemma move_place (a : ℕ) (x : Spot W) : place W (h.move (a+1) x) = place W x := by
  obtain ⟨f,b⟩ := x
  refine place_iff.mpr ?_
  match a with
  | 0 =>
    cases b
    · have := Quot.sound (r := Beside W) (.turn (before f))
      rw [follow_before] at this
      exact this
    · exact (Quot.sound (.turn f)).symm
  | a+1 => exact (Quot.sound (.glue b (h.mate_label f).symm)).symm

lemma beside_mem {T : Set (Spot W)} (ht : ∀ y ∈ T, h.move 1 y ∈ T ∧ h.move 2 y ∈ T) {x y : Spot W}
    (e : place W x = place W y) (hx : x ∈ T) : y ∈ T := by
  have back (a) (ha : ∀ y ∈ T, h.move a y ∈ T) (y) : h.move a y ∈ T ↔ y ∈ T :=
    ⟨fun k => by have := ha _ k; rwa [h.move_back] at this,ha y⟩
  have k : ∀ x y, Beside W x y → (x ∈ T) = (y ∈ T) := by
    rintro _ _ (f | @⟨f,g,b,e⟩)
    · exact propext (back 1 (fun y hy => (ht y hy).1) (f,true)).symm
    · rcases h.mate_only e.symm with rfl | rfl
      · rw [Bool.xor_self,Bool.xor_false]
      · exact propext (back 2 (fun y hy => (ht y hy).2) (f,b)).symm
  exact (congrArg (Quot.lift (· ∈ T) k) (place_iff.mp e)).mp hx

/-- Each vertex has two flags for each of its corners. -/
lemma vertex_flags (x : Spot W) : (Finset.univ.filter fun y => place W y = place W x).card = 2*m := by
  obtain ⟨g,hg,_⟩ := place_nook x
  let N := Finset.univ.filter fun f => nook W f = nook W g
  let ψ (y : Slice W × Bool) : Spot W := if y.2 then (before y.1,true) else y
  have inj : Injective ψ := by
    rintro ⟨f,b⟩ ⟨f',b'⟩ e
    cases b <;> cases b'
    · exact e
    · exact absurd (congrArg Prod.snd e) (by change false ≠ true; decide)
    · exact absurd (congrArg Prod.snd e) (by change true ≠ false; decide)
    · have := congrArg (follow W) (show before f = before f' from congrArg Prod.fst e)
      rw [follow_before,follow_before] at this
      rw [this]
  have turn (f : Slice W) : place W (f,true) = nook W (follow W f) := place_iff.mpr (Quot.sound (.turn f))
  have e : (Finset.univ.filter fun y => place W y = place W x) = (N ×ˢ Finset.univ).image ψ := by
    ext ⟨f,b⟩
    rw [Finset.mem_filter,Finset.mem_image,hg]
    simp only [Finset.mem_univ,true_and,Finset.mem_product,and_true,N,Finset.mem_filter]
    constructor
    · intro k
      cases b
      · exact ⟨(f,false),k,rfl⟩
      · exact ⟨(follow W f,true),by rw [← turn]; exact k,Prod.ext (before_follow f) rfl⟩
    · rintro ⟨⟨f',b'⟩,k,e⟩
      rw [← e]
      cases b'
      · exact k
      · change place W (before f',true) = _
        rw [turn,follow_before]
        exact k
  rw [e,Finset.card_image_of_injective _ inj,Finset.card_product,h.meet]
  change m*2 = 2*m
  ring

omit h in
lemma reverse {A : Type*} {r : ℕ → A → A} {k a b : ℕ} (ha : Involutive (r a))
    (e : ∀ x, steps r (2*k) a b x = x) (x : A) : steps r (2*k) b a x = x := by
  rw [steps_twice]
  exact turn_back ha (fun y => (steps_twice r k a b y).symm.trans (e y)) x

lemma around_face (x : Spot W) : steps h.move (2*n) 0 1 x = x := by
  rw [steps_twice]
  obtain ⟨f,b⟩ := x
  cases b
  · have s : Semiconj (fun f : Slice W => (f,false)) (follow W) (h.move 1 ∘ h.move 0) := fun _ => rfl
    rw [← (s.iterate_right n).eq f,← h.len f,follow_round]
  · have s : Semiconj (fun f : Slice W => (f,true)) before (h.move 1 ∘ h.move 0) := fun _ => rfl
    rw [← (s.iterate_right n).eq f]
    have := (LeftInverse.iterate (before_follow (W := W)) n) f
    rw [← h.len f,follow_round,h.len f] at this
    rw [this]

lemma around_vertex (x : Spot W) : steps h.move (2*m) 1 2 x = x := by
  rw [steps_twice]
  exact orbit_round (h.move_back 1) (h.move_back 2) (h.move_ne 1) (h.move_ne 2)
    (Finset.univ.filter fun y => place W y = place W x) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩)
    (fun y hy => Finset.mem_filter.mpr ⟨Finset.mem_univ _,(h.move_place 0 y).trans (Finset.mem_filter.mp hy).2⟩)
    (fun y hy => Finset.mem_filter.mpr ⟨Finset.mem_univ _,(h.move_place 1 y).trans (Finset.mem_filter.mp hy).2⟩)
    (fun T hx ht y hy => h.beside_mem ht (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2.symm hx)
    (h.vertex_flags x)

lemma around_side (x : Spot W) : steps h.move (2*2) 0 2 x = x := by
  obtain ⟨f,b⟩ := x
  refine Prod.ext (h.mate_mate f) ?_
  change ((!((!b) ^^ ((letter W f).along ^^ (letter W (h.mate f)).along))) ^^
    ((letter W (h.mate f)).along ^^ (letter W (h.mate (h.mate f))).along)) = b
  rw [h.mate_mate]
  generalize (letter W f).along = p
  generalize (letter W (h.mate f)).along = q
  revert b p q
  decide

/-- From any flag of a connected pile one reaches every other. -/
lemma linked [PreconnectedSpace (Pasted W)] (S : Set (Spot W)) (ne : S.Nonempty)
    (hS : ∀ a < 3, ∀ x ∈ S, h.move a x ∈ S) : S = univ := by
  have end' (f : Slice W) (b b' : Bool) (k : (f,b) ∈ S) : (f,b') ∈ S := by
    by_cases e : b = b'
    · exact e ▸ k
    · have := hS 0 (by norm_num) _ k
      rwa [show h.move 0 (f,b) = (f,b') from Prod.ext rfl (by
        exact (show ∀ b b' : Bool, b ≠ b' → (!b) = b' by decide) b b' e)] at this
  have next (f : Slice W) (k : (f,false) ∈ S) : (follow W f,false) ∈ S :=
    hS 1 (by norm_num) _ (end' f false true k)
  have whole (f g : Slice W) (e : f.1 = g.1) (k : (f,false) ∈ S) : (g,false) ∈ S := by
    have it (i : ℕ) : ((follow W)^[i] f,false) ∈ S := by
      induction i with
      | zero => exact k
      | succ i ih => rw [iterate_succ_apply']; exact next _ ih
    obtain ⟨j,a⟩ := f
    obtain ⟨j',b⟩ := g
    change j = j' at e
    subst e
    have := it (b.val+((W.get j).length-a.val))
    rw [follow_iterate] at this
    convert this using 3
    refine Fin.ext ?_
    change b.val = (a.val+(b.val+((W.get j).length-a.val)))%(W.get j).length
    rw [show a.val+(b.val+((W.get j).length-a.val)) = b.val+(W.get j).length by omega,
      Nat.add_mod_right,Nat.mod_eq_of_lt b.isLt]
  let P (j : Fin W.length) : Prop := ∃ f : Slice W, f.1 = j ∧ (f,false) ∈ S
  have glue {f g : Slice W} (e : (letter W f).label = (letter W g).label) (k : P f.1) : P g.1 := by
    obtain ⟨f',e',k⟩ := k
    have k := whole _ _ e' k
    rcases h.mate_only e.symm with rfl | rfl
    · exact ⟨_,rfl,k⟩
    · exact ⟨_,rfl,end' _ _ _ (hS 2 (by norm_num) _ k)⟩
  let Q : Pasted W → Prop := Quot.lift (fun x => P x.1) (fun x y r => by
    obtain ⟨f,g,t,e,rfl,rfl⟩ := pairing_iff.mp r
    exact propext ⟨glue e,glue e.symm⟩)
  have clopen : IsClopen {x | Q x} := by
    have q : IsQuotientMap (Quot.mk (pairing W)) := isQuotientMap_quot_mk
    have c : IsClopen ((Quot.mk (pairing W)) ⁻¹' {x | Q x}) :=
      (isClopen_discrete {j | P j}).preimage (continuous_fst (X := Fin W.length) (Y := Chapter01.Disc))
    exact ⟨q.isClosed_preimage.mp c.1,q.isOpen_preimage.mp c.2⟩
  obtain ⟨⟨f,b⟩,hf⟩ := ne
  have all : {x | Q x} = univ := (isClopen_iff.mp clopen).resolve_left fun e =>
    (e.le (show (Quot.mk _ (f.1,Chapter01.rim 1) : Pasted W) ∈ {x | Q x} from
      ⟨f,rfl,end' _ _ _ hf⟩) : _ ∈ (∅ : Set _)).elim
  refine eq_univ_of_forall fun ⟨g,b'⟩ => end' _ false _ ?_
  obtain ⟨f',e,k⟩ : P g.1 := all.ge (mem_univ (Quot.mk _ (g.1,Chapter01.rim 1)))
  exact whole _ _ e k

/-- The flags of a connected regular pile satisfy the relations of its numbers. -/
theorem flags [PreconnectedSpace (Pasted W)] : Flagged h.move n m where
  back a _ := h.move_back a
  joined := h.linked
  round a ha b hb ab := by
    have r0 := h.move_back 0
    have r1 := h.move_back 1
    interval_cases a <;> interval_cases b
    · exact (ab rfl).elim
    · exact h.around_face
    · exact h.around_side
    · exact reverse r0 h.around_face
    · exact (ab rfl).elim
    · exact h.around_vertex
    · exact reverse r0 h.around_side
    · exact reverse r1 h.around_vertex
    · exact (ab rfl).elim

/-- Each side of each polygon has two flags. -/
lemma flag_count : Nat.card (Spot W) = 2*(W.length*n) := by
  rw [Nat.card_eq_fintype_card,Fintype.card_prod,Fintype.card_sigma]
  rw [Finset.sum_congr rfl fun j _ => (Fintype.card_fin _).trans (h.sides _ (W.get_mem j))]
  simp [mul_comm]

/-- Sides are pasted in pairs. -/
lemma side_count : W.length*n = (labels W).card*2 := by
  have e : Fintype.card (Slice W) = W.length*n := by
    rw [Fintype.card_sigma,Finset.sum_congr rfl fun j _ => (Fintype.card_fin _).trans (h.sides _ (W.get_mem j))]
    simp
  rw [← e,← Finset.card_univ,Finset.card_eq_sum_card_image (fun f => (letter W f).label)]
  refine Finset.sum_const_nat fun c hc => ?_
  obtain ⟨f,_,rfl⟩ := Finset.mem_image.mp hc
  exact h.pairs f

/-- Corners come together in groups of `m`. -/
lemma corner_count : W.length*n = (nooks W).card*m := by
  have e : Fintype.card (Slice W) = W.length*n := by
    rw [Fintype.card_sigma,Finset.sum_congr rfl fun j _ => (Fintype.card_fin _).trans (h.sides _ (W.get_mem j))]
    simp
  have nk : nooks W = Finset.univ.image (nook W) := by
    ext x; simp [nooks]
  rw [← e,← Finset.card_univ,Finset.card_eq_sum_card_image (nook W),nk]
  refine Finset.sum_const_nat fun c hc => ?_
  obtain ⟨f,_,rfl⟩ := Finset.mem_image.mp hc
  exact h.meet f

end RegularPile
end
end Kinsey.TopologyOfSurfaces.Chapter05
