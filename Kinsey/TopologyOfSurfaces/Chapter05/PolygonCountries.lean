import Kinsey.TopologyOfSurfaces.Chapter05.PastedFlags
import Kinsey.TopologyOfSurfaces.Chapter05.Coloring
import Mathlib.Data.ZMod.Basic

/-! Maps on a surface. As on pages 109 to 111, the countries are polygons, the borders are their
sides, and the surface is the pile of countries glued along common borders. Such a map satisfies the
incidence conditions used for coloring. Borders used by one country only lie on the boundary of the
surface; they are treated as the border of one further region, the outside. -/

namespace Kinsey.TopologyOfSurfaces.Chapter05
open Topology Function Chapter04 Chapter04.Words Finset
open scoped Classical
noncomputable section

/-- A map on `X`: polygonal countries, each border shared by at most two sides, glued to `X`. -/
structure DrawnMap (X : Type) [TopologicalSpace X] where
  countries : List Word
  sides : ∀ w ∈ countries, w ≠ []
  shared : ∀ f : Slice countries,
    (univ.filter fun g => (letter countries g).label = (letter countries f).label).card ≤ 2
  fits : Pasted countries ≃ₜ X

/-- Two countries are neighbors when they are different and share a border. -/
def DrawnMap.neighbors {X : Type} [TopologicalSpace X] (M : DrawnMap X) :
    SimpleGraph (Fin M.countries.length) where
  Adj i j := i ≠ j ∧ ∃ f g : Slice M.countries, f.1 = i ∧ g.1 = j ∧
    (letter M.countries f).label = (letter M.countries g).label
  symm := ⟨fun _ _ ⟨h,f,g,a,b,c⟩ => ⟨h.symm,g,f,b,a,c.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

namespace Countries
variable (W : List Word)

abbrev lab (f : Slice W) : ℕ := (letter W f).label

/-- A property of polygons that agrees across common sides agrees everywhere. -/
lemma spread [PreconnectedSpace (Pasted W)] (q : Fin W.length → Prop)
    (h : ∀ f g : Slice W, lab W f = lab W g → (q f.1 ↔ q g.1)) (i j : Fin W.length) : q i ↔ q j := by
  let P : Pasted W → Prop := Quot.lift (fun x => q x.1) fun x y r => by
    obtain ⟨f,g,t,e,rfl,rfl⟩ := pairing_iff.mp r
    exact propext (h f g e)
  have op (r : Fin W.length → Prop) : IsOpen {x : Fin W.length × Chapter01.Disc | r x.1} :=
    (isOpen_discrete {i | r i}).preimage continuous_fst
  have c : IsClopen {x | P x} :=
    ⟨⟨isQuotientMap_quot_mk.isOpen_preimage.mp (op fun i => ¬ q i)⟩,
      isQuotientMap_quot_mk.isOpen_preimage.mp (op q)⟩
  have all (i) : Quot.mk (pairing W) (i,(⟨0,by simp⟩ : Chapter01.Disc)) ∈ {x | P x} ↔ q i := Iff.rfl
  rcases isClopen_iff.mp c with k | k <;> rw [← all i,← all j,k] <;> simp

abbrev Junction := ↥(nooks W)
abbrev Border := ↥(labels W)
/-- The polygons and, when some side is used only once, the outside. -/
abbrev Region := {x : Option (Fin W.length) // x = none → ∃ f : Slice W, ∀ g, lab W g = lab W f → g = f}

variable {W}

lemma place_mem (x : Spot W) : place W x ∈ nooks W := by
  obtain ⟨f,h,_⟩ := place_nook x
  exact (Set.Finite.mem_toFinset _).mpr ⟨f,h.symm⟩

def point (x : Spot W) : Junction W := ⟨place W x,place_mem x⟩

lemma point_follow (f : Slice W) : point (f,true) = point (follow W f,false) :=
  Subtype.ext (place_iff.mpr (Quot.sound (.turn f)))

lemma point_onto (v : Junction W) : ∃ f, point (f,false) = v := by
  obtain ⟨f,h⟩ := (Set.Finite.mem_toFinset _).mp v.2
  exact ⟨f,Subtype.ext h⟩

/-- Sides with one label have the same two ends. -/
lemma point_glue {f g : Slice W} (h : lab W f = lab W g) :
    (point (f,false) = point (g,false) ∧ point (f,true) = point (g,true)) ∨
    (point (f,false) = point (g,true) ∧ point (f,true) = point (g,false)) := by
  have k (b) : point (f,b) = point (g,b ^^ ((letter W f).along ^^ (letter W g).along)) :=
    Subtype.ext (place_iff.mpr (Quot.sound (.glue b h)))
  rcases e : ((letter W f).along ^^ (letter W g).along) with _ | _
  · exact .inl ⟨by simpa [e] using k false,by simpa [e] using k true⟩
  · exact .inr ⟨by simpa [e] using k false,by simpa [e] using k true⟩

lemma rep_ex (c : Border W) : ∃ f : Slice W, lab W f = c.1 := by
  obtain ⟨f,_,h⟩ := mem_image.mp c.2
  exact ⟨f,h⟩
def rep (c : Border W) : Slice W := (rep_ex c).choose
lemma rep_lab (c : Border W) : lab W (rep c) = c.1 := (rep_ex c).choose_spec
def border (f : Slice W) : Border W := ⟨lab W f,mem_image_of_mem _ (mem_univ f)⟩
lemma border_iff {f : Slice W} {c : Border W} : border f = c ↔ lab W f = c.1 := Subtype.ext_iff

def inner (i : Fin W.length) : Region W := ⟨some i,fun h => nomatch h⟩

/-- The region on the other side of a border. -/
def across (c : Border W) : Region W :=
  if h : ∃ g, g ≠ rep c ∧ lab W g = lab W (rep c) then inner h.choose.1
  else ⟨none,fun _ => ⟨rep c,fun g e => by_contra fun n => h ⟨g,n,e⟩⟩⟩

/-- Sides seen from a region: those of a polygon, or all of them for the outside. -/
def seen (x : Region W) : Finset (Slice W) := univ.filter fun f => ∀ i, x.1 = some i → f.1 = i

lemma across_two {c : Border W} {g : Slice W} (two : ∀ f : Slice W, (univ.filter fun g => lab W g = lab W f).card ≤ 2)
    (n : g ≠ rep c) (e : lab W g = lab W (rep c)) :
    across c = inner g.1 ∧ univ.filter (fun f => lab W f = c.1) = {rep c,g} := by
  have all : univ.filter (fun f => lab W f = c.1) = {rep c,g} := by
    refine (eq_of_subset_of_card_le ?_ ?_).symm
    · intro f hf
      rcases mem_insert.mp hf with rfl | hf
      · exact mem_filter.mpr ⟨mem_univ _,rep_lab c⟩
      · rw [mem_singleton.mp hf]
        exact mem_filter.mpr ⟨mem_univ _,e.trans (rep_lab c)⟩
    · rw [card_pair n.symm,← rep_lab c]
      exact two _
  refine ⟨?_,all⟩
  have h : ∃ g, g ≠ rep c ∧ lab W g = lab W (rep c) := ⟨g,n,e⟩
  have m : h.choose ∈ univ.filter (fun f => lab W f = c.1) :=
    mem_filter.mpr ⟨mem_univ _,h.choose_spec.2.trans (rep_lab c)⟩
  rw [all] at m
  have q : h.choose = g := mem_singleton.mp ((mem_insert.mp m).resolve_left h.choose_spec.1)
  rw [across,dif_pos h,q]

def sidesOf (c : Border W) (b : Bool) : Region W := if b then across c else inner (rep c).1

/-- A region meets a border from one side only exactly when it sees the border an odd number of times. -/
lemma single_odd (two : ∀ f : Slice W, (univ.filter fun g => lab W g = lab W f).card ≤ 2) (x : Region W)
    (c : Border W) : single sidesOf x c ↔ Odd ((seen x).filter fun f => lab W f = c.1).card := by
  have mem {f} : f ∈ (seen x).filter (fun f => lab W f = c.1) ↔
      f ∈ univ.filter (fun f => lab W f = c.1) ∧ ∀ i, x.1 = some i → f.1 = i := by
    simp [seen,and_comm]
  have inj {i j : Fin W.length} : inner i = inner (W := W) j ↔ i = j :=
    ⟨fun h => Option.some_injective _ (congrArg Subtype.val h),congrArg _⟩
  by_cases h : ∃ g, g ≠ rep c ∧ lab W g = lab W (rep c)
  · obtain ⟨g,n,e⟩ := h
    obtain ⟨a,all⟩ := across_two two n e
    have s : single sidesOf x c ↔ (rep c).1 ≠ g.1 ∧ (x = inner (rep c).1 ∨ x = inner g.1) := by
      simp only [single,endsOf,sidesOf,Bool.false_eq_true,if_false,if_true,a,ne_eq,inj,mem_insert,mem_singleton]
    rw [s]
    obtain ⟨_ | i,hx⟩ := x
    · have : (seen ⟨none,hx⟩).filter (fun f => lab W f = c.1) = {rep c,g} := by
        ext f; rw [mem,all]; simp
      rw [this,card_pair n.symm]
      refine iff_of_false ?_ (by decide)
      rintro ⟨_,h | h⟩ <;> exact nomatch congrArg Subtype.val h
    · have q (k : Fin W.length) : (⟨some i,hx⟩ : Region W) = inner k ↔ i = k := inj
      rw [q,q]
      have t : (seen ⟨some i,hx⟩).filter (fun f => lab W f = c.1) =
          ({rep c,g} : Finset (Slice W)).filter fun f => f.1 = i := by
        ext f; rw [mem,all,mem_filter]; simp
      rw [t,filter_insert,filter_singleton]
      by_cases h1 : (rep c).1 = i <;> by_cases h2 : g.1 = i
      · rw [if_pos h1,if_pos h2,insert_eq,← insert_eq,card_pair n.symm]
        exact iff_of_false (fun h => h.1 (h1.trans h2.symm)) (by decide)
      · rw [if_pos h1,if_neg h2]
        exact iff_of_true ⟨fun h => h2 (h ▸ h1),.inl h1.symm⟩ (by simp)
      · rw [if_neg h1,if_pos h2]
        exact iff_of_true ⟨fun h => h1 (h.trans h2),.inr h2.symm⟩ (by simp)
      · rw [if_neg h1,if_neg h2]
        exact iff_of_false (fun h => h.2.elim (fun h => h1 h.symm) fun h => h2 h.symm) (by simp)
  · have all : univ.filter (fun f => lab W f = c.1) = {rep c} := by
      ext f
      rw [mem_filter,mem_singleton]
      constructor
      · exact fun k => by_contra fun n => h ⟨f,n,k.2.trans (rep_lab c).symm⟩
      · rintro rfl; exact ⟨mem_univ _,rep_lab c⟩
    have a : (across c).1 = none := by rw [across,dif_neg h]
    have ne (i) : inner i ≠ across c := fun k => by
      have := congrArg Subtype.val k
      rw [a] at this
      exact nomatch this
    have s : single sidesOf x c ↔ x = inner (rep c).1 ∨ x = across c := by
      simp only [single,endsOf,sidesOf,Bool.false_eq_true,if_false,if_true,mem_insert,mem_singleton]
      exact and_iff_right (ne _)
    rw [s]
    obtain ⟨_ | i,hx⟩ := x
    · have : (seen ⟨none,hx⟩).filter (fun f => lab W f = c.1) = {rep c} := by
        ext f; rw [mem,all]; simp
      rw [this,card_singleton]
      exact iff_of_true (.inr (Subtype.ext a.symm)) odd_one
    · have q (k : Fin W.length) : (⟨some i,hx⟩ : Region W) = inner k ↔ i = k := inj
      rw [q,or_iff_left (show (⟨some i,hx⟩ : Region W) ≠ across c from ne i)]
      have t : (seen ⟨some i,hx⟩).filter (fun f => lab W f = c.1) =
          ({rep c} : Finset (Slice W)).filter fun f => f.1 = i := by
        ext f; rw [mem,all,mem_filter]; simp
      rw [t,filter_singleton]
      by_cases h1 : (rep c).1 = i
      · rw [if_pos h1]; exact iff_of_true h1.symm (by simp)
      · rw [if_neg h1]; exact iff_of_false (fun h => h1 h.symm) (by simp)

/-- Around any region the changes of a mod 2 function on the corners cancel. -/
lemma around (x : Region W) (u : Junction W → ZMod 2) :
    ∑ f ∈ seen x, (u (point (f,false)) + u (point (f,true))) = 0 := by
  have flip : ∑ f ∈ seen x, u (point (f,true)) = ∑ f ∈ seen x, u (point (f,false)) := by
    refine sum_bij (fun f _ => follow W f) (fun f hf => ?_) (fun f _ g _ h => by rw [← before_follow f,h,before_follow]) (fun g hg => ?_)
      fun f _ => congrArg u (point_follow f)
    · exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hf).2⟩
    · exact ⟨before g,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hg).2⟩,follow_before g⟩
  rw [sum_add_distrib,flip]
  exact CharTwo.add_self_eq_zero _

/-- The ends of a border. -/
def ends (c : Border W) (b : Bool) : Junction W := point (rep c,b)

lemma change_rep (u : Junction W → ZMod 2) (f : Slice W) {c : Border W} (h : lab W f = c.1) :
    u (point (f,false)) + u (point (f,true)) = u (ends c false) + u (ends c true) := by
  rcases point_glue (h.trans (rep_lab c).symm) with ⟨a,b⟩ | ⟨a,b⟩
  · rw [a,b]; rfl
  · rw [a,b,add_comm]; rfl

/-- Around a region the changes along the borders it meets from one side cancel mod 2. -/
lemma single_sum (two : ∀ f : Slice W, (univ.filter fun g => lab W g = lab W f).card ≤ 2) (x : Region W)
    (u : Junction W → ZMod 2) :
    ∑ c ∈ univ.filter (fun c => single sidesOf x c), (u (ends c false) + u (ends c true)) = 0 := by
  rw [← around x u,← sum_fiberwise_of_maps_to (s := seen x) (t := univ) (g := border) fun _ _ => mem_univ _,
    sum_filter]
  refine sum_congr rfl fun c _ => ?_
  have e : (seen x).filter (fun f => border f = c) = (seen x).filter fun f => lab W f = c.1 :=
    filter_congr fun f _ => border_iff
  rw [e,sum_congr rfl fun f hf => change_rep u f (mem_filter.mp hf).2,sum_const,nsmul_eq_mul]
  by_cases h : single sidesOf x c
  · rw [if_pos h,((ZMod.natCast_eq_one_iff_odd).mpr ((single_odd two x c).mp h)),one_mul]
  · have k : Even ((seen x).filter fun f => lab W f = c.1).card :=
      Nat.not_odd_iff_even.mp fun o => h ((single_odd two x c).mpr o)
    rw [if_neg h,(ZMod.natCast_eq_zero_iff_even).mpr k,zero_mul]

lemma ends_change {p : Junction W → Prop} {c : Border W} :
    ((if p (ends c false) then 1 else 0) + (if p (ends c true) then 1 else 0) : ZMod 2) ≠ 0 ↔
      p (ends c false) ≠ p (ends c true) := by
  by_cases a : p (ends c false) <;> by_cases b : p (ends c true) <;> simp [a,b]; decide

lemma ends_primal [PreconnectedSpace (Pasted W)] (hW : W ≠ []) (ne : ∀ w ∈ W, w ≠ []) :
    Spans (ends (W := W)) univ := by
  have first (i : Fin W.length) : 0 < (W.get i).length := List.length_pos_iff.mpr (ne _ (W.get_mem i))
  let o (i : Fin W.length) : Slice W := ⟨i,⟨0,first i⟩⟩
  refine ⟨⟨point (o ⟨0,List.length_pos_iff.mpr hW⟩,false)⟩,fun x y p hp => ?_⟩
  have along (f : Slice W) : p (point (f,false)) = p (point (f,true)) := by
    have h := hp (border f) (mem_univ _)
    rcases point_glue (show lab W f = lab W (rep (border f)) from (rep_lab (border f)).symm) with ⟨a,b⟩ | ⟨a,b⟩
    · rw [a,b]; exact h
    · rw [a,b]; exact h.symm
  have turn (k : ℕ) (f : Slice W) : p (point ((follow W)^[k] f,false)) = p (point (f,false)) := by
    induction k with
    | zero => rfl
    | succ k ih => rw [iterate_succ_apply',← point_follow,← along,ih]
  have poly (f : Slice W) : p (point (f,false)) = p (point (o f.1,false)) := by
    rw [← turn f.2.val (o f.1),follow_iterate]
    refine congrArg (fun g => p (point (g,false))) (congrArg (Sigma.mk f.1) (Fin.ext ?_))
    change f.2.val = (0+f.2.val)%_
    rw [zero_add,Nat.mod_eq_of_lt f.2.isLt]
  have q := spread W (fun i => p (point (o i,false))) fun f g h => by
    rw [← poly f,← poly g]
    rcases point_glue h with ⟨a,_⟩ | ⟨a,_⟩
    · rw [a]
    · rw [a,← along]
  obtain ⟨f,rfl⟩ := point_onto x
  obtain ⟨g,rfl⟩ := point_onto y
  rw [poly f,poly g]
  exact propext (q _ _)

lemma sides_dual [PreconnectedSpace (Pasted W)] (hW : W ≠ [])
    (two : ∀ f : Slice W, (univ.filter fun g => lab W g = lab W f).card ≤ 2) :
    Spans (sidesOf (W := W)) univ := by
  refine ⟨⟨inner ⟨0,List.length_pos_iff.mpr hW⟩⟩,fun x y p hp => ?_⟩
  have q := spread W (fun i => p (inner i)) fun f g h => by
    have k := hp (border f) (mem_univ _)
    by_cases e : f = g
    · rw [e]
    have hf : lab W f = lab W (rep (border f)) := (rep_lab (border f)).symm
    change p (inner _) = p (across _) at k
    by_cases r : f = rep (border f)
    · rw [(across_two two (fun c => e (r.trans c.symm)) (h.symm.trans hf)).1,← r] at k
      exact iff_of_eq k
    · have a := across_two two r hf
      have m : g ∈ univ.filter fun g => lab W g = (border f).1 := mem_filter.mpr ⟨mem_univ _,h.symm⟩
      rw [a.2] at m
      have s := (mem_insert.mp m).resolve_right fun c => e (mem_singleton.mp c).symm
      rw [a.1,← s] at k
      exact (iff_of_eq k).symm
  have all (x : Region W) : ∃ i, p x = p (inner i) := by
    obtain ⟨_ | i,hx⟩ := x
    · obtain ⟨f,hf⟩ := hx rfl
      have k : p (inner _) = p (across _) := hp (border f) (mem_univ _)
      have r : f = rep (border f) := (hf _ (rep_lab (border f))).symm
      have n : ¬ ∃ g, g ≠ rep (border f) ∧ lab W g = lab W (rep (border f)) := fun ⟨g,n,e⟩ =>
        n ((hf g (e.trans (rep_lab (border f)))).trans r)
      rw [across,dif_neg n] at k
      exact ⟨_,k.symm⟩
    · exact ⟨i,rfl⟩
  obtain ⟨i,hi⟩ := all x
  obtain ⟨j,hj⟩ := all y
  rw [hi,hj]
  exact propext (q i j)

/-- The incidences of a pile of polygons glued to a connected surface. -/
def regions [PreconnectedSpace (Pasted W)] (hW : W ≠ []) (ne : ∀ w ∈ W, w ≠ [])
    (two : ∀ f : Slice W, (univ.filter fun g => lab W g = lab W f).card ≤ 2) :
    RegionData (Junction W) (Border W) (Region W) where
  vertex := ends
  country := sidesOf
  primal := ends_primal hW ne
  dual := sides_dual hW two
  circuit := fun x p c hc h => by
    by_contra no
    push Not at no
    have s := single_sum two x fun v => if p v then 1 else 0
    rw [sum_eq_single_of_mem c (mem_filter.mpr ⟨mem_univ _,hc⟩) fun d hd n => by
      by_contra k
      exact ends_change.mp k (no d n (mem_filter.mp hd).2)] at s
    exact ends_change.mpr h s

end Countries
end
end Kinsey.TopologyOfSurfaces.Chapter05
