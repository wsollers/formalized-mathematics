import Kinsey.TopologyOfSurfaces.Chapter04.Reversals
import Kinsey.TopologyOfSurfaces.Chapter04.SphereSums
import Kinsey.TopologyOfSurfaces.Chapter05.SurfaceRims

/-!
The connected sum of two closed connected surfaces, read off from their standard types. Two
orientable surfaces add their handles, two nonorientable surfaces add their projective planes,
and a handle counts as two projective planes as soon as one projective plane is present.
-/
namespace Kinsey.TopologyOfSurfaces.Chapter04
open Chapter03 Set Metric

/-- Removing an open disc does not disconnect a surface. -/
lemma rest_connected {X : Type*} [TopologicalSpace X] [T2Space X] [ConnectedSpace X]
    (p : Patch X) : ConnectedSpace p.rest := by
  have cR : IsClosed p.coreᶜ := p.openCore.isClosed_compl
  have none (t : Set p.rest) (ht : IsClopen t) (off : ∀ z, p.edge z ∉ t) : t = ∅ := by
    have cl : IsClosed (Subtype.val '' t) := cR.isClosedEmbedding_subtypeVal.isClosedMap _ ht.1
    have op : IsOpen (Subtype.val '' t) := by
      obtain ⟨O,oO,hO⟩ := isOpen_induced_iff.mp ht.2
      have : Subtype.val '' t = O ∩ (range p.map)ᶜ := by
        ext x
        constructor
        · rintro ⟨y,hy,rfl⟩
          refine ⟨by rw [← hO] at hy; exact hy,?_⟩
          rintro ⟨z,hz⟩
          rcases (mem_closedBall_zero_iff.mp z.property).eq_or_lt with n | n
          · obtain ⟨u,rfl⟩ := rim_of n
            exact off u (by rwa [show p.edge u = y from Subtype.ext hz])
          · exact y.property ⟨z,n,hz⟩
        · rintro ⟨hx,k⟩
          exact ⟨⟨x,fun h => k (p.core_range h)⟩,by rw [← hO]; exact hx,rfl⟩
      rw [this]
      exact oO.inter (isCompact_range p.embedding.continuous).isClosed.isOpen_compl
    rcases isClopen_iff.mp ⟨cl,op⟩ with h | h
    · exact image_eq_empty.mp h
    · obtain ⟨y,_,hy⟩ := h.ge (mem_univ (p.map ⟨0,by simp⟩))
      exact absurd ⟨⟨0,by simp⟩,by simp,hy.symm⟩ y.property
  have pre : PreconnectedSpace p.rest := by
    refine preconnectedSpace_iff_clopen.mpr fun s hs => ?_
    have c : IsClopen (p.edge ⁻¹' s) := hs.preimage p.edge_cont
    rcases isClopen_iff.mp c with h | h
    · exact .inl (none s hs fun z hz => h.le hz)
    · exact .inr (compl_empty_iff.mp (none sᶜ hs.compl fun z hz => hz (h.ge (mem_univ z))))
  exact ⟨⟨p.edge 1⟩⟩

lemma sum_connected {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [ConnectedSpace X]
    [ConnectedSpace Y] (hX : Surface X) (hY : Surface Y) (p : Patch X) (q : Patch Y)
    (φ : Circle ≃ₜ Circle) : ConnectedSpace (ConnectedSum hX hY p q φ) := by
  have := hX.1
  have := hY.1
  have := rest_connected p
  have := rest_connected q
  have s := summed hX hY p q φ
  have u : range (fun x : p.rest => (Quotient.mk _ (.inl x) : ConnectedSum hX hY p q φ)) ∪
      range (fun y : q.rest => (Quotient.mk _ (.inr y) : ConnectedSum hX hY p q φ)) = univ := by
    refine eq_univ_of_forall fun g => ?_
    obtain ⟨x | y,rfl⟩ := s.quot.surjective g
    · exact .inl ⟨x,rfl⟩
    · exact .inr ⟨y,rfl⟩
  have k : (Quotient.mk _ (.inl (p.edge 1)) : ConnectedSum hX hY p q φ) =
      Quotient.mk _ (.inr (q.edge (φ 1))) := (s.fib _ _).mpr (.inr (.inl ⟨1,rfl,rfl⟩))
  have meet : (range (fun x : p.rest => (Quotient.mk _ (.inl x) : ConnectedSum hX hY p q φ)) ∩
      range (fun y : q.rest => (Quotient.mk _ (.inr y) : ConnectedSum hX hY p q φ))).Nonempty :=
    ⟨_,mem_range_self (p.edge 1),⟨q.edge (φ 1),k.symm⟩⟩
  have c := (isPreconnected_range (s.quot.continuous.comp continuous_inl)).union' meet
    (isPreconnected_range (s.quot.continuous.comp continuous_inr))
  exact @ConnectedSpace.mk _ _ ⟨u ▸ c⟩ ⟨Quotient.mk _ (.inl (p.edge 1))⟩

lemma iterated_reversible {A : Type} [TopologicalSpace A] [ConnectedSpace A] (rA : Reversible A)
    {n : ℕ} {X : Type} [t : TopologicalSpace X] (h : IteratedSum A n X) :
    ConnectedSpace X ∧ Reversible X := by
  induction h with
  | one e => exact ⟨e.symm.surjective.connectedSpace e.symm.continuous,rA.congr e.symm⟩
  | add _ h ha p q φ e ih =>
    obtain ⟨c,r⟩ := ih
    have := sum_connected h ha p q φ
    exact ⟨e.symm.surjective.connectedSpace e.symm.continuous,
      (Reversible.sum h ha r rA p q φ).congr e.symm⟩

instance : ConnectedSpace Torus := by
  obtain ⟨e⟩ := Words.handle_word 0
  have := Words.one_connected (handle 0)
  exact e.surjective.connectedSpace e.continuous

instance plane_connected : ConnectedSpace ProjectivePlane := by
  obtain ⟨e⟩ := Words.plane_word 0
  have := Words.one_connected [⟨0,true⟩,⟨0,true⟩]
  exact e.surjective.connectedSpace e.continuous

lemma Standard.reversible {X : Type} [TopologicalSpace X] (h : Standard X) : Reversible X := by
  rcases h with ⟨⟨e⟩⟩ | ⟨n,_,h⟩ | ⟨n,_,h⟩
  · exact sphere_reversible.congr e.symm
  · exact (iterated_reversible torus_reversible h).2
  · exact (iterated_reversible plane_reversible h).2

/-- One known sum of two surfaces gives every sum of them, whatever the discs and the gluing. -/
lemma SumOf.every {X Y X' Y' S : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace X'] [TopologicalSpace Y'] [TopologicalSpace S] [ConnectedSpace X]
    [ConnectedSpace Y] (hX : Surface X) (hY : Surface Y) (r : Reversible Y) (s : SumOf X' Y' S)
    (e : X ≃ₜ X') (f : Y ≃ₜ Y') (p : Patch X) (q : Patch Y) (φ : Circle ≃ₜ Circle) :
    Nonempty (ConnectedSum hX hY p q φ ≃ₜ S) := by
  obtain ⟨hX',hY',p',q',φ',⟨g⟩⟩ := s
  obtain ⟨k⟩ := sum_unique hX hY hX' hY' (r.flexible hY) e f p q φ p' q' φ'
  exact ⟨k.trans g.symm⟩

namespace Words

/-- `n` handles whose labels start at `k`. -/
def gripsFrom (k n : ℕ) : Word := grips ((List.range n).map fun i => (k+2*i,k+2*i+1))
/-- `n` doubled letters whose labels start at `k`. -/
def twinsFrom (k n : ℕ) : Word := twins ((List.range n).map (k + ·))

lemma gripsFrom_zero (n : ℕ) : gripsFrom 0 n = HandleWord n := by
  rw [handle_grips,gripsFrom]; simp only [zero_add]

lemma twinsFrom_zero (n : ℕ) : twinsFrom 0 n = CrosscapWord n := by
  rw [CrosscapWord,figure_4_31,twinsFrom,twins,List.flatMap_map]; simp only [zero_add]

lemma gripsFrom_succ (k n : ℕ) : gripsFrom k (n+1) =
    [Mark.mk k true,Mark.mk (k+1) true,Mark.mk k false,Mark.mk (k+1) false] ++ gripsFrom (k+2) n := by
  rw [gripsFrom,List.range_succ_eq_map,List.map_cons,grips_cons,List.map_map,gripsFrom]
  have : ((fun i => (k+2*i,k+2*i+1)) ∘ Nat.succ) = fun i => (k+2+2*i,k+2+2*i+1) := by
    funext i; simp only [Function.comp_apply,Prod.mk.injEq]; omega
  rw [this]; rfl

lemma twinsFrom_succ (k n : ℕ) : twinsFrom k (n+1) =
    [Mark.mk k true,Mark.mk k true] ++ twinsFrom (k+1) n := by
  rw [twinsFrom,List.range_succ_eq_map,List.map_cons,twins_cons,List.map_map,twinsFrom]
  have : ((k + ·) ∘ Nat.succ) = (k + 1 + ·) := by
    funext i; simp only [Function.comp_apply]; omega
  rw [this]; rfl

lemma gripsFrom_tally (n : ℕ) : ∀ k a, tally a (gripsFrom k n) =
    if k ≤ a ∧ a < k+2*n then 2 else 0 := by
  induction n with
  | zero => intro k a; rw [if_neg (by omega)]; rfl
  | succ n ih =>
    intro k a
    rw [gripsFrom_succ,tally_append,ih,tally_cons,tally_cons,tally_cons,tally_cons,tally_nil]
    split_ifs <;> omega

lemma twinsFrom_tally (n : ℕ) : ∀ k a, tally a (twinsFrom k n) =
    if k ≤ a ∧ a < k+n then 2 else 0 := by
  induction n with
  | zero => intro k a; rw [if_neg (by omega)]; rfl
  | succ n ih =>
    intro k a
    rw [twinsFrom_succ,tally_append,ih,tally_cons,tally_cons,tally_nil]
    split_ifs <;> omega

lemma apart_of {v w : Word} (h : ∀ a, tally a v = 0 ∨ tally a w = 0) :
    ∀ m ∈ v, Free m.label w := fun m hm => by
  refine free_tally.mpr ((h m.label).resolve_left fun z => ?_)
  exact free_tally.mpr z m hm rfl

/-- A torus block passes over a neighbouring block, whatever surrounds them. -/
lemma handle_slide {a b : ℕ} (ab : a ≠ b) {P Q V : Word} (aP : Free a P) (bP : Free b P)
    (aQ : Free a Q) (bQ : Free b Q) (aV : Free a V) (bV : Free b V) :
    Same [P ++ Q ++ [Mark.mk a true,Mark.mk b true,Mark.mk a false,Mark.mk b false] ++ V]
      [P ++ [Mark.mk a true,Mark.mk b true,Mark.mk a false,Mark.mk b false] ++ Q ++ V] := by
  have k1 := cyc (P ++ Q ++ [Mark.mk a true,Mark.mk b true,Mark.mk a false,Mark.mk b false]) V
  have k2 := handle_past ab (X := V ++ P) (Y := Q) (free_append.mpr ⟨aV,aP⟩)
    (free_append.mpr ⟨bV,bP⟩) aQ bQ
  have k3 := cyc Q (V ++ P ++ [Mark.mk a true,Mark.mk b true,Mark.mk a false,Mark.mk b false])
  have k4 := cyc V (P ++ [Mark.mk a true,Mark.mk b true,Mark.mk a false,Mark.mk b false] ++ Q)
  simp only [List.append_assoc] at *
  exact k1.trans (k2.trans (k3.trans k4))

/-- A row of torus blocks can be released from between two opposing sides. -/
lemma grips_unwind (n : ℕ) : ∀ k, Unwinds (gripsFrom k (n+1)) := by
  induction n with
  | zero =>
    intro k U c cU cv vU
    have e : gripsFrom k (0+1) =
      [Mark.mk k true,Mark.mk (k+1) true,Mark.mk k false,Mark.mk (k+1) false] := gripsFrom_succ k 0
    rw [e] at cv vU ⊢
    exact unwind (by simp) (cv ⟨k,true⟩ (by simp)) (cv ⟨k+1,true⟩ (by simp))
      (vU ⟨k,true⟩ (by simp)) (vU ⟨k+1,true⟩ (by simp)) cU (by simp) (by simp) (by simp)
  | succ n ih =>
    intro k U c cU cv vU
    rw [gripsFrom_succ] at cv vU ⊢
    obtain ⟨c1,c2⟩ := free_append.mp cv
    have kc : k ≠ c := c1 ⟨k,true⟩ (by simp)
    have kc' : k+1 ≠ c := c1 ⟨k+1,true⟩ (by simp)
    have kU : Free k U := vU ⟨k,true⟩ (by simp)
    have kU' : Free (k+1) U := vU ⟨k+1,true⟩ (by simp)
    have f0 : Free k (gripsFrom (k+2) (n+1)) :=
      free_tally.mpr (by rw [gripsFrom_tally,if_neg (by omega)])
    have f1 : Free (k+1) (gripsFrom (k+2) (n+1)) :=
      free_tally.mpr (by rw [gripsFrom_tally,if_neg (by omega)])
    have k1 := handle_slide (a := k) (b := k+1) (by omega) (P := U) (Q := [Mark.mk c true])
      (V := gripsFrom (k+2) (n+1) ++ [Mark.mk c false]) kU kU' (free_single.mpr kc.symm)
      (free_single.mpr kc'.symm) (free_append.mpr ⟨f0,free_single.mpr kc.symm⟩)
      (free_append.mpr ⟨f1,free_single.mpr kc'.symm⟩)
    have k2 := ih (k+2) (U ++ [Mark.mk k true,Mark.mk (k+1) true,Mark.mk k false,Mark.mk (k+1) false])
      c (free_append.mpr ⟨cU,c1⟩) c2 (fun m hm => by
        have h1 := vU m (List.mem_append_right _ hm)
        have h2 : m.label ≠ k := f0 m hm
        have h3 : m.label ≠ k+1 := f1 m hm
        simp only [free_append,free_cons,free_nil,and_true]
        exact ⟨h1,h2.symm,h3.symm,h2.symm,h3.symm⟩)
    simp only [List.append_assoc,List.cons_append,List.nil_append] at *
    exact k1.trans k2

lemma gripsFrom_same (k n : ℕ) : Same [gripsFrom k n] [HandleWord n] := by
  have := grips_same (h := (List.range n).map fun i => (k+2*i,k+2*i+1)) fun a => by
    change tally a (gripsFrom k n) = 0 ∨ tally a (gripsFrom k n) = 2
    rw [gripsFrom_tally]; split_ifs <;> simp
  rwa [List.length_map,List.length_range] at this

lemma twinsFrom_paired (k n : ℕ) : Paired (twinsFrom k n) := fun a => by
  rw [twinsFrom_tally]; split_ifs <;> simp

lemma twinsFrom_same (k n : ℕ) : Same [twinsFrom k n] [CrosscapWord n] := by
  have := twins_same (twinsFrom_paired k n)
  rwa [List.length_map,List.length_range] at this

lemma gripsFrom_ne (k n : ℕ) : gripsFrom k (n+1) ≠ [] := by rw [gripsFrom_succ]; simp
lemma twinsFrom_ne (k n : ℕ) : twinsFrom k (n+1) ≠ [] := by rw [twinsFrom_succ]; simp

lemma twinsFrom_unwind (k n : ℕ) : Unwinds (twinsFrom k (n+1)) :=
  twins_unwind (by simp) (List.nodup_range.map (fun _ _ h => by simpa using h))

lemma handle_join (m n : ℕ) : HandleWord m ++ gripsFrom (2*m) n = HandleWord (m+n) := by
  rw [← gripsFrom_zero,← gripsFrom_zero]
  simp only [gripsFrom]
  rw [List.range_add,List.map_append,grips_append,List.map_map]
  congr 2
  refine List.map_congr_left fun i _ => ?_
  simp only [Function.comp_apply,Prod.mk.injEq]; omega

lemma crosscap_join (m n : ℕ) : CrosscapWord m ++ twinsFrom m n = CrosscapWord (m+n) := by
  rw [← twinsFrom_zero,← twinsFrom_zero]
  simp only [twinsFrom]
  rw [List.range_add,List.map_append,twins,twins,twins,List.flatMap_append,List.map_map]
  congr 2
  refine List.map_congr_left fun i _ => ?_
  simp

lemma mixed_join (m n : ℕ) :
    Same [HandleWord m ++ twinsFrom (2*m) (n+1)] [CrosscapWord (2*m+(n+1))] := by
  have hp : Paired (gripsFrom 0 m ++ twinsFrom (2*m) (n+1)) := fun a => by
    rw [tally_append,gripsFrom_tally,twinsFrom_tally]; split_ifs <;> omega
  obtain ⟨t,l,p,s⟩ := convert _ _ (by simp) hp
  rw [← gripsFrom_zero]
  have k := twins_same p
  rw [l,List.length_map,List.length_map,List.length_range,List.length_range] at k
  exact s.trans k

lemma handles_add (m n : ℕ) : SumOf (Pasted [HandleWord (m+1)]) (Pasted [HandleWord (n+1)])
    (Pasted [HandleWord (m+1+(n+1))]) := by
  obtain ⟨f⟩ := gripsFrom_same (2*(m+1)) (n+1)
  rw [← handle_join (m+1)]
  refine word_sum (handle_ne m) (gripsFrom_ne _ n) (apart_of fun a => ?_) (grips_unwind n _)
    (.refl _) f (handles m).1 (handles n).1
  rw [← gripsFrom_zero,gripsFrom_tally,gripsFrom_tally]; split_ifs <;> omega

lemma crosscaps_add (m n : ℕ) : SumOf (Pasted [CrosscapWord (m+1)]) (Pasted [CrosscapWord (n+1)])
    (Pasted [CrosscapWord (m+1+(n+1))]) := by
  obtain ⟨f⟩ := twinsFrom_same (m+1) (n+1)
  rw [← crosscap_join (m+1)]
  refine word_sum (crosscap_ne m) (twinsFrom_ne _ n) (apart_of fun a => ?_) (twinsFrom_unwind _ n)
    (.refl _) f (crosscaps m).1 (crosscaps n).1
  rw [← twinsFrom_zero,twinsFrom_tally,twinsFrom_tally]; split_ifs <;> omega

lemma mixed_add (m n : ℕ) : SumOf (Pasted [HandleWord (m+1)]) (Pasted [CrosscapWord (n+1)])
    (Pasted [CrosscapWord (2*(m+1)+(n+1))]) := by
  obtain ⟨f⟩ := twinsFrom_same (2*(m+1)) (n+1)
  obtain ⟨g⟩ := mixed_join (m+1) n
  refine (word_sum (handle_ne m) (twinsFrom_ne _ n) (apart_of fun a => ?_) (twinsFrom_unwind _ n)
    (.refl _) f (handles m).1 (crosscaps n).1).congr g.symm
  rw [← gripsFrom_zero,gripsFrom_tally,twinsFrom_tally]; split_ifs <;> omega

end Words
end Kinsey.TopologyOfSurfaces.Chapter04

namespace Kinsey.TopologyOfSurfaces.Chapter05
open Chapter03 Chapter04 Chapter04.Words Set

/-- The standard type of the connected sum of closed surfaces of types `a` and `b`. -/
def Normal.add (a b : Normal) : Normal where
  twisted := a.twisted || b.twisted
  genus := if a.twisted = b.twisted then a.genus+b.genus else
    if a.twisted then a.genus+2*b.genus else 2*a.genus+b.genus
  holes := 0
  positive h := by
    have ha := a.positive
    have hb := b.positive
    cases hs : a.twisted <;> cases ht : b.twisted <;> simp [hs,ht] at * <;> omega

lemma Normal.add_comm (a b : Normal) : a.add b = b.add a := by
  cases a with | mk s g i hs => cases b with | mk t h j ht =>
  cases s <;> cases t <;> simp [Normal.add] <;> omega

lemma Normal.add_chi {a b : Normal} (ha : a.holes = 0) (hb : b.holes = 0) :
    (a.add b).chi = a.chi + b.chi - 2 := by
  cases a with | mk s g i hs => cases b with | mk t h j ht =>
  change i = 0 at ha
  change j = 0 at hb
  subst ha hb
  cases s <;> cases t <;> simp [Normal.add,Normal.chi] <;> ring

/-- A disc of the unit sphere. -/
noncomputable def sphere_patch : Patch Chapter02.UnitTwoSphere :=
  carry globeCoordinates (capPatch 1 (one_pow 2))

/-- The connected sum of two closed connected surfaces has the standard type given by
`Normal.add`, whichever discs are removed and however the rims are matched. -/
theorem sum_type {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace X]
    [CompactSpace Y] [ConnectedSpace X] [ConnectedSpace Y] (hX : Surface X) (hY : Surface Y)
    {a b : Normal} (ha : a.holes = 0) (hb : b.holes = 0) (e : X ≃ₜ Pasted [a.word])
    (f : Y ≃ₜ Pasted [b.word]) (p : Patch X) (q : Patch Y) (φ : Circle ≃ₜ Circle) :
    Nonempty (ConnectedSum hX hY p q φ ≃ₜ Pasted [(a.add b).word]) := by
  have rX := (theorem_4_14_corrected hX).reversible
  have rY := (theorem_4_14_corrected hY).reversible
  cases a with | mk s g i hs => cases b with | mk t h j ht =>
  have ball {Z W : Type} [TopologicalSpace Z] [TopologicalSpace W] [ConnectedSpace Z]
      [ConnectedSpace W] (hZ : Surface Z) (hW : Surface W) (k : ℕ) (pos)
      (e : W ≃ₜ Pasted [(⟨false,0,k,pos⟩ : Normal).word]) (p : Patch Z) (q : Patch W) (φ) :
      Nonempty (ConnectedSum hZ hW p q φ ≃ₜ Z) := by
    obtain ⟨u⟩ := sphere_named k pos
    obtain ⟨v⟩ := exercise_4_7_arbitrary hZ p sphere_patch (.refl _)
    exact SumOf.every hZ hW (sphere_reversible.congr (e.trans u).symm)
      ⟨hZ,p071_l13,p,sphere_patch,.refl _,⟨v.symm⟩⟩ (.refl _) ((e.trans u).trans globeCoordinates)
      p q φ
  rcases s with _ | _ <;> rcases t with _ | _
  · rcases g with _ | g
    · obtain ⟨u⟩ := sum_comm hX hY p q φ
      obtain ⟨v⟩ := ball hY hX i hs e q p φ.symm
      have : (Normal.add ⟨false,0,i,hs⟩ ⟨false,h,j,ht⟩).word = (⟨false,h,j,ht⟩ : Normal).word := by
        simp [Normal.add,Normal.word]
      rw [this]; exact ⟨(u.trans v).trans f⟩
    rcases h with _ | h
    · obtain ⟨v⟩ := ball hX hY j ht f p q φ
      have : (Normal.add ⟨false,g+1,i,hs⟩ ⟨false,0,j,ht⟩).word = (⟨false,g+1,i,hs⟩ : Normal).word := by
        simp [Normal.add,Normal.word]
      rw [this]; exact ⟨v.trans e⟩
    · exact (handles_add g h).every hX hY rY e f p q φ
  · rcases h with _ | h
    · exact absurd (ht rfl) (lt_irrefl _)
    rcases g with _ | g
    · obtain ⟨u⟩ := sum_comm hX hY p q φ
      obtain ⟨v⟩ := ball hY hX i hs e q p φ.symm
      have : (Normal.add ⟨false,0,i,hs⟩ ⟨true,h+1,j,ht⟩).word = (⟨true,h+1,j,ht⟩ : Normal).word := by
        simp [Normal.add,Normal.word]
      rw [this]; exact ⟨(u.trans v).trans f⟩
    · exact (mixed_add g h).every hX hY rY e f p q φ
  · rcases g with _ | g
    · exact absurd (hs rfl) (lt_irrefl _)
    rcases h with _ | h
    · obtain ⟨v⟩ := ball hX hY j ht f p q φ
      have : (Normal.add ⟨true,g+1,i,hs⟩ ⟨false,0,j,ht⟩).word = (⟨true,g+1,i,hs⟩ : Normal).word := by
        simp [Normal.add,Normal.word]
      rw [this]; exact ⟨v.trans e⟩
    · obtain ⟨u⟩ := sum_comm hX hY p q φ
      obtain ⟨v⟩ := (mixed_add h g).every hY hX rX f e q p φ.symm
      rw [Normal.add_comm]
      exact ⟨u.trans v⟩
  · rcases g with _ | g
    · exact absurd (hs rfl) (lt_irrefl _)
    rcases h with _ | h
    · exact absurd (ht rfl) (lt_irrefl _)
    exact (crosscaps_add g h).every hX hY rY e f p q φ

end Kinsey.TopologyOfSurfaces.Chapter05
