import Kinsey.TopologyOfSurfaces.Chapter05.SlimBorders
import Kinsey.TopologyOfSurfaces.Chapter05.PastedFlags

/-! The corners at a junction, and the removal of a side that ends where fewer than three corners come
together. -/

namespace Kinsey.TopologyOfSurfaces.Chapter05.Seven
open Set Chapter04 Chapter04.Words

section Signs
variable {a b : ℕ} (ab : a ≠ b) (s t : Bool)

/-- Turn the arrows of two labels to the standard direction. -/
def level (a b : ℕ) (s t : Bool) (c : ℕ) : Bool := if c = a then s else if c = b then t else true

lemma level_free {w : Word} (ha : Free a w) (hb : Free b w) :
    w.map (paint (Equiv.refl ℕ) (level a b s t)) = w :=
  paint_free fun m hm => ⟨rfl,by rw [level,if_neg (ha m hm),if_neg (hb m hm)]⟩

lemma level_all {S : List Word} (ha : ∀ w ∈ S, Free a w) (hb : ∀ w ∈ S, Free b w) :
    S.map (List.map (paint (Equiv.refl ℕ) (level a b s t))) = S :=
  (List.map_congr_left fun w hw => level_free s t (ha w hw) (hb w hw)).trans (List.map_id S)

lemma level_first : paint (Equiv.refl ℕ) (level a b s t) (Mark.mk a s) = Mark.mk a true := by
  simp [paint,level]
lemma level_first' : paint (Equiv.refl ℕ) (level a b s t) (Mark.mk a !s) = Mark.mk a false := by
  simp [paint,level]
include ab in
lemma level_second : paint (Equiv.refl ℕ) (level a b s t) (Mark.mk b t) = Mark.mk b true := by
  simp [paint,level,ab.symm]
include ab in
lemma level_second' : paint (Equiv.refl ℕ) (level a b s t) (Mark.mk b !t) = Mark.mk b false := by
  simp [paint,level,ab.symm]

include ab in
lemma pair_slims {U T : Word} {S : List Word} (ne : U ≠ [])
    (aU : Free a U) (bU : Free b U) (aT : Free a T) (bT : Free b T)
    (aS : ∀ w ∈ S, Free a w) (bS : ∀ w ∈ S, Free b w) :
    Slims b ((Mark.mk a s :: Mark.mk b t :: U) :: (Mark.mk b (!t) :: Mark.mk a (!s) :: T) :: S) := by
  apply Slims.signs (level a b s t)
  simp only [List.map_cons,level_free s t aU bU,level_free s t aT bT,level_all s t aS bS,
    level_first,level_first',level_second ab,level_second' ab]
  refine Slims.perm ?_ (.swap _ _ _)
  refine Slims.roll (A := [_,_]) (Slims.perm ?_ (.swap _ _ _))
  exact pair_plain ab ne aU bU aT bT aS bS

include ab in
lemma twice_slims {P Q : Word} {S : List Word}
    (aP : Free a P) (bP : Free b P) (aQ : Free a Q) (bQ : Free b Q)
    (aS : ∀ w ∈ S, Free a w) (bS : ∀ w ∈ S, Free b w) :
    Slims b ((Mark.mk a s :: Mark.mk b t :: (P ++ Mark.mk b (!t) :: Mark.mk a (!s) :: Q)) :: S) := by
  apply Slims.signs (level a b s t)
  simp only [List.map_cons,List.map_append,level_free s t aP bP,level_free s t aQ bQ,level_all s t aS bS,
    level_first,level_first',level_second ab,level_second' ab]
  simpa using twice_plain ab aP bP aQ bQ aS bS

include ab in
lemma again_slims {P Q : Word} {S : List Word}
    (aP : Free a P) (bP : Free b P) (aQ : Free a Q) (bQ : Free b Q)
    (aS : ∀ w ∈ S, Free a w) (bS : ∀ w ∈ S, Free b w) :
    Slims b ((Mark.mk a s :: Mark.mk b t :: (P ++ Mark.mk a s :: Mark.mk b t :: Q)) :: S) := by
  apply Slims.signs (level a b s t)
  simp only [List.map_cons,List.map_append,level_free s t aP bP,level_free s t aQ bQ,level_all s t aS bS,
    level_first,level_second ab]
  simpa using again_plain ab aP bP aQ bQ aS bS

omit ab in
lemma fold_slims {U : Word} {S : List Word} (ne : U ≠ []) (bU : Free b U) (bS : ∀ w ∈ S, Free b w) :
    Slims b ((Mark.mk b t :: Mark.mk b (!t) :: U) :: S) := by
  refine Slims.roll (A := [_,_]) ?_
  have e : (drop b (U ++ [Mark.mk b t,Mark.mk b !t])) = U := by
    simp [drop_append,drop_cons,drop_nil,drop_free bU]
  change Same _ (_ :: _)
  rw [drop_all bS,e]
  cases t
  · exact zip_back ne bU bS
  · exact zip ne bU bS
end Signs

lemma Slims.rotate {b k : ℕ} {w : Word} {R : List Word} (h : Slims b (w.rotate k::R)) : Slims b (w::R) := by
  rcases eq_or_ne w [] with rfl | n
  · simpa using h
  rw [← List.rotate_mod,List.rotate_eq_drop_append_take
    (Nat.mod_lt _ (List.length_pos_iff.mpr n)).le] at h
  have := h.roll
  rwa [List.take_append_drop] at this

lemma tally_rotate (a k : ℕ) (w : Word) : tally a (w.rotate k) = tally a w :=
  ((List.rotate_perm w k).map _).count_eq a

variable {W : List Word}

/-- Read a polygon from a chosen side on. -/
lemma read_on (f : Slice W) (two : 2 ≤ (W.get f.1).length) :
    ∃ U, (W.get f.1).rotate f.2 = letter W f :: letter W (follow W f) :: U := by
  obtain ⟨j,k⟩ := f
  change 2 ≤ (W.get j).length at two
  have l : ((W.get j).rotate k).length = (W.get j).length := List.length_rotate ..
  have z : 0 < ((W.get j).rotate k).length := by omega
  have o : 1 < ((W.get j).rotate k).length := by omega
  refine ⟨((W.get j).rotate k).drop 2,?_⟩
  have e := List.drop_eq_getElem_cons z
  rw [List.drop_zero,List.drop_eq_getElem_cons o] at e
  refine e.trans ?_
  congr 1
  · rw [List.getElem_rotate]
    change _ = (W.get j)[k.val]
    congr 1
    rw [zero_add]; exact Nat.mod_eq_of_lt k.isLt
  · congr 1
    rw [List.getElem_rotate]
    change _ = (W.get j)[(k.val+1)%(W.get j).length]'(Nat.mod_lt _ (by omega))
    congr 2
    exact add_comm ..

lemma steps_between {n p q : ℕ} (hp : p < n) (hq : q < n) (v1 : q ≠ p) (v2 : q ≠ (p+1)%n) (v3 : (q+1)%n ≠ p) :
    ∃ k, 2 ≤ k ∧ k+1 < n ∧ (k+p)%n = q ∧ (k+1+p)%n = (q+1)%n := by
  rcases lt_or_gt_of_ne v1 with h | h
  · refine ⟨n+q-p,?_,?_,?_,?_⟩
    · by_contra c
      have : p = n-1 ∧ q = 0 := by omega
      exact v2 (by rw [this.1,this.2,Nat.sub_add_cancel (by omega),Nat.mod_self])
    · by_contra c
      exact v3 (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
    · rw [show n+q-p+p = q+n by omega,Nat.add_mod_right,Nat.mod_eq_of_lt hq]
    · rw [show n+q-p+1+p = q+1+n by omega,Nat.add_mod_right]
  · refine ⟨q-p,?_,?_,?_,?_⟩
    · by_contra c
      exact v2 (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
    · by_contra c
      have : q = n-1 ∧ p = 0 := by omega
      exact v3 (by rw [this.1,this.2,Nat.sub_add_cancel (by omega),Nat.mod_self])
    · rw [show q-p+p = q by omega,Nat.mod_eq_of_lt hq]
    · rw [show q-p+1+p = q+1 by omega]

/-- Read a polygon from a chosen side on, stopping at another place. -/
lemma read_both (f g : Slice W) (e : f.1 = g.1) (n1 : g ≠ f) (n2 : g ≠ follow W f) (n3 : follow W g ≠ f) :
    ∃ P Q, (W.get f.1).rotate f.2 = letter W f :: letter W (follow W f) ::
      (P ++ letter W g :: letter W (follow W g) :: Q) := by
  obtain ⟨j,p⟩ := f
  obtain ⟨j',q⟩ := g
  change j = j' at e
  subst e
  have hp := p.isLt
  have hq := q.isLt
  have v1 : q.val ≠ p.val := fun h => n1 (congrArg (Sigma.mk j) (Fin.ext h))
  have v2 : q.val ≠ (p.val+1)%(W.get j).length := fun h => n2 (congrArg (Sigma.mk j) (Fin.ext h))
  have v3 : (q.val+1)%(W.get j).length ≠ p.val := fun h => n3 (congrArg (Sigma.mk j) (Fin.ext h))
  obtain ⟨k,k2,kn,kq,kq'⟩ : ∃ k, 2 ≤ k ∧ k+1 < (W.get j).length ∧ (k+p.val)%(W.get j).length = q.val ∧
      (k+1+p.val)%(W.get j).length = (q.val+1)%(W.get j).length := steps_between hp hq v1 v2 v3
  have l : ((W.get j).rotate p).length = (W.get j).length := List.length_rotate ..
  have z : 0 < ((W.get j).rotate p).length := by omega
  have o : 1 < ((W.get j).rotate p).length := by omega
  have k0 : k < ((W.get j).rotate p).length := by omega
  have k1 : k+1 < ((W.get j).rotate p).length := by omega
  have at' (m : ℕ) (hm : m < ((W.get j).rotate p).length) (r : Fin (W.get j).length)
      (h : (m+p.val)%(W.get j).length = r.val) : ((W.get j).rotate p)[m] = (W.get j).get r := by
    rw [List.getElem_rotate]
    change _ = (W.get j)[r.val]
    congr 1
  have e := List.drop_eq_getElem_cons z
  rw [List.drop_zero,List.drop_eq_getElem_cons o] at e
  have d : ((W.get j).rotate p).drop 2 = (((W.get j).rotate p).drop 2).take (k-2) ++
      ((W.get j).rotate p)[k] :: ((W.get j).rotate p)[k+1] :: ((W.get j).rotate p).drop (k+2) := by
    conv_lhs => rw [← List.take_append_drop (k-2) (((W.get j).rotate p).drop 2)]
    congr 1
    rw [List.drop_drop,show 2+(k-2) = k by omega,List.drop_eq_getElem_cons k0,List.drop_eq_getElem_cons k1]
  refine ⟨(((W.get j).rotate p).drop 2).take (k-2),((W.get j).rotate p).drop (k+2),?_⟩
  refine (e.trans (congrArg (fun z => ((W.get j).rotate p)[0] :: ((W.get j).rotate p)[1] :: z) d)).trans ?_
  rw [at' k k0 q kq,at' (k+1) k1 ⟨_,Nat.mod_lt _ (by omega)⟩ kq',
    at' 0 z p (by rw [zero_add]; exact Nat.mod_eq_of_lt hp),
    at' 1 o ⟨(p.val+1)%(W.get j).length,Nat.mod_lt _ (by omega)⟩ (by rw [add_comm])]
  rfl

lemma front_one (W : List Word) (i : Fin W.length) : ∃ S, W.Perm (W.get i :: S) :=
  ⟨W.eraseIdx i,(List.getElem_cons_eraseIdx_perm i.isLt).symm⟩

lemma front_two (W : List Word) {i j : Fin W.length} (n : i ≠ j) : ∃ S, W.Perm (W.get i :: W.get j :: S) := by
  obtain ⟨S,e,_,_,h⟩ := front W n
  refine ⟨S,Multiset.coe_eq_coe.mp ?_⟩
  have k (V : List Word) : (V : Multiset Word) = Finset.univ.val.map V.get := by
    rw [Fin.univ_val_map,List.ofFn_get]
  rw [k W,k (W.get i :: W.get j :: S),← Multiset.map_univ_val_equiv e,Multiset.map_map]
  exact Multiset.map_congr rfl fun x _ => (h x).symm

section Mates
variable (hs : Sealed W)
include hs

lemma partner (f : Slice W) : ∃ g, g ≠ f ∧ (letter W g).label = (letter W f).label ∧
    ∀ k, (letter W k).label = (letter W f).label → k = f ∨ k = g := by
  classical
  have c : (Finset.univ.filter fun g : Slice W => (letter W g).label = (letter W f).label).card = 2 := by
    rw [tally_sides]
    refine (hs.two _).resolve_left fun h => ?_
    rw [← tally_sides,Finset.card_eq_zero] at h
    exact Finset.notMem_empty f (h ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩)
  obtain ⟨a,b,ab,e⟩ := Finset.card_eq_two.mp c
  have mem (k) : (letter W k).label = (letter W f).label ↔ k = a ∨ k = b := by
    have := Finset.ext_iff.mp e k
    simpa using this
  rcases (mem f).mp rfl with rfl | rfl
  · exact ⟨b,ab.symm,(mem b).mpr (.inr rfl),fun k hk => (mem k).mp hk⟩
  · exact ⟨a,ab,(mem a).mpr (.inl rfl),fun k hk => ((mem k).mp hk).symm⟩

/-- The side pasted to a given one. -/
noncomputable def mate (f : Slice W) : Slice W := (partner hs f).choose

lemma mate_ne (f : Slice W) : mate hs f ≠ f := (partner hs f).choose_spec.1
lemma mate_label (f : Slice W) : (letter W (mate hs f)).label = (letter W f).label := (partner hs f).choose_spec.2.1
lemma mate_only {f k : Slice W} (e : (letter W k).label = (letter W f).label) : k = f ∨ k = mate hs f :=
  (partner hs f).choose_spec.2.2 k e
lemma mate_mate (f : Slice W) : mate hs (mate hs f) = f :=
  ((mate_only hs (mate_label hs f).symm).resolve_left (mate_ne hs f).symm).symm

lemma tally_two (f : Slice W) : tally (letter W f).label W.flatten = 2 := by
  refine (hs.two _).resolve_left fun h => ?_
  exact free_flatten h _ (W.get_mem f.1) _ (List.get_mem _ f.2) rfl

lemma letter_mate (f : Slice W) : letter W (mate hs f) = letter W f ∨
    letter W (mate hs f) = ⟨(letter W f).label,!(letter W f).along⟩ := by
  have e := mate_label hs f
  rcases h : letter W (mate hs f) with ⟨a,s⟩
  rcases k : letter W f with ⟨b,t⟩
  rw [h,k] at e
  change a = b at e
  subst e
  cases s <;> cases t <;> simp

/-- Two consecutive sides with the same label, in opposite directions, cancel. -/
lemma fold_side (f : Slice W) (three : 3 ≤ (W.get f.1).length) (m : mate hs f = follow W f)
    (o : letter W (follow W f) = ⟨(letter W f).label,!(letter W f).along⟩) :
    Slims (letter W f).label W := by
  obtain ⟨S,p⟩ := front_one W f.1
  obtain ⟨U,r⟩ := read_on f (by omega)
  have t := tally_two hs f
  rw [tally_perm p,flatten_cons,← tally_rotate _ f.2,r,o] at t
  refine Slims.perm (Slims.rotate (k := f.2) ?_) p
  have l := congrArg List.length r
  rw [List.length_rotate] at l
  rw [r,o]
  generalize letter W f = m at t ⊢
  obtain ⟨b,s⟩ := m
  change tally b (Mark.mk b s :: Mark.mk b (!s) :: U) + tally b S.flatten = 2 at t
  simp only [tally_cons,if_true] at t
  refine fold_slims (b := b) s (fun h => ?_) (free_tally.mpr (by omega)) (free_flatten (by omega))
  subst h
  rw [List.length_cons,List.length_cons,List.length_nil] at l; omega

/-- Two consecutive sides that occur again next to each other, in the opposite direction. -/
lemma turned (f g : Slice W) (three : 3 ≤ (W.get f.1).length) (two : 2 ≤ (W.get g.1).length)
    (h1 : g = mate hs (follow W f)) (h2 : follow W g = mate hs f)
    (d : (letter W f).label ≠ (letter W (follow W f)).label)
    (o1 : letter W g = ⟨(letter W (follow W f)).label,!(letter W (follow W f)).along⟩)
    (o2 : letter W (follow W g) = ⟨(letter W f).label,!(letter W f).along⟩) :
    Slims (letter W (follow W f)).label W := by
  have t := tally_two hs f
  have t' := tally_two hs (follow W f)
  by_cases e : f.1 = g.1
  · obtain ⟨P,Q,r⟩ := read_both f g e
      (fun h => d (by
        have k : (letter W g).label = (letter W (follow W f)).label := by rw [o1]
        rw [← k,h]))
      (h1 ▸ mate_ne hs _) (h2 ▸ mate_ne hs _)
    obtain ⟨S,p⟩ := front_one W f.1
    rw [tally_perm p,flatten_cons,← tally_rotate _ f.2,r,o1,o2] at t t'
    refine Slims.perm (Slims.rotate (k := f.2) ?_) p
    rw [r,o1,o2]
    generalize letter W f = m at d t t' ⊢
    generalize letter W (follow W f) = m' at d t t' ⊢
    obtain ⟨a,s⟩ := m
    obtain ⟨b,u⟩ := m'
    change a ≠ b at d
    simp only [tally_cons,tally_append,if_true,if_neg d,if_neg d.symm] at t t'
    exact twice_slims d s u (free_tally.mpr (by omega)) (free_tally.mpr (by omega)) (free_tally.mpr (by omega))
      (free_tally.mpr (by omega)) (free_flatten (by omega)) (free_flatten (by omega))
  · obtain ⟨S,p⟩ := front_two W e
    obtain ⟨U,r⟩ := read_on f (by omega)
    obtain ⟨T,r'⟩ := read_on g two
    rw [tally_perm p,flatten_cons,flatten_cons,← tally_rotate _ f.2,← tally_rotate _ g.2 (W.get g.1),r,r',o1,o2] at t t'
    refine Slims.perm (Slims.rotate (k := f.2) (Slims.perm (Slims.rotate (k := g.2)
      (Slims.perm ?_ (.swap _ _ _))) (.swap _ _ _))) p
    have l := congrArg List.length r
    rw [List.length_rotate] at l
    rw [r,r',o1,o2]
    generalize letter W f = m at d t t' ⊢
    generalize letter W (follow W f) = m' at d t t' ⊢
    obtain ⟨a,s⟩ := m
    obtain ⟨b,u⟩ := m'
    change a ≠ b at d
    simp only [tally_cons,tally_append,if_true,if_neg d,if_neg d.symm] at t t'
    refine pair_slims d s u (fun h => ?_) (free_tally.mpr (by omega)) (free_tally.mpr (by omega)) (free_tally.mpr (by omega))
      (free_tally.mpr (by omega)) (free_flatten (by omega)) (free_flatten (by omega))
    subst h
    rw [List.length_cons,List.length_cons,List.length_nil] at l; omega

/-- Two consecutive sides that occur again next to each other, in the same direction. -/
lemma repeated (f g : Slice W) (three : 3 ≤ (W.get f.1).length) (two : 2 ≤ (W.get g.1).length)
    (h1 : g = mate hs f) (h2 : follow W g = mate hs (follow W f))
    (d : (letter W f).label ≠ (letter W (follow W f)).label)
    (o1 : letter W g = letter W f) (o2 : letter W (follow W g) = letter W (follow W f)) :
    Slims (letter W (follow W f)).label W := by
  have t := tally_two hs f
  have t' := tally_two hs (follow W f)
  by_cases e : f.1 = g.1
  · obtain ⟨P,Q,r⟩ := read_both f g e (h1 ▸ mate_ne hs _)
      (fun h => d (by rw [← h,o1])) (fun h => d (by rw [← o2,h]))
    obtain ⟨S,p⟩ := front_one W f.1
    rw [tally_perm p,flatten_cons,← tally_rotate _ f.2,r,o1,o2] at t t'
    refine Slims.perm (Slims.rotate (k := f.2) ?_) p
    rw [r,o1,o2]
    generalize letter W f = m at d t t' ⊢
    generalize letter W (follow W f) = m' at d t t' ⊢
    obtain ⟨a,s⟩ := m
    obtain ⟨b,u⟩ := m'
    change a ≠ b at d
    simp only [tally_cons,tally_append,if_true,if_neg d,if_neg d.symm] at t t'
    exact again_slims d s u (free_tally.mpr (by omega)) (free_tally.mpr (by omega)) (free_tally.mpr (by omega))
      (free_tally.mpr (by omega)) (free_flatten (by omega)) (free_flatten (by omega))
  · obtain ⟨S,p⟩ := front_two W e
    obtain ⟨U,r⟩ := read_on f (by omega)
    obtain ⟨T,r'⟩ := read_on g two
    rw [tally_perm p,flatten_cons,flatten_cons,← tally_rotate _ f.2,← tally_rotate _ g.2 (W.get g.1),r,r',o1,o2] at t t'
    refine Slims.perm (Slims.rotate (k := f.2) (Slims.perm (Slims.rotate (k := g.2)
      (Slims.turn ?_)) (.swap _ _ _))) p
    have l := congrArg List.length r
    rw [List.length_rotate] at l
    rw [r,r',o1,o2]
    generalize letter W f = m at d t t' ⊢
    generalize letter W (follow W f) = m' at d t t' ⊢
    obtain ⟨a,s⟩ := m
    obtain ⟨b,u⟩ := m'
    change a ≠ b at d
    simp only [tally_cons,tally_append,if_true,if_neg d,if_neg d.symm] at t t'
    have k : back (Mark.mk a s :: Mark.mk b u :: T) = back T ++ [Mark.mk b (!u),Mark.mk a (!s)] := by
      simp [back,Mark.turn]
    rw [k]
    refine Slims.roll (Slims.perm ?_ (.swap _ _ _))
    refine pair_slims d s u (fun h => ?_) (free_tally.mpr (by omega)) (free_tally.mpr (by omega))
      (free_tally.mpr (by omega) : Free a T).back
      (free_tally.mpr (by omega) : Free b T).back (free_flatten (by omega)) (free_flatten (by omega))
    subst h
    rw [List.length_cons,List.length_cons,List.length_nil] at l; omega

end Mates

end Kinsey.TopologyOfSurfaces.Chapter05.Seven
