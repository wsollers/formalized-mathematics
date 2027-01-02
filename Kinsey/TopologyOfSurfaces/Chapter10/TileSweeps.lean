import Kinsey.TopologyOfSurfaces.Chapter10.TilePairs
import Kinsey.TopologyOfSurfaces.Chapter10.TileChords

/-!
Cutting all tiles along a line. Finitely many cuts along chords of one line leave
no tile with points well away from the line on both sides.
-/
namespace Kinsey.TopologyOfSurfaces.Chapter10.Tiling
open Set Metric Bornology Complex Topology PlaneLogs Function
noncomputable section

/-- A visible boundary point is the end of a connected tail in the region. -/
lemma Access.tail {V : Set ℂ} {p : ℂ} (h : Access V p) (hp : p ∉ V) :
    ∃ W, IsConnected W ∧ W ⊆ V ∧ p ∈ closure W ∧ ∀ U, W ⊆ U → Access U p := by
  obtain ⟨x,hx,sub⟩ := h
  have ne : x ≠ p := fun e => hp (e ▸ hx)
  let l (t : ℝ) : ℂ := AffineMap.lineMap x p t
  have cl : Continuous l := by unfold l; fun_prop
  refine ⟨l '' Ico 0 1,⟨⟨x,0,⟨le_rfl,one_pos⟩,by simp [l]⟩,
    isPreconnected_Ico.image _ cl.continuousOn⟩,?_,?_,fun U hU => ⟨x,hU ⟨0,⟨le_rfl,one_pos⟩,
    by simp [l]⟩,?_⟩⟩
  · rintro _ ⟨t,ht,rfl⟩
    refine (sub ?_).resolve_right fun e => ht.2.ne ?_
    · rw [segment_eq_image_lineMap]; exact ⟨t,⟨ht.1,ht.2.le⟩,rfl⟩
    · exact AffineMap.lineMap_injective ℝ ne
        ((mem_singleton_iff.mp e).trans (AffineMap.lineMap_apply_one x p).symm)
  · have : l 1 = p := by simp [l]
    rw [← this]
    refine image_closure_subset_closure_image cl ⟨1,?_,rfl⟩
    rw [closure_Ico zero_ne_one]
    exact ⟨zero_le_one,le_rfl⟩
  · rw [segment_eq_image_lineMap]
    rintro _ ⟨t,ht,rfl⟩
    rcases ht.2.eq_or_lt with rfl | t1
    · right; simp
    · exact Or.inl (hU ⟨t,⟨ht.1,t1⟩,rfl⟩)

/-- A chord of a part is a chord of the whole. -/
lemma child_chord {A B : Set ℂ} {a d : ℂ} (hd : d ≠ 0) {s t s' t' : ℝ}
    (c : Chord (A ∪ B) a d s t) (hs : dot a d s ∈ A) (ht : dot a d t ∈ A)
    (sub : inside (A ∪ rung a d s t) ⊆ inside (A ∪ B))
    (k : Chord (A ∪ rung a d s t) a d s' t') :
    Chord (A ∪ B) a d s' t' ∧ rung a d s t ∩ rung a d s' t' ⊆ A := by
  have off {r : ℝ} (h1 : r ∈ Ioo s' t') (h2 : r ∈ Icc s t) : False :=
    (k.mid r h1).1 (Or.inr ⟨r,h2,rfl⟩)
  have same {r r' : ℝ} (e : dot a d r = dot a d r') : r = r' := by
    rw [← mark_dot a hd r,e,mark_dot a hd]
  have C : Chord (A ∪ B) a d s' t' := by
    refine ⟨k.lt,?_,?_,fun r hr => sub (k.mid r hr)⟩
    · rcases k.left with l | ⟨r,hr,e⟩
      · exact Or.inl l
      obtain rfl := same e
      rcases hr.2.eq_or_lt with rfl | r2
      · exact Or.inl ht
      have m : r < min t t' := lt_min r2 k.lt
      have m1 := min_le_left t t'
      have m2 := min_le_right t t'
      exact (off (r := (r+min t t')/2) ⟨by linarith,by linarith⟩
        ⟨by linarith [hr.1],by linarith⟩).elim
    · rcases k.right with l | ⟨r,hr,e⟩
      · exact Or.inl l
      obtain rfl := same e
      rcases hr.1.eq_or_lt with rfl | r1
      · exact Or.inl hs
      have m : max s s' < r := max_lt r1 k.lt
      have m1 := le_max_left s s'
      have m2 := le_max_right s s'
      exact (off (r := (r+max s s')/2) ⟨by linarith,by linarith⟩
        ⟨by linarith,by linarith [hr.2]⟩).elim
  refine ⟨C,?_⟩
  rintro _ ⟨⟨r,hr,rfl⟩,⟨r',hr',e⟩⟩
  obtain rfl := same e
  rcases hr.1.eq_or_lt with rfl | r1
  · exact hs
  rcases hr.2.eq_or_lt with rfl | r2
  · exact ht
  have i := c.mid r' ⟨r1,r2⟩
  rcases hr'.1.eq_or_lt with rfl | l1
  · exact absurd C.left i.1
  rcases hr'.2.eq_or_lt with rfl | l2
  · exact absurd C.right i.1
  exact (off ⟨l1,l2⟩ hr).elim

/-- Every chord of the line which parts points well away from it has a mark. -/
def Hits (f : Pair → ℂ) (a d : ℂ) (η : ℝ) (Z : Finset ℝ) (K : Set Pair) : Prop :=
  ∀ s t, Chord (f '' K) a d s t → ∀ x ∈ inside (f '' K), ∀ y ∈ inside (f '' K),
    height a d x < -η → η < height a d y → ¬ Join (f '' K ∪ rung a d s t) x y →
      ∃ z ∈ Z, z ∈ Ioo s t

/-- The partners of the ends of the chords are visible from inside. -/
def Seen (f g : Pair → ℂ) (a d : ℂ) (K : Set Pair) : Prop :=
  ∀ s t, Chord (f '' K) a d s t → ∀ p ∈ K, (f p = dot a d s ∨ f p = dot a d t) →
    Access (inside (g '' K)) (g p)

/-- Either the whole second outline can be seen from inside, or the first region is
convex. -/
def Round (f g : Pair → ℂ) (G : Set Pair) : Prop :=
  (∀ p ∈ G, ∃ r > 0, ∀ y ∈ ball (g p) r, y ∈ inside (g '' G) →
    ∀ t ∈ Ioc (0:ℝ) 1, AffineMap.lineMap (g p) y t ∉ g '' G) ∨ Convex ℝ (inside (f '' G))

private lemma child {f g : Pair → ℂ} {G R : Set Pair} {T T' : Set (Set Pair)}
    (s : Stage f g G R T) (round : Round f g G) {a d : ℂ} (hd : d ≠ 0) {η : ℝ}
    {Z : Finset ℝ} {A B P : Set Pair} {p q : Pair} (hK : A ∪ B ∈ T)
    (hf : Across f A B P p q) (hg : Across g A B P p q)
    (s' : Stage f g G (R ∪ P) T') (hK' : A ∪ P ∈ T') {u v : ℝ}
    (c : Chord (f '' (A ∪ B)) a d u v) (pu : f p = dot a d u) (qv : f q = dot a d v)
    (fP : f '' P = rung a d u v) (hits : Hits f a d η Z (A ∪ B))
    (seen : Seen f g a d (A ∪ B)) : Hits f a d η Z (A ∪ P) ∧ Seen f g a d (A ∪ P) := by
  have sub := s.within _ hK
  have h := s.shadow hK
  have h' := s'.shadow hK'
  have uf := (hf.parts s.duo.left (s.left.inj.mono sub)).2
  have ug := (hg.parts s.duo.right (s.right.inj.mono sub)).2
  have small : inside (f '' (A ∪ P)) ⊆ inside (f '' (A ∪ B)) :=
    fun z hz => (uf.le (Or.inl hz)).1
  have pA : dot a d u ∈ f '' A := pu ▸ ⟨p,hf.first.left,rfl⟩
  have qA : dot a d v ∈ f '' A := qv ▸ ⟨q,hf.first.right,rfl⟩
  have cc {u' v' : ℝ} (k : Chord (f '' (A ∪ P)) a d u' v') :=
    child_chord hd (A := f '' A) (B := f '' B) (by rwa [← image_union]) pA qA
      (by rw [← fP,← image_union,← image_union]; exact small)
      (by rw [← fP,← image_union]; exact k)
  constructor
  · intro u' v' k x hx y hy lo hi n
    obtain ⟨k',m⟩ := cc k
    rw [← image_union] at k'
    refine hits u' v' k' x (small hx) y (small hy) lo hi fun j => n ?_
    simp only [image_union] at j ⊢ h h' hx hy small
    refine child_join h h' (rung_closed a d u' v') (hf.first.image s.duo.left
      (s.left.inj.mono (subset_union_left.trans sub))).connected ?_ (fP ▸ m) small hx hy j
    rintro z ⟨l,l'⟩
    rw [fP] at l
    rcases c.meets l (image_union f A B ▸ Or.inr l') with rfl | rfl
    · exact pA
    · exact qA
  · intro u' v' k p' hp' e
    obtain ⟨k',-⟩ := cc k
    rw [← image_union] at k'
    by_cases inP : p' ∈ P
    · refine s'.symm.visible hK' hp' ?_
      by_cases inG : p' ∈ G
      swap
      · exact Or.inl inG
      rcases round with round | round
      · exact Or.inr (round p' inG)
      left
      intro _
      have out : ∀ z ∈ inside (f '' G), z ≠ f p' := fun z hz e => hz.1 (e ▸ ⟨p',inG,rfl⟩)
      have big {r : ℝ} (hr : r ∈ Ioo u v) : dot a d r ∈ inside (f '' G) :=
        s.sub_inside hK (c.mid r hr)
      have big' {r : ℝ} (hr : r ∈ Ioo u' v') : dot a d r ∈ inside (f '' G) :=
        s.sub_inside hK (k'.mid r hr)
      have off {r : ℝ} (h1 : r ∈ Ioo u' v') (h2 : r ∈ Icc u v) : False :=
        (k.mid r h1).1 (image_mono subset_union_right (fP ▸ ⟨r,h2,rfl⟩))
      have between {r1 r2 r : ℝ} (h1 : dot a d r1 ∈ inside (f '' G))
          (h2 : dot a d r2 ∈ inside (f '' G)) (hr : r ∈ Icc r1 r2) :
          dot a d r ∈ inside (f '' G) := by
        have := round.segment_subset h1 h2
        rw [← rung_segment a d (hr.1.trans hr.2)] at this
        exact this ⟨r,hr,rfl⟩
      have same {r r' : ℝ} (e : dot a d r = dot a d r') : r = r' := by
        rw [← mark_dot a hd r,e,mark_dot a hd]
      have c0 := c.lt
      have k0 := k.lt
      have pq := (hf.ends s.left.inj sub (s.left.free _ hK) (x := p') (Or.inl inG) inP rfl).2
      rcases pq with rfl | rfl <;> rcases e with e | e
      · obtain rfl := same (pu.symm.trans e)
        have m := lt_min c0 k0
        have m1 := min_le_left v v'
        have m2 := min_le_right v v'
        exact off (r := (u+min v v')/2) ⟨by linarith,by linarith⟩ ⟨by linarith,by linarith⟩
      · obtain rfl := same (pu.symm.trans e)
        exact out _ (between (r := u) (big' (r := (u'+u)/2) ⟨by linarith,by linarith⟩)
          (big (r := (u+v)/2) ⟨by linarith,by linarith⟩) ⟨by linarith,by linarith⟩) pu.symm
      · obtain rfl := same (qv.symm.trans e)
        exact out _ (between (r := v) (big (r := (u+v)/2) ⟨by linarith,by linarith⟩)
          (big' (r := (v+v')/2) ⟨by linarith,by linarith⟩) ⟨by linarith,by linarith⟩) qv.symm
      · obtain rfl := same (qv.symm.trans e)
        have m := max_lt c0 k0
        have m1 := le_max_left u u'
        have m2 := le_max_right u u'
        exact off (r := (v+max u u')/2) ⟨by linarith,by linarith⟩ ⟨by linarith,by linarith⟩
    · have inA : p' ∈ A := hp'.resolve_right inP
      have gP : g p' ∉ g '' P := by
        rintro ⟨y,hy,e⟩
        exact inP ((hg.ends s.right.inj sub (s.right.free _ hK) (sub (Or.inl inA)) hy
          e.symm).1 ▸ hy)
      have n : g p' ∉ inside (g '' (A ∪ B)) := fun k => k.1 ⟨p',Or.inl inA,rfl⟩
      have acc := (seen u' v' k' p' (Or.inl inA) e).avoid
        (hg.path.compact.image s.duo.right).isClosed gP
      rw [← ug] at acc
      obtain ⟨W,cW,sW,lW,fin⟩ := acc.tail (by rw [ug]; exact fun k => n k.1)
      obtain ⟨w,hw⟩ := cW.nonempty
      have free {D : Set Pair} (hD : D ⊆ A ∪ B) : ∀ z ∈ W, z ∉ g '' (D ∪ P) := by
        intro z hz k
        have := ug.le (sW hz)
        rw [image_union] at k
        exact k.elim (fun k => this.1.1 (image_mono hD k)) this.2
      rcases sW hw with k | k
      · exact fin _ (stay_inside (s'.symm.shadow hK') cW.isPreconnected
          (free subset_union_left) hw k)
      · exfalso
        have lB : Loop (g '' (B ∪ P)) := by
          refine (loop_of_arcs hg.second hg.path ?_).image s.duo.right ?_
          · rintro z ⟨k,l⟩
            exact (hg.ends s.right.inj sub (s.right.free _ hK) (sub (Or.inr k)) l rfl).2
          · exact s'.right.inj.mono (union_subset ((subset_union_right.trans sub).trans
              (union_subset_union_right _ subset_union_left))
              (subset_union_right.trans subset_union_right))
        have all := stay_inside lB cW.isPreconnected (free subset_union_right) hw k
        have := closure_mono all lW
        rw [inside_closure lB] at this
        rcases this with k | ⟨y,hy,e⟩
        · exact n (ug.le (Or.inr k)).1
        · rcases hy with hy | hy
          · have := s.right.inj (sub (Or.inr hy)) (sub (Or.inl inA)) e
            rcases hg.meet ⟨inA,this ▸ hy⟩ with rfl | rfl
            · exact inP hg.path.left
            · exact inP hg.path.right
          · exact gP ⟨y,hy,e⟩

/-- No tile has points well away from the line on both of its sides. -/
def Thin (f : Pair → ℂ) (a d : ℂ) (η : ℝ) (T : Set (Set Pair)) : Prop :=
  ∀ K ∈ T, ∀ x ∈ inside (f '' K), ∀ y ∈ inside (f '' K),
    ¬ (height a d x < -η ∧ η < height a d y)

private lemma sweep {f g : Pair → ℂ} {G : Set Pair} (round : Round f g G) {a d : ℂ}
    (hd : d ≠ 0) {η : ℝ} (hη : 0 < η) (Z : Finset ℝ) (n : ℕ) :
    ∀ (R : Set Pair) (T : Set (Set Pair)), Stage f g G R T →
      (∀ K ∈ T, Hits f a d η Z K ∧ Seen f g a d K) →
      {z ∈ (Z : Set ℝ) | dot a d z ∉ f '' (G ∪ R)}.ncard ≤ n →
      ∃ R' T', Stage f g G R' T' ∧ Finer f g T T' ∧ Thin f a d η T' := by
  induction n with
  | zero | succ n ih =>
    intro R T s inv card
    by_cases thin : Thin f a d η T
    · exact ⟨R,T,s,Finer.refl f g T,thin⟩
    simp only [Thin,not_forall,not_not] at thin
    obtain ⟨K,hK,x,hx,y,hy,lo,hi⟩ := thin
    obtain ⟨hits,seen⟩ := inv K hK
    obtain ⟨u,v,c,sep⟩ := separating_chord (s.shadow hK) hd hx hy (by linarith) (hη.trans hi)
    obtain ⟨z,hZ,hz⟩ := hits u v c x hx y hy lo hi sep
    have zi := c.mid z hz
    have fin : {z ∈ (Z : Set ℝ) | dot a d z ∉ f '' (G ∪ R)}.Finite :=
      Z.finite_toSet.subset fun _ h => h.1
    have zm : z ∈ {z ∈ (Z : Set ℝ) | dot a d z ∉ f '' (G ∪ R)} := ⟨hZ,s.left.free K hK _ zi⟩
    first
    | exact absurd ((ncard_eq_zero fin).mp (Nat.le_zero.mp card)) (Set.Nonempty.ne_empty ⟨z,zm⟩)
    | obtain ⟨p,hp,pu⟩ := c.left
      obtain ⟨q,hq,qv⟩ := c.right
      have ne : p ≠ q := by
        rintro rfl
        have := mark_dot a hd u
        rw [← pu,qv,mark_dot a hd] at this
        exact c.lt.ne' this
      have seg : segment ℝ (f p) (f q) = rung a d u v := by
        rw [pu,qv,rung_segment a d c.lt.le]
      obtain ⟨A,B,P,rfl,hf,hg,fP,s',fine⟩ := s.cut hK hp hq ne (by
        rw [seg]
        rintro w hw
        rcases s.sub hK |>.trans Subset.rfl |> fun _ => hw with ⟨r,hr,rfl⟩
        rcases hr.1.eq_or_lt with rfl | r1
        · exact Or.inr (Or.inl pu.symm)
        rcases hr.2.eq_or_lt with rfl | r2
        · exact Or.inr (Or.inr qv.symm)
        exact Or.inl (c.mid r ⟨r1,r2⟩))
        (seen u v c p hp (Or.inl pu)) (seen u v c q hq (Or.inr qv))
      rw [seg] at fP
      have inv' : ∀ K ∈ cutTiles T A B P, Hits f a d η Z K ∧ Seen f g a d K := by
        rintro L (hL | rfl | rfl)
        · exact inv L hL.1
        · exact child s round hd hK hf hg s' (Or.inr (Or.inl rfl)) c pu qv fP hits seen
        · rw [union_comm A B] at hK c hits seen
          exact child s round hd hK hf.symm hg.symm s' (Or.inr (Or.inr rfl)) c pu qv fP hits seen
      obtain ⟨R',T',s'',fine',thin⟩ := ih _ _ s' inv' (by
        refine Nat.le_of_lt_succ (lt_of_lt_of_le (ncard_lt_ncard ?_ fin) card)
        refine ⟨fun w hw => ⟨hw.1,fun k => hw.2 (image_mono (union_subset_union_right _
          subset_union_left) k)⟩,fun sub => (sub zm).2 ?_⟩
        refine image_mono (subset_union_right.trans subset_union_right) ?_
        rw [fP]
        exact ⟨z,Ioo_subset_Icc_self hz,rfl⟩)
      exact ⟨R',T',s'',fine.trans fine',thin⟩

/-- All tiles can be cut along one line. -/
theorem Stage.sweep {f g : Pair → ℂ} {G R : Set Pair} {T : Set (Set Pair)}
    (s : Stage f g G R T) (round : Round f g G) {a d : ℂ} (hd : d ≠ 0) {η : ℝ} (hη : 0 < η)
    (seen : ∀ K ∈ T, Seen f g a d K) :
    ∃ R' T', Stage f g G R' T' ∧ Finer f g T T' ∧ Thin f a d η T' := by
  classical
  have marks (K : Set Pair) : ∃ Z : Finset ℝ, K ∈ T → Hits f a d η Z K := by
    by_cases hK : K ∈ T
    · obtain ⟨Z,hZ⟩ := chord_marks (s.shadow hK) a hd hη
      exact ⟨Z,fun _ => hZ⟩
    · exact ⟨∅,fun h => absurd h hK⟩
  choose Z hZ using marks
  refine Tiling.sweep round hd hη (s.finite.toFinset.biUnion Z) _ R T s (fun K hK => ⟨?_,seen K hK⟩) le_rfl
  intro u v c x hx y hy lo hi n
  obtain ⟨z,h,k⟩ := hZ K hK u v c x hx y hy lo hi n
  exact ⟨z,Finset.mem_biUnion.mpr ⟨K,s.finite.mem_toFinset.mpr hK,h⟩,k⟩

lemma Thin.finer {f g : Pair → ℂ} {a d : ℂ} {η : ℝ} {T T' : Set (Set Pair)}
    (h : Thin f a d η T) (k : Finer f g T T') : Thin f a d η T' := fun K hK x hx y hy => by
  obtain ⟨L,hL,sub,-⟩ := k K hK
  exact h L hL x (sub hx) y (sub hy)

end
end Kinsey.TopologyOfSurfaces.Chapter10.Tiling
