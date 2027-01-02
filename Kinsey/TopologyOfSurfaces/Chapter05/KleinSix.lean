import Kinsey.TopologyOfSurfaces.Chapter05.SevenHexagons
import Kinsey.TopologyOfSurfaces.Chapter05.CliqueFromMerging
import Kinsey.TopologyOfSurfaces.Chapter05.Heawood
import Kinsey.TopologyOfSurfaces.Chapter05.SharpMaps

/-! Six colors are enough for every map on the Klein bottle. A smallest counterexample would consist of
seven hexagons that all meet each other, three at a corner; but such a pile can be turned over so that it
closes up to an orientable surface. -/

namespace Kinsey.TopologyOfSurfaces.Chapter05.Seven
open Function Chapter03 Chapter04 Chapter04.Words Finset
open scoped Classical
noncomputable section

variable {W : List Word}

/-- Turn over the polygons marked `false`. -/
def turned' (L : List (Word × Bool)) : List Word := L.map fun p => if p.2 then p.1 else back p.1

lemma turn_some (L : List (Word × Bool)) : ∀ A, Same (A ++ L.map Prod.fst) (A ++ turned' L) := by
  induction L with
  | nil => exact fun A => .refl _
  | cons p L ih =>
    intro A
    have k : Same (A ++ p.1 :: L.map Prod.fst) (A ++ (if p.2 then p.1 else back p.1) :: L.map Prod.fst) := by
      split_ifs
      · exact .refl _
      · exact (shuffle List.perm_middle).trans ((overturn _ _).trans (shuffle List.perm_middle.symm))
    have := ih (A ++ [if p.2 then p.1 else back p.1])
    simp only [List.append_assoc,List.singleton_append] at this
    exact k.trans this

lemma tilt_back (a : ℕ) (w : Word) : tilt a (back w) = - tilt a w := by
  induction w with
  | nil => rfl
  | cons m w ih =>
    obtain ⟨c,b⟩ := m
    rw [back_cons,tilt_append,ih,tilt_cons,tilt_cons,tilt_nil]
    by_cases h : c = a <;> cases b <;> simp [h]

def share (a : ℕ) (m : Mark) : ℤ := if m.label = a then (if m.along then 1 else -1) else 0

lemma tilt_sum (a : ℕ) (w : Word) : tilt a w = ∑ k : Fin w.length, share a (w.get k) := by
  have : tilt a w = (w.map (share a)).sum := by
    induction w with
    | nil => rfl
    | cons m w ih => rw [List.map_cons,List.sum_cons,← ih]; rfl
  rw [this]; exact (Fin.sum_univ_fun_getElem w (share a)).symm

/-- No pile of seven countries on the Klein bottle has all of them meeting each other. -/
theorem no_tight (h : Tight W) {a : Normal} (ha : a.holes = 0) (at' : a.twisted = true)
    (e : Pasted W ≃ₜ Pasted [a.word]) : False := by
  obtain ⟨ε,hε⟩ := h.senses
  let L : List (Word × Bool) := List.ofFn fun i => (W.get i,ε i)
  have L1 : L.map Prod.fst = W := by rw [List.map_ofFn]; exact List.ofFn_get W
  let T (i : Fin W.length) : Word := if ε i then W.get i else back (W.get i)
  have L2 : turned' L = List.ofFn T := List.map_ofFn
  have same : Same W (turned' L) := by
    have := turn_some L []
    rwa [List.nil_append,List.nil_append,L1] at this
  have tal (b) : tally b (turned' L).flatten = tally b W.flatten := by
    rw [tally_total b W,tally_flatten,L2,List.map_ofFn,List.sum_ofFn]
    refine sum_congr rfl fun i _ => ?_
    change tally b (if ε i then W.get i else back (W.get i)) = _
    split_ifs
    · rfl
    · exact tally_back _ _
  have til (b) : tilt b (turned' L).flatten = 0 := by
    rw [tilt_flatten,L2,List.map_ofFn,List.sum_ofFn]
    have k (i : Fin W.length) : (tilt b ∘ T) i =
        ∑ k : Fin (W.get i).length, (if ε i then 1 else -1) * share b (letter W ⟨i,k⟩) := by
      rw [← mul_sum]
      change tilt b (if ε i then W.get i else back (W.get i)) = _ * ∑ k : Fin (W.get i).length, share b ((W.get i).get k)
      rw [← tilt_sum]
      split_ifs
      · rw [one_mul]
      · rw [tilt_back,neg_one_mul]
    rw [sum_congr rfl fun i _ => k i,
      ← Fintype.sum_sigma (fun f : Slice W => (if ε f.1 then (1 : ℤ) else -1) * share b (letter W f))]
    refine sum_involution (fun f _ => mate h.closed f) (fun f _ => ?_) (fun f _ _ => mate_ne _ f)
      (fun f _ => mem_univ _) (fun f _ => mate_mate _ f)
    have q := hε f
    have l := mate_label h.closed f
    change _ ↔ ε f.1 = ε (mate h.closed f).1 at q
    unfold share
    rw [l]
    generalize (letter W (mate h.closed f)).along = s at q ⊢
    generalize (letter W f).along = t at q ⊢
    generalize ε (mate h.closed f).1 = u at q ⊢
    generalize ε f.1 = v at q ⊢
    by_cases c : (letter W f).label = b
    · rw [if_pos c,if_pos c]; revert s t u v; decide
    · rw [if_neg c,if_neg c]; simp
  obtain ⟨g⟩ := same
  have hV : turned' L ≠ [] := by
    intro z
    have := congrArg List.length z
    rw [L2,List.length_ofFn,h.seven] at this
    exact absurd this (by norm_num)
  haveI := one_connected a.word
  haveI : PreconnectedSpace (Pasted (turned' L)) :=
    ((e.symm.trans g).surjective.connectedSpace (e.symm.trans g).continuous).toPreconnectedSpace
  obtain ⟨c,hc,⟨f⟩,_,ct,_⟩ := pile_normal hV (fun w hw => by
    rw [L2] at hw
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hw
    have n := h.closed.ne _ (W.get_mem i)
    change (if ε i then W.get i else back (W.get i)) ≠ []
    split_ifs
    · exact n
    · intro z
      have := congrArg List.length z
      rw [back_length] at this
      exact n (List.length_eq_zero_iff.mp this)) (fun b => by rw [tal]; exact h.closed.two b)
  have eq : a = c := (p096_l07 ha hc).mp ⟨(e.symm.trans g).trans f⟩
  have := ct til
  rw [← eq,at'] at this
  exact Bool.noConfusion this

/-- A closed map of Euler number zero has on the average at most six neighbors to a country. -/
lemma mean_six (hs : Sealed W) (hn : 7 ≤ W.length) [PreconnectedSpace (Pasted W)] (fl : pileEuler W = 0) :
    ∑ x, (near (touch W) univ x).card ≤ 6 * Fintype.card (Fin W.length) := by
  have hW : W ≠ [] := fun h => by rw [h] at hn; exact absurd hn (by decide)
  have two (f : Slice W) : (univ.filter fun g => Countries.lab W g = Countries.lab W f).card ≤ 2 :=
    ((tally_sides _ W).trans (tally_two hs f)).le
  let M := Countries.regions hW hs.ne two
  have chi : 0 ≤ M.chi := fl.symm.le.trans (Countries.regions_chi hW hs.ne two).1
  have inj : Injective (Countries.inner (W := W)) := fun i j h => Option.some_injective _ (congrArg Subtype.val h)
  have onto : Surjective (Countries.inner (W := W)) := fun ⟨x,hx⟩ => by
    rcases x with _ | i
    · obtain ⟨f,hf⟩ := hx rfl
      exact (mate_ne hs f (hf _ (mate_label hs f))).elim
    · exact ⟨i,rfl⟩
  have card : Fintype.card (Countries.Region W) = W.length := by
    rw [← Fintype.card_of_bijective ⟨inj,onto⟩,Fintype.card_fin]
  have less : ∑ x, (near (touch W) univ x).card ≤ ∑ x, (near M.p115_l24 univ x).card := by
    rw [← Bijective.sum_comp ⟨inj,onto⟩ fun x => (near M.p115_l24 univ x).card]
    refine sum_le_sum fun i _ => ?_
    rw [← card_image_of_injective _ inj]
    refine card_le_card fun x hx => ?_
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    obtain ⟨n,a,ha,hb⟩ := (mem_filter.mp hj).2
    obtain ⟨f,rfl,hf⟩ := letter_tally ha
    obtain ⟨g,rfl,hg⟩ := letter_tally hb
    exact mem_filter.mpr ⟨mem_univ _,Countries.neighbors_meet hW hs.ne two n (hf.trans hg.symm)⟩
  obtain ⟨s,h1,h2,h3,h4⟩ := M.representative_count univ
  refine less.trans (h4.trans ?_)
  rw [Fintype.card_fin]
  by_cases c : 3 ≤ s.card
  · have := M.p117_l16_induced (u := univ) ⟨Countries.inner ⟨0,by omega⟩,mem_univ _⟩ h1 c h2 h3
    rw [card_univ,card] at this
    omega
  · omega

/-- Closed piles of countries on the Klein bottle need at most six colors. -/
theorem sealed_six {a : Normal} (ha : a.holes = 0) (at' : a.twisted = true) (chi : a.chi = 0) :
    ∀ (n : ℕ) (W : List Word), W.flatten.length = n → Sealed W → Nonempty (Pasted W ≃ₜ Pasted [a.word]) →
      (touch W).Colorable 6 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rintro W rfl hs ⟨e⟩
    by_contra no
    have small {V : List Word} (hv : Sealed V) (s : Same W V) (l : V.flatten.length < W.flatten.length) :
        (touch V).Colorable 6 := by
      obtain ⟨g⟩ := s
      exact ih _ l V rfl hv ⟨g.symm.trans e⟩
    have hn : 7 ≤ W.length := by
      by_contra l
      exact no ((touch W).colorable_of_fintype.mono (by rw [Fintype.card_fin]; omega))
    have hW : W ≠ [] := fun h => by rw [h] at hn; exact absurd hn (by decide)
    haveI := one_connected a.word
    haveI : ConnectedSpace (Pasted W) := e.symm.surjective.connectedSpace e.symm.continuous
    have fl : pileEuler W = 0 := by
      obtain ⟨c,hc,⟨f⟩,k,_⟩ := pile_normal hW hs.ne hs.two
      rw [k,← (p096_l07 ha hc).mp ⟨e.symm.trans f⟩,chi]
    have proper {V : List Word} {x y : Fin W.length} {φ : Fin W.length → Fin V.length}
        (fib : ∀ k l, φ k = φ l → k = l ∨ (k = x ∧ l = y) ∨ k = y ∧ l = x) {k l} (kl : (touch W).Adj k l)
        (kx : k ≠ x) (lx : l ≠ x) : φ k ≠ φ l := fun h => by
      rcases fib k l h with h | h | h
      · exact kl.1 h
      · exact kx h.1
      · exact lx h.2
    obtain ⟨c7,meet⟩ := seven_clique (G := touch W) ⟨0,by omega⟩ no
      (fun q hq i j => Countries.spread W q (fun f g l => by
        by_cases t : f.1 = g.1
        · rw [t]
        · exact hq _ _ ⟨t,_,tally_letter f,by
            have := tally_letter g
            rwa [← show (letter W f).label = (letter W g).label from l] at this⟩) i j)
      (fun x y t => by
        obtain ⟨V,s,hv,l,_,φ,_,fib,adj⟩ := merge_two hs (by omega) t
        obtain ⟨c⟩ := small hv s l
        exact ⟨fun k => c (φ k),fun k l kl kx lx => c.valid (adj k l kl (proper fib kl kx lx))⟩)
      (fun x y z xy xz yz nyz => by
        obtain ⟨V,s,hv,l,vl,φ,φe,fib,adj⟩ := merge_two hs (by omega) xy
        have xz' : φ x ≠ φ z := fun h => by
          rcases fib x z h with h | h | h
          · exact xz.1 h
          · exact yz h.2.symm
          · exact xy.1 h.1
        haveI : PreconnectedSpace (Pasted V) := by
          obtain ⟨g⟩ := s
          exact (g.surjective.connectedSpace g.continuous).toPreconnectedSpace
        obtain ⟨U,s',hu,l',_,ψ,ψe,fib',adj'⟩ := merge_two hv (by omega) (adj x z xz xz')
        obtain ⟨c⟩ := small hu (s.trans s') (l'.trans l)
        refine ⟨fun k => c (ψ (φ k)),fun k l kl kx lx => ?_,congrArg c ((congrArg ψ φe).symm.trans ψe)⟩
        have ne := proper fib kl kx lx
        have isy {k} (kx : k ≠ x) (h : φ k = φ x) : k = y := by
          rcases fib k x h with h | h | h
          · exact (kx h).elim
          · exact (kx h.1).elim
          · exact h.1
        have isz {k} (kx : k ≠ x) (h : φ k = φ z) : k = z := by
          rcases fib k z h with h | h | h
          · exact h
          · exact (kx h.1).elim
          · exact (xz.1 h.2.symm).elim
        refine c.valid (adj' _ _ (adj k l kl ne) fun h => ?_)
        rcases fib' _ _ h with h | h | h
        · exact ne h
        · rw [isy kx h.1,isz lx h.2] at kl; exact nyz kl
        · rw [isz kx h.1,isy lx h.2] at kl; exact nyz kl.symm)
      (mean_six hs hn fl)
    have three (w) (hw : w ∈ W) : 3 ≤ w.length := by
      obtain ⟨i,rfl⟩ := List.get_of_mem hw
      exact (by norm_num : 3 ≤ 6).trans (long hs ((Fintype.card_fin _).symm.trans c7) meet i)
    refine no_tight ⟨hs,(Fintype.card_fin _).symm.trans c7,meet,fun b hb => ?_,fl⟩ ha at' e
    obtain ⟨V,s,hv,l,f,hf⟩ := hb.delete hs three
    obtain ⟨c⟩ := small hv s l
    exact no ⟨SimpleGraph.Coloring.mk (fun i => c (f i)) fun {i j} k => c.valid (hf i j k)⟩

/-- Six colors are enough for every map on the Klein bottle. -/
theorem klein_six (M : DrawnMap KleinBottle) : M.neighbors.Colorable 6 := by
  let a : Normal := ⟨true,2,0,fun _ => by norm_num⟩
  obtain ⟨e⟩ : Nonempty (Pasted [a.word] ≃ₜ KleinBottle) := klein_named 0 (fun _ => by norm_num)
  haveI := one_connected a.word
  haveI : ConnectedSpace KleinBottle := e.surjective.connectedSpace e.continuous
  have chi := M.chi_standard (a := a) rfl e.symm
  have a0 : a.chi = 0 := by decide
  by_cases edge : M.Edge
  · exact M.color_six (.inr ⟨(chi.trans a0).ge,edge⟩)
  have hs : Sealed M.countries := ⟨M.sides,fun b => by
    by_contra k
    rw [← tally_sides] at k
    push Not at k
    obtain ⟨f,hf⟩ := card_pos.mp (Nat.pos_of_ne_zero k.1)
    obtain rfl := (mem_filter.mp hf).2
    have two := M.shared f
    obtain ⟨g,hg⟩ := card_eq_one.mp (show (univ.filter fun g =>
      (letter M.countries g).label = (letter M.countries f).label).card = 1 by
        have := k.1; have := k.2; omega)
    refine edge ⟨f,fun u hu => ?_⟩
    have a : u ∈ ({g} : Finset _) := hg ▸ mem_filter.mpr ⟨mem_univ _,hu⟩
    have b : f ∈ ({g} : Finset _) := hg ▸ hf
    rw [mem_singleton.mp a,mem_singleton.mp b]⟩
  refine (sealed_six (a := a) rfl rfl a0 _ _ rfl hs ⟨M.fits.trans e.symm⟩).mono_left fun i j => ?_
  rintro ⟨n,f,g,rfl,rfl,l⟩
  refine ⟨n,_,tally_letter f,?_⟩
  rw [l]; exact tally_letter g

end
end Kinsey.TopologyOfSurfaces.Chapter05.Seven

namespace Kinsey.TopologyOfSurfaces.Chapter05
open Chapter03 Chapter04 Chapter04.Words

/-- Six countries on the Klein bottle, each with a border in common with every other. -/
def bottled : List Word := [
  [⟨0,true⟩,⟨1,true⟩,⟨3,true⟩,⟨4,true⟩,⟨2,true⟩],
  [⟨8,true⟩,⟨5,true⟩,⟨0,false⟩,⟨6,true⟩,⟨7,true⟩],
  [⟨5,false⟩,⟨11,true⟩,⟨9,true⟩,⟨10,true⟩,⟨1,false⟩],
  [⟨9,true⟩,⟨13,true⟩,⟨12,true⟩,⟨6,false⟩,⟨2,false⟩],
  [⟨3,false⟩,⟨10,false⟩,⟨7,false⟩,⟨12,false⟩,⟨14,true⟩],
  [⟨4,true⟩,⟨11,false⟩,⟨8,false⟩,⟨13,true⟩,⟨14,true⟩]]

theorem bottled_klein : Nonempty (Pasted bottled ≃ₜ KleinBottle) := by
  obtain ⟨e⟩ := run_same (W := bottled) (V := [CrosscapWord 2]) [.roll 2, .pick 2, .pick 1, .join 1, .roll 2, .pick 4,
    .over, .pick 1, .join 4, .roll 8, .flip 14, .pick 3, .pick 1, .join 14, .roll 11, .zip 3, .roll 1, .zip 10, .pick 2,
    .over, .pick 1, .join 9, .roll 1, .flip 7, .pick 1, .pick 1, .join 7, .gather 6 9, .roll 10, .zip 12, .roll 1,
    .zip 13, .roll 1, .flip 8, .zip 8, .roll 9, .flip 2, .gather 2 5, .roll 6, .zip 11, .roll 1, .flip 5, .zip 5,
    .roll 1, .zip 0, .flip 6, .name 2 0, .name 6 1] (by decide +kernel)
  obtain ⟨g⟩ := klein_named 0 (fun _ => by norm_num)
  exact ⟨e.trans g⟩

/-- Page 115. Six is the least number of colors for all maps on the Klein bottle, and its Heawood number
is seven. -/
theorem p121_l12 :
    (∀ k : ℕ, ((∀ M : DrawnMap KleinBottle, M.neighbors.Colorable k) ↔ 6 ≤ k) ∧
      ((∀ M : DrawnMap KleinBottle, Meeting M.countries → M.neighbors.Colorable k) ↔ 6 ≤ k)) ∧
    Heawood 0 = 7 ∧ ∀ M : DrawnMap KleinBottle, M.chi = 0 := by
  refine ⟨fun k => ?_,table_5_3.2.2.1,fun M => ?_⟩
  · obtain ⟨e⟩ := bottled_klein
    exact least_palette Seven.klein_six ⟨bottled,by decide +kernel,by decide +kernel,e⟩ rfl
      (show AllMeet bottled by decide +kernel) (show CornerCheck bottled by decide +kernel) k
  · obtain ⟨e⟩ := klein_named 0 (fun _ => by norm_num)
    exact M.chi_standard (a := ⟨true,2,0,fun _ => by norm_num⟩) rfl e.symm
abbrev KleinBottleNeedsOnlySixColors := p121_l12

/-- Conjecture 5.26 fails for the Klein bottle: fewer colors than the Heawood number are enough there. -/
theorem conjecture_5_26_counterexample :
    Surface KleinBottle ∧ CompactSpace KleinBottle ∧ ConnectedSpace KleinBottle ∧
    (∀ M : DrawnMap KleinBottle, M.neighbors.Colorable 6 ∧ 6 < Heawood M.chi) := by
  obtain ⟨e⟩ := klein_named 0 (fun _ => by norm_num)
  haveI := one_connected (Normal.word ⟨true,2,0,fun _ => by norm_num⟩)
  exact ⟨p073_l16,e.compactSpace,e.surjective.connectedSpace e.continuous,fun M =>
    ⟨Seven.klein_six M,by rw [p121_l12.2.2 M,table_5_3.2.2.1]; norm_num⟩⟩
abbrev HeawoodConjectureFailsForKleinBottle := conjecture_5_26_counterexample

end Kinsey.TopologyOfSurfaces.Chapter05
