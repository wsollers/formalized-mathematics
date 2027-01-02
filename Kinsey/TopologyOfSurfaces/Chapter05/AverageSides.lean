import Kinsey.TopologyOfSurfaces.Chapter04.DisjointPiles
import Kinsey.TopologyOfSurfaces.Chapter05.SharpMaps
import Kinsey.TopologyOfSurfaces.Chapter05.FiveColors
import Kinsey.TopologyOfSurfaces.Chapter05.SumEuler

/-! Lemma 5.20: a bound on the average number of sides of a country bounds the number of colors. -/

namespace Kinsey.TopologyOfSurfaces.Chapter05
open Topology Function Chapter03 Chapter04 Chapter04.Words Finset

/-- A finite check that three corners meet at every vertex. -/
def TripleCheck (W : List Word) : Prop := ∀ f : Slice W,
  ∃ g, (letter W f).label = (letter W g).label ∧ f ≠ across W f g ∧
    ∃ p, follow W p = f ∧ ∃ h, (letter W p).label = (letter W h).label ∧
      f ≠ beyond W p h ∧ across W f g ≠ beyond W p h

instance (W : List Word) : Decidable (TripleCheck W) := by unfold TripleCheck; infer_instance

/-- Three bigons around the sphere, like the segments of an orange. -/
def segments : List Word := [
  [⟨21,true⟩,⟨22,false⟩],
  [⟨22,true⟩,⟨23,false⟩],
  [⟨23,true⟩,⟨21,false⟩]]

theorem segments_sphere : Nonempty (Pasted segments ≃ₜ Chapter01.Globe) := by
  obtain ⟨e⟩ := run_same (W := segments) (V := [[⟨23,true⟩,⟨23,false⟩]]) [.pick 2, .pick 1, .roll 1, .join 21,
    .roll 1, .pick 1, .roll 1, .join 22, .flip 23] (by decide +kernel)
  obtain ⟨g⟩ := sphere_word 23
  exact ⟨e.trans g⟩

/-- One hexagon pasted into a Klein bottle with three corners at each of its two vertices. -/
def honeycomb : List Word :=
  [[⟨0,true⟩,⟨1,true⟩,⟨2,true⟩,⟨1,true⟩,⟨0,true⟩,⟨2,false⟩]]

theorem honeycomb_same : Same honeycomb [[⟨0,true⟩,⟨0,true⟩,⟨1,true⟩,⟨1,true⟩]] :=
  run_same [.roll 5, .gather 0 1, .roll 3, .gather 2 3, .flip 1, .roll 4, .zip 1, .flip 0, .roll 2, .name 2 1]
    (by decide +kernel)

noncomputable section
open scoped Classical

/-- At least three corners of countries meet at every vertex. This is the condition on maps on page 109. -/
def Trivalent (W : List Word) : Prop := ∀ f : Slice W, 3 ≤ (univ.filter fun g => nook W g = nook W f).card

lemma TripleCheck.trivalent {W : List Word} (h : TripleCheck W) : Trivalent W := fun f => by
  obtain ⟨g,e,a,p,q,u,i,b,c⟩ := h f
  have s : ({f,across W f g,beyond W p u} : Finset (Slice W)) ⊆ univ.filter fun g => nook W g = nook W f := by
    intro x hx
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rcases mem_insert.mp hx with rfl | hx
    · rfl
    rcases mem_insert.mp hx with rfl | hx
    · exact across_nook e
    · rw [mem_singleton.mp hx]
      exact (beyond_nook i).trans (congrArg (nook W) q)
  exact (card_eq_three.mpr ⟨_,_,_,a,b,c,rfl⟩).ge.trans (card_le_card s)

lemma corner_count {W : List Word} (h : Trivalent W) : (nooks W).card * 3 ≤ Fintype.card (Slice W) := by
  have m (f : Slice W) : nook W f ∈ nooks W := (Set.Finite.mem_toFinset _).mpr ⟨f,rfl⟩
  have c := card_eq_sum_card_fiberwise (s := univ) (t := nooks W) (f := nook W) fun f _ => m f
  rw [← card_univ,c,← smul_eq_mul]
  refine card_nsmul_le_sum _ _ _ fun x hx => ?_
  obtain ⟨f,rfl⟩ := (Set.Finite.mem_toFinset _).mp hx
  exact h f

lemma side_count {W : List Word}
    (two : ∀ f : Slice W, (univ.filter fun g => (letter W g).label = (letter W f).label).card ≤ 2) :
    Fintype.card (Slice W) ≤ 2 * (labels W).card := by
  refine card_le_mul_card_image (f := fun f : Slice W => (letter W f).label) univ 2 fun c hc => ?_
  obtain ⟨f,_,rfl⟩ := mem_image.mp hc
  convert two f

/-- With three corners at each vertex the average number of sides stays below six by six times the Euler
number, divided by the number of countries. -/
lemma average_bound {X : Type} [TopologicalSpace X] (M : DrawnMap X) (h : Trivalent M.countries) :
    2 * ((labels M.countries).card : ℤ) + 6 * M.chi ≤ 6 * M.countries.length := by
  have a := corner_count h
  have b := side_count M.shared
  unfold DrawnMap.chi pileEuler euler
  omega

/-- The hypothesis of Lemma 5.20, read for all complexes, holds on no surface: a side with a free end
can be drawn into a country as often as one likes, so the average is not bounded. -/
theorem lemma_5_20_average {X : Type} [TopologicalSpace X] (M : DrawnMap X) (ne : M.countries ≠ []) (n : ℕ) :
    ∃ K : DrawnMap X, K.countries.length = M.countries.length ∧
      (labels M.countries).card + n ≤ (labels K.countries).card := by
  induction n with
  | zero => exact ⟨M,rfl,le_rfl⟩
  | succ n ih =>
    obtain ⟨⟨W,s,t,e⟩,l,c⟩ := ih
    obtain ⟨d,hd⟩ := fresh W
    rcases W with _ | ⟨w,R⟩
    · exact (ne (List.length_eq_zero_iff.mp l.symm)).elim
    obtain ⟨hw,hR⟩ := List.forall_mem_cons.mp hd
    obtain ⟨z⟩ := zip (s w List.mem_cons_self) hw hR
    have tal (a : ℕ) : tally a ((w ++ [Mark.mk d true,Mark.mk d false]) :: R).flatten =
        tally a (w :: R).flatten + if d = a then 2 else 0 := by
      simp only [List.flatten_cons,tally_append,tally_cons,tally_nil]
      split_ifs <;> omega
    have free : tally d (w :: R).flatten = 0 := free_tally.mp fun m hm => by
      obtain ⟨v,hv,k⟩ := List.mem_flatten.mp hm
      exact hd v hv m k
    refine ⟨⟨(w ++ [Mark.mk d true,Mark.mk d false]) :: R,?_,fun f => ?_,z.trans e⟩,l,?_⟩
    · exact List.forall_mem_cons.mpr ⟨by simp,fun v hv => s v (List.mem_cons_of_mem _ hv)⟩
    · rw [tally_sides,tal]
      split_ifs with h
      · rw [← h,free]
      · rw [add_zero]
        by_cases k : 0 < tally (letter ((w ++ [Mark.mk d true,Mark.mk d false]) :: R) f).label (w :: R).flatten
        · obtain ⟨g,_,hg⟩ := mem_image.mp (in_labels.mpr k)
          rw [← hg,← tally_sides]
          exact t g
        · omega
    · have sub : insert d (labels (w :: R)) ⊆ labels ((w ++ [Mark.mk d true,Mark.mk d false]) :: R) := by
        intro a ha
        rw [in_labels,tal]
        rcases mem_insert.mp ha with rfl | ha
        · simp
        · exact Nat.add_pos_left (in_labels.mp ha) _
      have := card_le_card sub
      rw [card_insert_of_notMem (fun h => by rw [in_labels,free] at h; omega)] at this
      change _ ≤ (labels (w :: R)).card at c
      change _ ≤ (labels ((w ++ [Mark.mk d true,Mark.mk d false]) :: R)).card
      omega

/-- No number bounds the average number of sides over all maps on a surface. -/
theorem lemma_5_20_unbounded {X : Type} [TopologicalSpace X] (M : DrawnMap X) (ne : M.countries ≠ []) (N : ℕ) :
    ∃ K : DrawnMap X, (N : ℚ) ≤ 2 * ((labels K.countries).card : ℚ) / K.countries.length := by
  obtain ⟨K,l,c⟩ := lemma_5_20_average M ne (N * M.countries.length)
  have pos : 0 < K.countries.length := l ▸ List.length_pos_iff.mpr ne
  refine ⟨K,?_⟩
  rw [le_div_iff₀ (by exact_mod_cast pos)]
  rw [← l] at c
  exact_mod_cast (by omega : N * K.countries.length ≤ 2 * (labels K.countries).card)

/-- Errata Kinsey-056. On a torus and a separate sphere every map with three corners at each vertex has
fewer than six sides per country on average, but seven hexagons on the torus need seven colors. -/
theorem lemma_5_20_counterexample : ∃ (X : Type) (_ : TopologicalSpace X), CompactSpace X ∧ Surface X ∧
    (∀ K : DrawnMap X, Trivalent K.countries →
      2 * ((labels K.countries).card : ℚ) / K.countries.length < (6 : ℕ)) ∧
    ∃ M : DrawnMap X, Trivalent M.countries ∧ ¬ M.neighbors.Colorable 6 := by
  obtain ⟨t⟩ := hexagons_torus
  obtain ⟨s⟩ := segments_sphere
  obtain ⟨j⟩ := pasted_beside (A := hexagons) (B := segments) (by decide) (by decide) (by decide +kernel)
  obtain ⟨t'⟩ := torus_word (a := 0) (b := 1) (by decide)
  obtain ⟨s'⟩ := sphere_named 0 (by simp)
  have sT : Surface Torus := p071_l27
  have sG : Surface Chapter01.Globe := Surface.pull globeCoordinates p071_l13
  haveI := one_connected (⟨false,0,0,by simp⟩ : Normal).word
  haveI : ConnectedSpace Chapter01.Globe := s'.surjective.connectedSpace s'.continuous
  haveI : ConnectedSpace Torus := torus_surj.connectedSpace (loop_cont.prodMap loop_cont)
  haveI : CompactSpace Chapter01.Globe := s'.compactSpace
  haveI : CompactSpace Torus := t'.compactSpace
  have sX : Surface (Torus ⊕ Chapter01.Globe) := surface_beside sT sG
  refine ⟨Torus ⊕ Chapter01.Globe,inferInstance,inferInstance,sX,fun K hK => ?_,
    ⟨hexagons ++ segments,by decide +kernel,by decide +kernel,j.trans (t.sumCongr s)⟩,
    TripleCheck.trivalent (show TripleCheck (hexagons ++ segments) by decide +kernel),fun ⟨c⟩ => ?_⟩
  · have pos : K.countries.length ≠ 0 := by
      obtain ⟨i,_⟩ := tile_cover _ (K.fits.symm (.inr (Classical.arbitrary _)))
      exact (Fin.pos i).ne'
    have chi : K.chi = 2 := by
      haveI : T2Space (Torus ⊕ Chapter01.Globe) := sX.1
      haveI : T2Space (Pasted K.countries) := K.fits.isEmbedding.t2Space
      have count : Counts.{0} (Pasted K.countries) (pileEuler K.countries) :=
        ⟨_,_,_,pasted_complex K.sides,pasted_fills,fun _ _ => pile_flat,pasted_euler K.sides⟩
      obtain ⟨a,b,h,ha,hb⟩ := count.split K.fits
      have ha' := ha.unique sT (Counts.normal sT (a := ⟨false,1,0,by simp⟩) rfl t'.symm)
      have hb' := hb.unique sG (Counts.normal sG (a := ⟨false,0,0,by simp⟩) rfl s'.symm)
      change pileEuler K.countries = 2
      rw [h,ha',hb']; decide
    have := average_bound K hK
    rw [div_lt_iff₀ (by positivity)]
    rw [chi] at this
    exact_mod_cast (by omega : 2 * ((labels K.countries).card : ℤ) < 6 * K.countries.length)
  · let u (i : Fin 7) : Fin (hexagons ++ segments).length := ⟨i,i.2.trans_le (by decide)⟩
    have all : ∀ i j : Fin 7, i ≠ j → ∃ (k : Fin ((hexagons ++ segments).get (u i)).length)
        (l : Fin ((hexagons ++ segments).get (u j)).length),
        (((hexagons ++ segments).get (u i)).get k).label = (((hexagons ++ segments).get (u j)).get l).label := by
      decide +kernel
    have := Fintype.card_le_of_injective (fun i => c (u i)) fun i j e => by
      by_contra ne
      obtain ⟨a,b,h⟩ := all i j ne
      exact c.valid (show DrawnMap.neighbors _ |>.Adj (u i) (u j) from
        ⟨fun h => ne (Fin.ext (show (u i).val = (u j).val from congrArg Fin.val h)),⟨u i,a⟩,⟨u j,b⟩,rfl,rfl,h⟩) e
    simp at this
abbrev SeparateSphereHidesSevenColors := lemma_5_20_counterexample

private lemma one_vertex {w : Word} (h : ∀ k ≤ w.length, corner w k = corner w 0) (l : 3 ≤ w.length) :
    Trivalent [w] := fun f => by
  have c := one_corner h (fun h => by rw [h] at l; simp at l)
  have all (g : Slice [w]) : nook [w] g = nook [w] f :=
    card_le_one.mp c.le _ ((Set.Finite.mem_toFinset _).mpr ⟨g,rfl⟩) _ ((Set.Finite.mem_toFinset _).mpr ⟨f,rfl⟩)
  rw [filter_true_of_mem fun g _ => all g,card_univ]
  refine l.trans ?_
  have := Fintype.card_le_of_injective (fun i : Fin w.length => (⟨0,i⟩ : Slice [w])) fun i j h => by simpa using h
  rwa [Fintype.card_fin] at this

private lemma standard_trivalent {a : Normal} (ha : a.holes = 0) (h : a.chi < 0) : Trivalent [a.word] := by
  rcases a with ⟨t,g,k,p⟩
  obtain rfl : k = 0 := ha
  rcases t with _ | _
  · have g2 : 2 ≤ g := by simp [Normal.chi] at h; omega
    have w : (⟨false,g,0,p⟩ : Normal).word = HandleWord g := by
      simp [Normal.word,show g ≠ 0 by omega]
    rw [w]
    exact one_vertex (fun k hk => handle_corner (by rwa [handle_length] at hk)) (by rw [handle_length]; omega)
  · have g3 : 3 ≤ g := by simp [Normal.chi] at h; omega
    have w : (⟨true,g,0,p⟩ : Normal).word = CrosscapWord g := by simp [Normal.word]
    rw [w]
    exact one_vertex (fun k hk => crosscap_corner (by rwa [crosscap_length] at hk)) (by rw [crosscap_length]; omega)

private lemma standard_paired (a : Normal) : Paired a.word := by
  unfold Normal.word
  split_ifs
  · exact crosscap_paired _
  · intro c
    by_cases h : 0 = c <;> simp [tally_cons,tally_nil,h]
  · exact handle_paired _

private lemma heawood_low {χ : ℤ} (h : χ < 0) : (Heawood χ : ℤ) ≤ 5 - 2 * χ := by
  by_contra no
  obtain ⟨n,hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ 6 - 2 * χ by omega)
  have := (p119_l16 χ n).mp (by omega)
  have cast : (n : ℝ) = 6 - 2 * (χ : ℝ) := by exact_mod_cast hn.symm
  have neg : (χ : ℝ) ≤ -1 := by exact_mod_cast (show χ ≤ -1 by omega)
  have : Real.sqrt (49 - 24 * (χ : ℝ)) < 5 - 4 * χ := by
    rw [Real.sqrt_lt' (by linarith)]
    nlinarith
  unfold root at *
  linarith

/-- Lemma 5.20 for a connected surface. If every map has on average fewer than `N` sides per country, `N`
colors are enough for every map. -/
theorem lemma_5_20_corrected {X : Type} [TopologicalSpace X] (hX : Surface X)
    [ConnectedSpace X] -- added because of Errata Kinsey-056
    (N : ℕ) (h : ∀ K : DrawnMap X,
      Trivalent K.countries → -- added because of Errata Kinsey-005
      2 * ((labels K.countries).card : ℚ) / K.countries.length < N) (M : DrawnMap X) :
    M.neighbors.Colorable N := by
  haveI : CompactSpace (Pasted M.countries) := Quot.compactSpace
  haveI : CompactSpace X := M.fits.compactSpace
  have use (K : DrawnMap X) (t : TripleCheck K.countries) (m : ℕ) (pos : 0 < K.countries.length)
      (hm : (m-1) * K.countries.length ≤ 2 * (labels K.countries).card) : m ≤ N := by
    have := h K t.trivalent
    rw [div_lt_iff₀ (by exact_mod_cast pos)] at this
    have this : 2 * (labels K.countries).card < N * K.countries.length := by exact_mod_cast this
    have := Nat.lt_of_mul_lt_mul_right (hm.trans_lt this)
    omega
  obtain ⟨a,ha,⟨e⟩⟩ := surface_normal hX
  have chi := M.chi_standard ha e
  by_cases neg : a.chi < 0
  · let K : DrawnMap X := ⟨[a.word],by simpa using word_some a,?_,e.symm⟩
    · have count := h K (standard_trivalent ha neg)
      have one : 1 ≤ (nooks [a.word]).card := by
        obtain ⟨f⟩ : Nonempty (Slice [a.word]) := ⟨⟨0,⟨0,List.length_pos_iff.mpr (word_some a)⟩⟩⟩
        exact card_pos.mpr ⟨nook _ f,(Set.Finite.mem_toFinset _).mpr ⟨f,rfl⟩⟩
      have eu := standard_euler ha
      unfold pileEuler euler at eu
      have : 2 * (labels [a.word]).card < N := by
        have : 2 * ((labels [a.word]).card : ℚ) / (1 : ℕ) < N := count
        rw [Nat.cast_one,div_one] at this
        exact_mod_cast this
      have low := heawood_low neg
      refine (heawood_maps M (by omega)).mono ?_
      rw [chi]
      simp at eu
      omega
    · intro f
      rw [tally_sides,List.flatten_singleton]
      rcases standard_paired a (letter [a.word] f).label with h | h <;> omega
  · rcases a with ⟨t,g,k,p⟩
    obtain rfl : k = 0 := ha
    rcases t with _ | _
    · obtain rfl | rfl : g = 0 ∨ g = 1 := by simp [Normal.chi] at neg; omega
      · obtain ⟨s⟩ := sphere_named 0 (by simp)
        obtain ⟨c⟩ := cube_sphere
        let b : X ≃ₜ Chapter01.Globe := e.trans s
        have := use ⟨outline cube,by decide +kernel,by decide +kernel,c.trans b.symm⟩
          (show TripleCheck (outline cube) by decide +kernel) 5 (show 0 < (outline cube).length by decide)
          (show (5-1) * (outline cube).length ≤ 2 * (labels (outline cube)).card by decide +kernel)
        exact (sphere_five ⟨M.countries,M.sides,M.shared,M.fits.trans b⟩).mono this
      · obtain ⟨s⟩ := torus_word (a := 0) (b := 1) (by decide)
        obtain ⟨c⟩ := hexagons_torus
        have := use ⟨hexagons,by decide +kernel,by decide +kernel,(c.trans s.symm).trans e.symm⟩
          (show TripleCheck hexagons by decide +kernel) 7 (show 0 < hexagons.length by decide)
          (show (7-1) * hexagons.length ≤ 2 * (labels hexagons).card by decide +kernel)
        exact (M.color_seven (by omega)).mono this
    · have := p rfl
      obtain rfl | rfl : g = 1 ∨ g = 2 := by simp [Normal.chi] at neg; omega
      · obtain ⟨s⟩ := plane_named 0 (fun _ => by norm_num)
        obtain ⟨c⟩ := pentagons_plane
        have := use ⟨pentagons,by decide +kernel,by decide +kernel,(c.trans s.symm).trans e.symm⟩
          (show TripleCheck pentagons by decide +kernel) 6 (show 0 < pentagons.length by decide)
          (show (6-1) * pentagons.length ≤ 2 * (labels pentagons).card by decide +kernel)
        exact (M.color_six (.inl (by simp [chi,Normal.chi]))).mono this
      · obtain ⟨c⟩ := honeycomb_same
        have := use ⟨honeycomb,by decide +kernel,by decide +kernel,c.trans e.symm⟩
          (show TripleCheck honeycomb by decide +kernel) 7 (show 0 < honeycomb.length by decide)
          (show (7-1) * honeycomb.length ≤ 2 * (labels honeycomb).card by decide +kernel)
        exact (M.color_seven (by omega)).mono this
abbrev AverageSidesBoundColors := @lemma_5_20_corrected

end
end Kinsey.TopologyOfSurfaces.Chapter05
