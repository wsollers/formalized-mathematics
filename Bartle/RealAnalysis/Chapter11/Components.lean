import Bartle.RealAnalysis.Chapter11.Neighborhoods
import Mathlib.Topology.Bases
import Mathlib.Topology.Algebra.Order.Archimedean

/-! §11.1. Real components, with unbounded ends represented by unbounded cuts. -/
namespace Bartle.RealAnalysis.Chapter11
noncomputable section
open Set Topology
open scoped Classical

abbrev piece (G : Set ℝ) (x : ℝ) := connectedComponentIn G x
def leftCut (G : Set ℝ) (x : ℝ) := {a | a < x ∧ Ioc a x ⊆ G}
def rightCut (G : Set ℝ) (x : ℝ) := {b | x < b ∧ Ico x b ⊆ G}
def parts (G : Set ℝ) := (piece G) '' G

variable {G : Set ℝ} {x y z : ℝ}

theorem pieceOpen (h : IsOpen G) : IsOpen (piece G x) := by
  apply isOpen_iff_mem_nhds.mpr
  intro y hy
  obtain ⟨ε,he,s⟩ := p325_l12.mp h y (connectedComponentIn_subset G x hy)
  rw [piece,connectedComponentIn_eq hy]
  exact definition_11_1_1.mpr ⟨ε,he,isPreconnected_Ioo.subset_connectedComponentIn
    ⟨by linarith,by linarith⟩ s⟩

theorem p328_l20 (hx : z ∈ piece G x) (hy : z ∈ piece G y) :
    piece G x = piece G y := (connectedComponentIn_eq hx).trans (connectedComponentIn_eq hy).symm

theorem p328_l13 (G : Set ℝ) : ⋃₀ parts G = G := by
  ext x
  constructor
  · intro h
    obtain ⟨_,⟨y,_,rfl⟩,p⟩ := mem_sUnion.mp h
    exact connectedComponentIn_subset _ _ p
  · exact fun hx => mem_sUnion.mpr ⟨_,⟨x,hx,rfl⟩,mem_connectedComponentIn hx⟩

def Splits (G : Set ℝ) (S : Set (Set ℝ)) :=
  (∀ I ∈ S, I.Nonempty ∧ IsOpen I ∧ I.OrdConnected) ∧
    S.PairwiseDisjoint id ∧ ⋃₀ S = G

theorem canonicalSplit (h : IsOpen G) : Splits G (parts G) := by
  refine ⟨?_,?_,p328_l13 G⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact ⟨⟨x,mem_connectedComponentIn hx⟩,pieceOpen h,
      isPreconnected_iff_ordConnected.mp isPreconnected_connectedComponentIn⟩
  · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ hn
    exact disjoint_left.mpr fun _ p q => hn (p328_l20 p q)

theorem p328_l28 {S : Set (Set ℝ)} (s : Splits G S)
    (r : ℕ → ℚ) (hr : Function.Surjective r) :
    ∃ n : S → ℕ, Function.Injective n ∧
      ∀ I : S, IsLeast {k | (r k : ℝ) ∈ (I : Set ℝ)} (n I) := by
  have E (I : S) : ∃ k, (r k : ℝ) ∈ (I : Set ℝ) := by
    obtain ⟨hne,ho,_⟩ := s.1 _ I.property
    obtain ⟨q,hq⟩ := (Rat.denseRange_cast (𝕜 := ℝ)).exists_mem_open ho hne
    obtain ⟨k,rfl⟩ := hr q
    exact ⟨k,hq⟩
  refine ⟨fun I => Nat.find (E I),?_,fun I =>
    ⟨Nat.find_spec (E I),fun k hk => Nat.find_min' (E I) hk⟩⟩
  intro I J e
  dsimp at e
  apply Subtype.ext
  by_contra hn
  have m := Nat.find_spec (E I)
  rw [e] at m
  exact disjoint_left.mp (s.2.1 I.property J.property hn) m (Nat.find_spec (E J))

theorem theorem_11_1_9 : IsOpen G ↔ ∃ S : Set (Set ℝ), S.Countable ∧ Splits G S := by
  constructor
  · intro h
    have s := canonicalSplit h
    obtain ⟨r,hr⟩ := exists_surjective_nat ℚ
    obtain ⟨n,hn,_⟩ := p328_l28 s r hr
    exact ⟨_,Set.countable_iff_exists_injective.mpr ⟨n,hn⟩,s⟩
  · rintro ⟨S,_,m,_,rfl⟩
    exact isOpen_sUnion fun I hI => (m I hI).2.1

theorem p328_l36 {S : Set (Set ℝ)} (s : Splits G S) : S = parts G := by
  have E {x : ℝ} {I : Set ℝ} (hi : I ∈ S) (hx : x ∈ I) : I = piece G x := by
    have m := (s.1 _ hi).2
    have u : I ⊆ G := s.2.2 ▸ subset_sUnion_of_mem hi
    refine Subset.antisymm ((isPreconnected_iff_ordConnected.mpr m.2).subset_connectedComponentIn hx u) ?_
    let V := ⋃₀ (S \ {I})
    have o : IsOpen V := isOpen_sUnion fun J hj => (s.1 _ hj.1).2.1
    have d : Disjoint I V := by
      apply disjoint_left.mpr
      intro z hz p
      obtain ⟨J,hj,hz'⟩ := mem_sUnion.mp p
      exact disjoint_left.mp (s.2.1 hj.1 hi hj.2) hz' hz
    have c : G ⊆ I ∪ V := by
      rw [← s.2.2]
      intro z hz
      obtain ⟨J,hj,p⟩ := mem_sUnion.mp hz
      by_cases e : J = I
      · exact Or.inl (e ▸ p)
      · exact Or.inr (mem_sUnion.mpr ⟨J,⟨hj,e⟩,p⟩)
    exact isPreconnected_connectedComponentIn.subset_left_of_subset_union m.1 o d
      ((connectedComponentIn_subset G x).trans c) ⟨x,mem_connectedComponentIn (u hx),hx⟩
  apply Subset.antisymm
  · intro I hi
    obtain ⟨x,hx⟩ := (s.1 _ hi).1
    exact ⟨x,by rw [← s.2.2]; exact mem_sUnion.mpr ⟨_,hi,hx⟩,(E hi hx).symm⟩
  · rintro _ ⟨x,hx,rfl⟩
    rw [← s.2.2] at hx
    obtain ⟨I,hi,p⟩ := mem_sUnion.mp hx
    exact E hi p ▸ hi

theorem p328_l39 : IsClosed ({0,1} : Set ℝ) ∧
    ¬ ∃ S : Set (Set ℝ), S.Countable ∧ (∀ I ∈ S, IsClosed I ∧ I.OrdConnected) ∧
      ⋂₀ S = {0,1} := by
  refine ⟨(finite_singleton (1:ℝ)).insert 0 |>.isClosed,?_⟩
  rintro ⟨S,_,h,e⟩
  have m : (1/2:ℝ) ∈ ⋂₀ S := by
    apply mem_sInter.mpr
    intro I hi
    have s : ({0,1} : Set ℝ) ⊆ I := e ▸ sInter_subset_of_mem hi
    exact (h I hi).2.out (s (by simp : (0:ℝ) ∈ ({0,1} : Set ℝ)))
      (s (by simp : (1:ℝ) ∈ ({0,1} : Set ℝ))) (by norm_num)
  rw [e] at m
  norm_num at m

theorem hint_11_1_19 {ε : ℝ} (he : 0 < ε) (s : Ioo (x-ε) (x+ε) ⊆ G) :
    x-ε ∈ leftCut G x ∧ x+ε ∈ rightCut G x :=
  ⟨⟨by linarith,fun _ h => s ⟨h.1,by linarith [h.2]⟩⟩,
    ⟨by linarith,fun _ h => s ⟨by linarith [h.1],h.2⟩⟩⟩

theorem exercise_11_1_19 (o : IsOpen G) (h : x ∈ G) :
    (leftCut G x).Nonempty ∧ (rightCut G x).Nonempty := by
  obtain ⟨_,p,s⟩ := p325_l12.mp o x h
  exact ⟨⟨_,(hint_11_1_19 p s).1⟩,⟨_,(hint_11_1_19 p s).2⟩⟩

theorem hint_11_1_21_counterexample :
    let V := Ioo (0:ℝ) 3
    IsOpen V ∧ (2:ℝ) ∈ V ∧ (1:ℝ) ∈ leftCut V 2 ∧ sInf (leftCut V 2) < 1 ∧
      (1:ℝ) ≤ 1 ∧ (1:ℝ) < 2 ∧ Ioc (1:ℝ) 2 ⊆ Ioc 1 2 ∧ (1:ℝ) ∉ Ioc 1 2 := by
  intro V
  have b : BddBelow (leftCut V 2) := by
    refine ⟨0,fun a ha => le_of_not_gt fun h => ?_⟩
    exact lt_irrefl _ (ha.2 (show (0:ℝ) ∈ Ioc a 2 from ⟨h,by norm_num⟩)).1
  have z : (0:ℝ) ∈ leftCut V 2 :=
    ⟨by norm_num,fun x hx => ⟨hx.1,by linarith [hx.2]⟩⟩
  exact ⟨isOpen_Ioo,by norm_num [V],⟨by norm_num,fun x hx =>
    ⟨by linarith [hx.1],by linarith [hx.2]⟩⟩,(csInf_le b z).trans_lt one_pos,
    le_rfl,by norm_num,Subset.rfl,by simp⟩

theorem hint_11_1_21_corrected (o : IsOpen G) (h : x ∈ G) (_ : BddBelow (leftCut G x))
    (l : sInf (leftCut G x) < y)
    (r : y < x) : ∃ a ∈ leftCut G x, sInf (leftCut G x) < a ∧ a < y ∧
      Ioc y x ⊆ Ioc a x ∧ y ∈ Ioc a x := by
  obtain ⟨a,ha,ay⟩ := exists_lt_of_csInf_lt (exercise_11_1_19 o h).1 l
  obtain ⟨b,hb,by'⟩ := exists_between (max_lt ay l)
  obtain ⟨ab,ib⟩ := max_lt_iff.mp hb
  exact ⟨b,⟨by'.trans r,fun _ p => ha.2 ⟨ab.trans p.1,p.2⟩⟩,ib,by',
    fun _ p => ⟨by'.trans p.1,p.2⟩,by',r.le⟩

theorem exercise_11_1_21 (o : IsOpen G) (h : x ∈ G)
    (l : BddBelow (leftCut G x) → sInf (leftCut G x) < y)
    (r : y < x) : y ∈ G := by
  by_cases b : BddBelow (leftCut G x)
  · obtain ⟨_,a,_,_,_,m⟩ := hint_11_1_21_corrected o h b (l b) r
    exact a.2 m
  · by_contra hy
    exact b ⟨y,fun a ha => le_of_not_gt fun ay => hy (ha.2 ⟨ay,r.le⟩)⟩

theorem exercise_11_1_20 (o : IsOpen G) (h : x ∈ G) (b : BddBelow (leftCut G x)) :
    sInf (leftCut G x) ∉ G := by
  let a := sInf (leftCut G x)
  obtain ⟨t,ht⟩ := (exercise_11_1_19 o h).1
  have ax : a < x := (csInf_le b ht).trans_lt ht.1
  intro ha
  obtain ⟨ε,p,s⟩ := p325_l12.mp o a ha
  have m : a-ε ∈ leftCut G x := by
    refine ⟨by linarith,fun z hz => ?_⟩
    rcases lt_or_ge a z with l|l
    · rcases hz.2.eq_or_lt with e|e
      · exact e.symm ▸ h
      · exact exercise_11_1_21 o h (fun _ => l) e
    · exact s ⟨hz.1,by linarith⟩
  have : a ≤ a-ε := csInf_le b m
  linarith

theorem p328_l04 (o : IsOpen G) (h : x ∈ G) (b : BddAbove (rightCut G x)) :
    sSup (rightCut G x) ∉ G := by
  let a := sSup (rightCut G x)
  have ne := (exercise_11_1_19 o h).2
  obtain ⟨t,ht⟩ := ne
  have xa : x < a := ht.1.trans_le (le_csSup b ht)
  intro ha
  obtain ⟨ε,p,s⟩ := p325_l12.mp o a ha
  have m : a+ε ∈ rightCut G x := by
    refine ⟨by linarith,fun z hz => ?_⟩
    rcases lt_or_ge z a with l|l
    · obtain ⟨u,hu,zu⟩ := exists_lt_of_lt_csSup ⟨t,ht⟩ l
      exact hu.2 ⟨hz.1,zu⟩
    · exact s ⟨by linarith,hz.2⟩
  have : a+ε ≤ a := le_csSup b m
  linarith

theorem p328_l07 (o : IsOpen G) (h : x ∈ G) :
    y ∈ piece G x ↔ (∃ a ∈ leftCut G x, a < y) ∧ (∃ b ∈ rightCut G x, y < b) := by
  have i : (piece G x).OrdConnected := isPreconnected_iff_ordConnected.mp
    isPreconnected_connectedComponentIn
  have m := mem_connectedComponentIn h
  constructor
  · intro hy
    have low : min x y ∈ piece G x := by rcases min_choice x y with e|e <;> rw [e] <;> assumption
    have high : max x y ∈ piece G x := by rcases max_choice x y with e|e <;> rw [e] <;> assumption
    obtain ⟨u,hu⟩ := (exercise_11_1_19 (pieceOpen o) low).1
    obtain ⟨v,hv⟩ := (exercise_11_1_19 (pieceOpen o) high).2
    refine ⟨⟨u,⟨hu.1.trans_le (min_le_left _ _),?_⟩,hu.1.trans_le (min_le_right _ _)⟩,
      ⟨v,⟨lt_of_le_of_lt (le_max_left _ _) hv.1,?_⟩,lt_of_le_of_lt (le_max_right _ _) hv.1⟩⟩
    · intro z hz
      apply connectedComponentIn_subset G x
      rcases le_total z (min x y) with e|e
      · exact hu.2 ⟨hz.1,e⟩
      · exact i.out low m ⟨e,hz.2⟩
    · intro z hz
      apply connectedComponentIn_subset G x
      rcases le_total z (max x y) with e|e
      · exact i.out m high ⟨hz.1,e⟩
      · exact hv.2 ⟨e,hz.2⟩
  · rintro ⟨⟨a,ha,l⟩,⟨b,hb,r⟩⟩
    rcases le_total y x with e|e
    · exact isPreconnected_Ioc.subset_connectedComponentIn (right_mem_Ioc.mpr ha.1) ha.2 ⟨l,e⟩
    · exact isPreconnected_Ico.subset_connectedComponentIn (left_mem_Ico.mpr hb.1) hb.2 ⟨e,r⟩

theorem exercise_11_1_22 (o : IsOpen G) (hx : x ∈ G) (hy : y ∈ G)
    (m : (piece G x ∩ piece G y).Nonempty) :
    upperBounds (rightCut G x) = upperBounds (rightCut G y) ∧
    lowerBounds (leftCut G x) = lowerBounds (leftCut G y) := by
  obtain ⟨z,zx,zy⟩ := m
  have E {t : ℝ} (ht : t ∈ G) : upperBounds (rightCut G t) = upperBounds (piece G t) ∧
      lowerBounds (leftCut G t) = lowerBounds (piece G t) := by
    constructor
    · ext b
      constructor
      · intro u w hw
        obtain ⟨_,ha,l⟩ := ((p328_l07 o ht).mp hw).2
        exact l.le.trans (u ha)
      · intro u a ha
        by_contra! e
        obtain ⟨w,hw,wa⟩ := exists_between (max_lt ha.1 e)
        have p := isPreconnected_Ico.subset_connectedComponentIn (left_mem_Ico.mpr ha.1)
          ha.2 (show w ∈ Ico t a from ⟨(max_lt_iff.mp hw).1.le,wa⟩)
        exact (max_lt_iff.mp hw).2.not_ge (u p)
    · ext b
      constructor
      · intro u w hw
        obtain ⟨_,ha,l⟩ := ((p328_l07 o ht).mp hw).1
        exact (u ha).trans l.le
      · intro u a ha
        by_contra! e
        obtain ⟨w,aw,hw⟩ := exists_between (lt_min ha.1 e)
        have p := isPreconnected_Ioc.subset_connectedComponentIn (right_mem_Ioc.mpr ha.1)
          ha.2 (show w ∈ Ioc a t from ⟨aw,(lt_min_iff.mp hw).1.le⟩)
        exact (lt_min_iff.mp hw).2.not_ge (u p)
  rw [(E hx).1,(E hx).2,(E hy).1,(E hy).2,p328_l20 zx zy]
  exact ⟨rfl,rfl⟩

abbrev ComponentsCover := @p328_l13
abbrev MeetingComponentsEqual := @p328_l20
abbrev FirstRationalLabels := @p328_l28
abbrev DisjointOpenIntervals := @theorem_11_1_9
abbrev UniqueIntervalFamily := @p328_l36
abbrev TwoPointObstruction := @p328_l39
abbrev NeighborhoodCutWitnesses := @hint_11_1_19
abbrev NonemptyEndpointCuts := @exercise_11_1_19
abbrev LeftEndpointOmission := @hint_11_1_21_counterexample
abbrev StrictLowerCutWitness := @hint_11_1_21_corrected
abbrev BetweenInfimumAndCenter := @exercise_11_1_21
abbrev ExcludedLeftEndpoint := @exercise_11_1_20
abbrev ExcludedRightEndpoint := @p328_l04
abbrev ComponentByEndpointCuts := @p328_l07
abbrev SameExtendedEndpoints := @exercise_11_1_22

end
end Bartle.RealAnalysis.Chapter11
