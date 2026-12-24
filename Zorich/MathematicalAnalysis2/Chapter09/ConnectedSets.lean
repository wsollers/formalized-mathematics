import Zorich.MathematicalAnalysis2.Chapter09.RelativeAndProduct
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Order.Monotone

namespace Zorich.MathematicalAnalysis2.Chapter09
noncomputable section
open Set Topology

-- PDF 36:4–5,44. In this definition the empty space is connected.
def definition_9_4_1 (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ U : Set X, IsClopen U → U = ∅ ∨ U = univ

def Separation {X : Type*} (kind : Set X → Prop) : Prop :=
  ∃ U V, kind U ∧ kind V ∧ U.Nonempty ∧ V.Nonempty ∧ Disjoint U V ∧ U ∪ V = univ

variable {X : Type*} [TopologicalSpace X]

private lemma separation (kind : Set X → Prop)
    (characterize : ∀ U, IsClopen U ↔ kind U ∧ kind Uᶜ) :
    definition_9_4_1 X ↔ ¬ Separation kind := by
  constructor
  · rintro connected ⟨U,V,first,second,member,member',disjoint,whole⟩
    have complement : Uᶜ = V := by
      ext x
      constructor
      · intro outside
        exact (show x ∈ U ∪ V by rw [whole]; trivial).resolve_left outside
      exact fun inside both => Set.disjoint_left.mp disjoint both inside
    rcases connected U ((characterize U).mpr ⟨first,by rwa [complement]⟩) with empty | full
    · exact member.ne_empty empty
    exact member'.ne_empty (by rw [← complement,full,compl_univ])
  intro impossible U clopen
  by_cases empty : U = ∅
  · exact Or.inl empty
  right
  by_contra proper
  obtain ⟨first,second⟩ := (characterize U).mp clopen
  have outside : Uᶜ.Nonempty := by
    by_contra missing
    exact proper (eq_univ_of_forall fun x => by
      by_contra absent
      exact missing ⟨x,absent⟩)
  exact impossible ⟨U,Uᶜ,first,second,nonempty_iff_ne_empty.mpr empty,
    outside,disjoint_compl_right,union_compl_self U⟩

-- PDF 36:6–10. Complementary sets are clopen in either formulation.
theorem p036_l08 (X : Type*) [TopologicalSpace X] :
    (definition_9_4_1 X ↔ ¬ Separation (IsOpen : Set X → Prop)) ∧
    (definition_9_4_1 X ↔ ¬ Separation (IsClosed : Set X → Prop)) := by
  constructor
  · apply separation
    intro U
    exact ⟨fun h => ⟨h.isOpen,h.isClosed.isOpen_compl⟩,
      fun h => ⟨isOpen_compl_iff.mp h.2,h.1⟩⟩
  apply separation
  intro U
  exact ⟨fun h => ⟨h.isClosed,h.isOpen.isClosed_compl⟩,
    fun h => ⟨h.1,isClosed_compl_iff.mp h.2⟩⟩

-- PDF 36:11–19. Connected sets inherit precisely the subspace topology.
def definition_9_4_2 (E : Set X) : Prop := definition_9_4_1 E

theorem connected_iff_preconnected (E : Set X) :
    definition_9_4_2 E ↔ IsPreconnected E := by
  rw [isPreconnected_iff_preconnectedSpace,preconnectedSpace_iff_clopen]
  rfl

theorem p036_l13 {Y A : Type*} [TopologicalSpace Y] (i : A → X) (j : A → Y)
    (same : TopologicalSpace.induced i inferInstance = TopologicalSpace.induced j inferInstance) :
    definition_9_4_2 (range i) ↔ definition_9_4_2 (range j) := by
  letI : TopologicalSpace A := TopologicalSpace.induced i inferInstance
  have first : IsInducing i := ⟨rfl⟩
  have second : IsInducing j := ⟨same⟩
  rw [connected_iff_preconnected,connected_iff_preconnected,← image_univ,← image_univ,
    first.isPreconnected_image,second.isPreconnected_image]

-- PDF 36:20–25. Removing zero makes each half-line open and closed.
theorem example_9_4_1 :
    let E := {x : ℝ | x ≠ 0}
    let A := {x : E | x.val < 0}
    let B := {x : E | 0 < x.val}
    IsClopen A ∧ IsClopen B ∧ A.Nonempty ∧ B.Nonempty ∧ A ≠ univ ∧ B ≠ univ ∧
      ¬ definition_9_4_2 E := by
  intro E A B
  have left : IsOpen A := isOpen_Iio.preimage continuous_subtype_val
  have right : IsOpen B := isOpen_Ioi.preimage continuous_subtype_val
  have opposite : Aᶜ = B := by
    ext x
    exact ⟨fun outside => (lt_or_gt_of_ne x.property).resolve_left outside,
      fun above => not_lt.mpr (le_of_lt (show 0 < x.val from above))⟩
  have clopen : IsClopen A := ⟨isOpen_compl_iff.mp (by rwa [opposite]),left⟩
  have clopen' : IsClopen B := opposite ▸ clopen.compl
  have a : A.Nonempty := ⟨⟨-1,by norm_num [E]⟩,by norm_num [A]⟩
  have b : B.Nonempty := ⟨⟨1,by norm_num [E]⟩,by norm_num [B]⟩
  have proper : A ≠ univ := fun full => b.ne_empty (by rw [← opposite,full,compl_univ])
  have proper' : B ≠ univ := by rw [← opposite]; exact compl_ne_univ.mpr a
  exact ⟨clopen,clopen',a,b,proper,proper',fun connected =>
    proper ((connected A clopen).resolve_left a.ne_empty)⟩

-- PDF 36:26–36. A missing point produces two disjoint open traces.
theorem p036_l31 {E : Set ℝ} (connected : definition_9_4_2 E) :
    ∀ a ∈ E, ∀ b ∈ E, ∀ c, a < c → c < b → c ∈ E := by
  intro a ha b hb c below above
  by_contra missing
  have cover : E ⊆ Iio c ∪ Ioi c := fun x inside =>
    lt_or_gt_of_ne (show x ≠ c from fun same => missing (same ▸ inside))
  obtain ⟨x,_,small,large⟩ := (connected_iff_preconnected E).mp connected
    _ _ isOpen_Iio isOpen_Ioi cover ⟨a,ha,below⟩ ⟨b,hb,above⟩
  exact lt_asymm (show x < c from small) large

-- PDF 36:37–37:11. Work inside [a,b] so the two relative closed
-- pieces are also closed in ℝ. Their extremal points force a gap.
private lemma closedGap {E A B : Set ℝ} {a b : ℝ} (interval : E.OrdConnected)
    (left : IsClosed A) (right : IsClosed B) (cover : E ⊆ A ∪ B)
    (disjoint : ∀ x ∈ E, x ∈ A → x ∈ B → False)
    (ha : a ∈ E ∩ A) (hb : b ∈ E ∩ B) (ordered : a < b) : False := by
  have contained := interval.out ha.1 hb.1
  let c₁ := sSup (A ∩ Icc a b)
  have first : c₁ ∈ A ∩ Icc a b :=
    (left.inter isClosed_Icc).csSup_mem ⟨a,ha.2,le_rfl,ordered.le⟩
      ⟨b,fun _ h => h.2.2⟩
  let c₂ := sInf (B ∩ Icc c₁ b)
  have second : c₂ ∈ B ∩ Icc c₁ b :=
    (right.inter isClosed_Icc).csInf_mem ⟨b,hb.2,first.2.2,le_rfl⟩
      ⟨c₁,fun _ h => h.2.1⟩
  have gap : c₁ < c₂ := lt_of_le_of_ne second.2.1 (fun same =>
    disjoint c₁ (contained first.2) first.1 (same.symm ▸ second.1))
  obtain ⟨x,lower,upper⟩ := exists_between gap
  have bounds : x ∈ Icc a b :=
    ⟨first.2.1.trans lower.le,upper.le.trans second.2.2⟩
  rcases cover (contained bounds) with member | member
  · exact lower.not_ge (le_csSup (show BddAbove (A ∩ Icc a b) from ⟨b,fun _ h => h.2.2⟩)
      ⟨member,bounds⟩)
  exact upper.not_ge (csInf_le (show BddBelow (B ∩ Icc c₁ b) from ⟨c₁,fun _ h => h.2.1⟩)
    ⟨member,lower.le,bounds.2⟩)

theorem p036_l37 {E : Set ℝ} (interval : E.OrdConnected) : definition_9_4_2 E := by
  rw [connected_iff_preconnected,isPreconnected_closed_iff]
  rintro A B left right cover ⟨a,ha⟩ ⟨b,hb⟩
  by_contra missing
  have disjoint (x) (hx : x ∈ E) (first : x ∈ A) (second : x ∈ B) : False :=
    missing ⟨x,hx,first,second⟩
  rcases lt_trichotomy a b with below | same | above
  · exact closedGap interval left right cover disjoint ha hb below
  · exact disjoint a ha.1 ha.2 (same.symm ▸ hb.2)
  exact closedGap interval right left (by rw [union_comm]; exact cover)
    (fun x hx second first => disjoint x hx first second) hb ha above

theorem proposition_9_4 (E : Set ℝ) :
    definition_9_4_2 E ↔ ∀ a ∈ E, ∀ b ∈ E, ∀ c, a < c → c < b → c ∈ E := by
  refine ⟨p036_l31,fun between => p036_l37 ?_⟩
  apply ordConnected_def.mpr
  intro a ha b hb c bounds
  rcases bounds.1.eq_or_lt with rfl | first
  · exact ha
  rcases bounds.2.eq_or_lt with rfl | second
  · exact hb
  exact between a ha b hb c first second

-- PDF 36:29–30. Each finite endpoint can belong to the set or be
-- omitted. An absent bound gives the whole line on that side.
theorem p036_l29 {E : Set ℝ} (inhabited : E.Nonempty) (connected : definition_9_4_2 E) :
    ∃ L U : Set ℝ, E = L ∩ U ∧ (L = univ ∨ ∃ a, L = Ici a ∨ L = Ioi a) ∧
      (U = univ ∨ ∃ b, U = Iic b ∨ U = Iio b) := by
  let L := {t | ∃ a ∈ E, a ≤ t}
  let U := {t | ∃ b ∈ E, t ≤ b}
  refine ⟨L,U,?_,?_,?_⟩
  · ext t
    constructor
    · exact fun ht => ⟨⟨t,ht,le_rfl⟩,⟨t,ht,le_rfl⟩⟩
    rintro ⟨⟨a,ha,below⟩,⟨b,hb,above⟩⟩
    rcases below.eq_or_lt with rfl | first
    · exact ha
    rcases above.eq_or_lt with rfl | second
    · exact hb
    exact p036_l31 connected a ha b hb t first second
  · by_cases bounded : BddBelow E
    · right
      refine ⟨sInf E,?_⟩
      by_cases attained : sInf E ∈ E
      · left
        ext t
        exact ⟨fun ⟨a,ha,h⟩ => (csInf_le bounded ha).trans h,
          fun h => ⟨_,attained,h⟩⟩
      right
      ext t
      constructor
      · rintro ⟨a,ha,h⟩
        exact lt_of_lt_of_le (lt_of_le_of_ne (csInf_le bounded ha)
          (fun same => attained (same.symm ▸ ha))) h
      intro h
      obtain ⟨a,ha,below⟩ := exists_lt_of_csInf_lt inhabited h
      exact ⟨a,ha,below.le⟩
    left
    apply eq_univ_of_forall
    intro t
    obtain ⟨a,ha,below⟩ := not_bddBelow_iff.mp bounded t
    exact ⟨a,ha,below.le⟩
  by_cases bounded : BddAbove E
  · right
    refine ⟨sSup E,?_⟩
    by_cases attained : sSup E ∈ E
    · left
      ext t
      exact ⟨fun ⟨b,hb,h⟩ => h.trans (le_csSup bounded hb),
        fun h => ⟨_,attained,h⟩⟩
    right
    ext t
    constructor
    · rintro ⟨b,hb,h⟩
      exact lt_of_le_of_lt h (lt_of_le_of_ne (le_csSup bounded hb)
        (fun same => attained (same ▸ hb)))
    intro h
    obtain ⟨b,hb,above⟩ := exists_lt_of_lt_csSup inhabited h
    exact ⟨b,hb,above.le⟩
  left
  apply eq_univ_of_forall
  intro t
  obtain ⟨b,hb,above⟩ := not_bddAbove_iff.mp bounded t
  exact ⟨b,hb,above.le⟩

abbrev EndpointClassification := @p036_l29
abbrev ConnectedSpaceByClopens := @definition_9_4_1
abbrev NoSeparation := @p036_l08
abbrev ConnectedSubspace := @definition_9_4_2
abbrev SameInducedConnectedness := @p036_l13
abbrev DisconnectedPuncturedLine := @example_9_4_1
abbrev ConnectedImpliesInterval := @p036_l31
abbrev IntervalImpliesConnected := @p036_l37
abbrev ConnectedRealSets := @proposition_9_4

end
end Zorich.MathematicalAnalysis2.Chapter09
