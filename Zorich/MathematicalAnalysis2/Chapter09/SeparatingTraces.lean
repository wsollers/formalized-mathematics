import Zorich.MathematicalAnalysis2.Chapter09.ConnectedSets

namespace Zorich.MathematicalAnalysis2.Chapter09
noncomputable section
open Set Topology

variable {X : Type*} [TopologicalSpace X]

-- PDF 37:13–14. Both halves are open, hence both are closed.
theorem exercise_9_4_1_a {A : Set X} (both : IsClopen A) : IsClopen (univ \ A) := by
  rw [← compl_eq_univ_sdiff]
  exact ⟨both.isOpen.isClosed_compl,both.isClosed.isOpen_compl⟩

-- PDF 37:15–18. The last condition is the difference between
-- disjointness throughout X and disjointness of the traces on E.
def AmbientSeparation {Y : Type*} (kind : Set Y → Prop) (E : Set Y) : Prop :=
  ∃ U V, kind U ∧ kind V ∧ (E ∩ U).Nonempty ∧ (E ∩ V).Nonempty ∧
    E ⊆ U ∪ V ∧ Disjoint U V

def TraceSeparation {Y : Type*} (kind : Set Y → Prop) (E : Set Y) : Prop :=
  ∃ U V, kind U ∧ kind V ∧ (E ∩ U).Nonempty ∧ (E ∩ V).Nonempty ∧
    E ⊆ U ∪ V ∧ Disjoint (E ∩ U) (E ∩ V)

omit [TopologicalSpace X] in
private lemma noTrace (kind : Set X → Prop) (E : Set X) :
    (∀ U V, kind U → kind V → E ⊆ U ∪ V → (E ∩ U).Nonempty → (E ∩ V).Nonempty →
      (E ∩ (U ∩ V)).Nonempty) ↔ ¬ TraceSeparation kind E := by
  constructor
  · rintro criterion ⟨U,V,first,second,left,right,cover,disjoint⟩
    obtain ⟨x,inside,a,b⟩ := criterion U V first second cover left right
    exact disjoint_left.mp disjoint ⟨inside,a⟩ ⟨inside,b⟩
  intro impossible U V first second cover left right
  by_contra missing
  exact impossible ⟨U,V,first,second,left,right,cover,disjoint_left.mpr
    (fun x a b => missing ⟨x,a.1,a.2,b.2⟩)⟩

theorem exercise_9_4_1_b_corrected (E : Set X) :
    (definition_9_4_2 E ↔ ¬ TraceSeparation IsOpen E) ∧
    (definition_9_4_2 E ↔ ¬ TraceSeparation IsClosed E) := by
  rw [connected_iff_preconnected]
  exact ⟨noTrace IsOpen E,isPreconnected_closed_iff.trans (noTrace IsClosed E)⟩

-- A dense disconnected subset of a connected space cannot be
-- separated by disjoint ambient closed sets: they cover its closure.
theorem p037_l17_closed :
    let E := {x : ℝ | x ≠ 0}
    ¬ definition_9_4_2 E ∧ ¬ AmbientSeparation IsClosed E := by
  intro E
  refine ⟨example_9_4_1.2.2.2.2.2.2,?_⟩
  rintro ⟨U,V,first,second,⟨a,_,ha⟩,⟨b,_,hb⟩,cover,apart⟩
  have dense : Dense E := dense_compl_singleton 0
  have whole : (univ : Set ℝ) ⊆ U ∪ V :=
    fun x _ => closure_minimal cover (first.union second) (dense x)
  have connected : definition_9_4_2 (univ : Set ℝ) := p036_l37 ordConnected_univ
  obtain ⟨x,_,left,right⟩ := isPreconnected_closed_iff.mp
    ((connected_iff_preconnected _).mp connected) U V first second whole
    ⟨a,mem_univ _,ha⟩ ⟨b,mem_univ _,hb⟩
  exact disjoint_left.mp apart left right

namespace RayTopology

-- Adjoin the complement of B to the open sets. At a point of B
-- a neighborhood still contains an ordinary open neighborhood.
-- Elsewhere it suffices to contain that neighborhood minus B.
@[implicit_reducible]
def refineAlong (B : Set X) : TopologicalSpace X where
  IsOpen U := ∀ p ∈ U, ∃ G : Set X, IsOpen G ∧ p ∈ G ∧
    ∀ q ∈ G, (p ∈ B ∨ q ∉ B) → q ∈ U
  isOpen_univ p _ := ⟨univ,isOpen_univ,mem_univ p,fun q _ _ => mem_univ q⟩
  isOpen_inter U V first second := by
    intro p both
    obtain ⟨G,opened,contains,inside⟩ := first p both.1
    obtain ⟨H,opened',contains',inside'⟩ := second p both.2
    exact ⟨G ∩ H,opened.inter opened',⟨contains,contains'⟩,fun q member allowed =>
      ⟨inside q member.1 allowed,inside' q member.2 allowed⟩⟩
  isOpen_sUnion A family := by
    intro p member
    obtain ⟨U,chosen,contains⟩ := mem_sUnion.mp member
    obtain ⟨G,opened,belongs,inside⟩ := family U chosen p contains
    exact ⟨G,opened,belongs,fun q h allowed => mem_sUnion.mpr ⟨U,chosen,inside q h allowed⟩⟩

variable {B U V : Set X} {a : X}

lemma finer (B : Set X) (opened : IsOpen U) : IsOpen[refineAlong B] U :=
  fun _ member => ⟨U,opened,member,fun _ belongs _ => belongs⟩

lemma hausdorff [T2Space X] (B : Set X) : @T2Space X (refineAlong B) := by
  refine @T2Space.mk X (refineAlong B) ?_
  intro x y different
  obtain ⟨G,H,first,second,inside,inside',apart⟩ := t2_separation different
  exact ⟨G,H,finer B first,finer B second,inside,inside',apart⟩

lemma disconnected [T2Space X] (outside : a ∉ B) (inhabited : B.Nonempty) :
    ¬ @definition_9_4_2 X (refineAlong B) (insert a B) := by
  have opened : IsOpen[refineAlong B] Bᶜ :=
    fun p _ => ⟨univ,isOpen_univ,mem_univ _,fun q _ allowed =>
      allowed.resolve_left (show p ∉ B from by assumption)⟩
  apply mt ((@exercise_9_4_1_b_corrected X (refineAlong B) _).1.mp)
  apply not_not.mpr
  obtain ⟨b,member⟩ := inhabited
  refine ⟨Bᶜ,{a}ᶜ,opened,finer B isClosed_singleton.isOpen_compl,
    ⟨a,mem_insert _ _,outside⟩,⟨b,mem_insert_of_mem _ member,?_⟩,?_,?_⟩
  · exact fun same => outside ((mem_singleton_iff.mp same) ▸ member)
  · rintro x (rfl | belongs)
    · exact .inl outside
    exact .inr (fun same => outside ((mem_singleton_iff.mp same) ▸ belongs))
  apply disjoint_left.mpr
  rintro x ⟨rfl | belongs,missing⟩ second
  · exact second.2 rfl
  exact missing belongs

private lemma interiorAtRay (opened : IsOpen[refineAlong B] U) {p : X}
    (member : p ∈ B) (inside : p ∈ U) : p ∈ interior U := by
  obtain ⟨G,ordinary,contains,sub⟩ := opened p inside
  exact mem_interior.mpr ⟨G,fun q h => sub q h (.inl member),ordinary,contains⟩

-- Separation would put the connected ray wholly on one side.
-- A neighborhood of the endpoint then meets that side off the ray.
private lemma meet (connected : IsPreconnected B) (accumulates : a ∈ closure B)
    (dense : Dense Bᶜ) (first : IsOpen[refineAlong B] U) (second : IsOpen[refineAlong B] V)
    (left : a ∈ U) (right : (insert a B ∩ V).Nonempty)
    (cover : insert a B ⊆ U ∪ V) (apart : Disjoint U V) : False := by
  obtain ⟨b,rfl | member,belongs⟩ := right
  · exact disjoint_left.mp apart left belongs
  have covered : B ⊆ interior U ∪ interior V := by
    intro p hp
    rcases cover (mem_insert_of_mem a hp) with h | h
    · exact .inl (interiorAtRay first hp h)
    exact .inr (interiorAtRay second hp h)
  have entire : B ⊆ interior V := by
    intro p hp
    rcases covered hp with h | h
    · obtain ⟨x,_,u,v⟩ := connected _ _ isOpen_interior isOpen_interior covered
        ⟨p,hp,h⟩ ⟨b,member,interiorAtRay second member belongs⟩
      exact (disjoint_left.mp apart (interior_subset u) (interior_subset v)).elim
    exact h
  obtain ⟨G,opened,contains,sub⟩ := first a left
  obtain ⟨p,hp,inRay⟩ := mem_closure_iff.mp accumulates G opened contains
  obtain ⟨q,outside,hq,near⟩ :=
    dense.exists_mem_open (opened.inter isOpen_interior) ⟨p,hp,entire inRay⟩
  exact disjoint_left.mp apart (sub q hq (.inr outside)) (interior_subset near)

lemma noOpenSeparation (connected : IsPreconnected B) (accumulates : a ∈ closure B)
    (dense : Dense Bᶜ) :
    ¬ AmbientSeparation (IsOpen[refineAlong B]) (insert a B) := by
  rintro ⟨G,H,first,second,left,right,cover,apart⟩
  rcases cover (mem_insert _ _) with h | h
  · exact meet connected accumulates dense first second h right cover apart
  exact meet connected accumulates dense second first h left
    (by rw [union_comm]; exact cover) apart.symm

end RayTopology

-- Take the positive horizontal ray and its missing endpoint.
theorem p037_l17_open :
    ∃ (τ : TopologicalSpace (ℝ × ℝ)) (E : Set (ℝ × ℝ)),
      @T2Space _ τ ∧ ¬ @definition_9_4_2 _ τ E ∧ ¬ AmbientSeparation (IsOpen[τ]) E := by
  let f := fun t : ℝ => (t,(0:ℝ))
  let B := f '' Ioi 0
  have continuous : Continuous f := by unfold f; fun_prop
  have interval : definition_9_4_2 (Ioi (0:ℝ)) := p036_l37 ordConnected_Ioi
  have connected : IsPreconnected B :=
    ((connected_iff_preconnected _).mp interval).image f continuous.continuousOn
  have outside : f 0 ∉ B := by
    rintro ⟨x,positive,equal⟩
    exact (show 0 < x from positive).ne' (congrArg Prod.fst equal)
  have accumulates : f 0 ∈ closure B :=
    mem_closure_image continuous.continuousAt (by rw [closure_Ioi]; exact self_mem_Ici)
  have dense : Dense Bᶜ := by
    intro p
    let line := fun y : ℝ => (p.1,y)
    have along : Continuous line := by unfold line; fun_prop
    apply map_mem_closure along (dense_compl_singleton (0:ℝ) p.2)
    rintro y nonzero ⟨x,_,same⟩
    exact nonzero (show y = 0 from (congrArg Prod.snd same).symm)
  exact ⟨RayTopology.refineAlong B,insert (f 0) B,RayTopology.hausdorff B,
    RayTopology.disconnected outside ((show (Ioi (0:ℝ)).Nonempty from nonempty_Ioi).image f),
    RayTopology.noOpenSeparation connected accumulates dense⟩

theorem exercise_9_4_1_b_obstruction :
    (∃ E : Set ℝ, ¬ definition_9_4_2 E ∧ ¬ AmbientSeparation IsClosed E) ∧
    (∃ (τ : TopologicalSpace (ℝ × ℝ)) (E : Set (ℝ × ℝ)),
      @T2Space _ τ ∧ ¬ @definition_9_4_2 _ τ E ∧ ¬ AmbientSeparation (IsOpen[τ]) E) :=
  ⟨⟨_,p037_l17_closed⟩,p037_l17_open⟩

abbrev ComplementOfClopen := @exercise_9_4_1_a
abbrev DisjointTracesCriterion := @exercise_9_4_1_b_corrected
abbrev AmbientSeparationObstructions := @exercise_9_4_1_b_obstruction
abbrev NoAmbientClosedSeparation := @p037_l17_closed
abbrev NoAmbientOpenSeparation := @p037_l17_open

end
end Zorich.MathematicalAnalysis2.Chapter09
