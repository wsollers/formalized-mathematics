import Kinsey.TopologyOfSurfaces.Chapter10.JordanBoundary
import Kinsey.TopologyOfSurfaces.Chapter10.PlaneArcs

/-!
Cutting the inside of a planar loop. Two closed sets with connected intersection
which separately do not part two points do not part them together; hence an arc
across the inside of a loop divides it into the insides of two loops.
-/
namespace Kinsey.TopologyOfSurfaces.Chapter10.Tiling
open Set Metric Bornology Complex Topology PlaneLogs
noncomputable section

lemma off {K : Set ℂ} {x y : ℂ} (h : y ∈ connectedComponentIn Kᶜ x) : x ∉ K := by
  intro k
  rw [connectedComponentIn_eq_empty (F := Kᶜ) (fun n : x ∈ Kᶜ => n k)] at h
  exact h

private lemma joined_log {K : Set ℂ} (cK : IsClosed K) {x y : ℂ}
    (h : y ∈ connectedComponentIn Kᶜ x) : Logged fun z : K => (z.val-x)/(z.val-y) := by
  have path := cK.isOpen_compl.connectedComponentIn.isConnected_iff_isPathConnected.mp
    ⟨⟨y,h⟩,isPreconnected_connectedComponentIn⟩
  have j := path.joinedIn x (mem_connectedComponentIn (off h)) y h
  let γ := j.somePath
  have out (z : K) : z.val ∈ (range γ)ᶜ := by
    rintro ⟨t,ht⟩
    exact connectedComponentIn_subset _ _ (j.somePath_mem t) (ht ▸ z.2)
  have l := (logged_path γ.toContinuousMap Subset.rfl).comp
    (⟨fun z : K => ⟨z.val,out z⟩,by fun_prop⟩ : C(K,↥((range γ)ᶜ)))
  exact l.congr fun z => by
    change (z.val-γ 0)/(z.val-γ 1) = _
    rw [γ.source,γ.target]

/-- Two points which neither of two closed sets separates are not separated by the
union, if the two sets meet in a connected set. -/
theorem janiszewski {K L : Set ℂ} (cK : IsClosed K) (cL : IsClosed L)
    (conn : IsPreconnected (K ∩ L)) {x y : ℂ} (jK : y ∈ connectedComponentIn Kᶜ x)
    (jL : y ∈ connectedComponentIn Lᶜ x) (b : IsBounded (connectedComponentIn (K ∪ L)ᶜ x)) :
    y ∈ connectedComponentIn (K ∪ L)ᶜ x := by
  classical
  by_contra apart
  obtain ⟨P,hP⟩ := joined_log cK jK
  obtain ⟨Q,hQ⟩ := joined_log cL jL
  have y' {M : Set ℂ} (h : y ∈ connectedComponentIn Mᶜ x) : y ∉ M :=
    connectedComponentIn_subset _ _ h
  have nz {z : ℂ} (h : z ∈ K ∪ L) : (z-x)/(z-y) ≠ 0 := by
    refine div_ne_zero (sub_ne_zero.mpr ?_) (sub_ne_zero.mpr ?_)
    · rintro rfl
      exact h.elim (off jK) (off jL)
    · rintro rfl
      exact h.elim (y' jK) (y' jL)
  obtain ⟨c,hc,agree⟩ : ∃ c : ℂ, exp c = 1 ∧
      ∀ z (k : z ∈ K) (l : z ∈ L), P ⟨z,k⟩ = Q ⟨z,l⟩ + c := by
    by_cases ne : (K ∩ L).Nonempty
    · obtain ⟨a,ka,la⟩ := ne
      refine ⟨P ⟨a,ka⟩ - Q ⟨a,la⟩,?_,?_⟩
      · rw [exp_sub,hP,hQ]
        exact div_self (nz (Or.inl ka))
      · letI : PreconnectedSpace ↥(K ∩ L) := isPreconnected_iff_preconnectedSpace.mp conn
        intro z k l
        have h := Complex.isCoveringMap_exp.eq_of_comp_eq
          (g₁ := fun z : ↥(K ∩ L) => P ⟨z,z.2.1⟩)
          (g₂ := fun z : ↥(K ∩ L) => Q ⟨z,z.2.2⟩ + (P ⟨a,ka⟩ - Q ⟨a,la⟩))
          (P.continuous.comp (continuous_subtype_val.subtype_mk _))
          ((Q.continuous.comp (continuous_subtype_val.subtype_mk _)).add continuous_const)
          ?_ ⟨a,ka,la⟩ (by simp)
        · exact congrFun h ⟨z,k,l⟩
        · funext w
          apply Subtype.ext
          change exp (P ⟨w,w.2.1⟩) = exp (Q ⟨w,w.2.2⟩ + (P ⟨a,ka⟩ - Q ⟨a,la⟩))
          rw [exp_add,exp_sub,hP,hP,hQ,hQ]
          change (w.val-x)/(w.val-y) = (w.val-x)/(w.val-y)*(((a-x)/(a-y))/((a-x)/(a-y)))
          rw [div_self (nz (Or.inl ka)),mul_one]
    · exact ⟨0,exp_zero,fun z k l => absurd ⟨z,k,l⟩ ne⟩
  let F (z : ℂ) : ℂ := if h : z ∈ K then P ⟨z,h⟩ else
    if k : z ∈ L then Q ⟨z,k⟩ + c else 0
  have onK (z : K) : F z = P z := dif_pos z.2
  have onL (z : L) : F z = Q z + c := by
    by_cases h : z.val ∈ K
    · exact (dif_pos h).trans (agree z h z.2)
    · exact (dif_neg h).trans (dif_pos z.2)
  have cF : ContinuousOn F (K ∪ L) := by
    refine ContinuousOn.union_of_isClosed ?_ ?_ cK cL
    · exact continuousOn_iff_continuous_restrict.mpr (P.continuous.congr fun z => (onK z).symm)
    · exact continuousOn_iff_continuous_restrict.mpr
        ((Q.continuous.add continuous_const).congr fun z => (onL z).symm)
  refine one_ne_zero (independent (cK.union cL) (p := x) (q := y) (m := 1) (n := -1)
    (fun h => h.elim (off jK) (off jL)) (fun h => h.elim (y' jK) (y' jL)) b apart
    ⟨⟨fun z => F z,continuousOn_iff_continuous_restrict.mp cF⟩,fun z => ?_⟩)
  change exp (F z) = (z.val-x)^(1:ℤ)*(z.val-y)^(-1:ℤ)
  rw [zpow_one,zpow_neg_one,← div_eq_mul_inv]
  rcases z with ⟨z,h | h⟩
  · rw [onK ⟨z,h⟩,hP]
  · rw [onL ⟨z,h⟩,exp_add,hc,mul_one,hQ]

/-- The bounded side of a set. -/
def inside (C : Set ℂ) : Set ℂ := {z | z ∉ C ∧ IsBounded (connectedComponentIn Cᶜ z)}

/-- The rest of the plane. -/
def outside (C : Set ℂ) : Set ℂ := (inside C ∪ C)ᶜ

lemma inside_off {C : Set ℂ} {z : ℂ} (h : z ∈ inside C) : z ∉ C := h.1

lemma outside_off {C : Set ℂ} {z : ℂ} (h : z ∈ outside C) : z ∉ C := fun k => h (Or.inr k)

lemma Loop.separates {C : Set ℂ} (h : Loop C) : separates C (outside C) (inside C) := by
  obtain ⟨A,B,s⟩ := theorem_10_14 C h
  have split := s.1
  have d := s.2.1
  have uA := s.2.2.2.2.1
  have bB := s.2.2.2.2.2.1
  have hA := s.2.2.2.2.2.2.1
  have hB := s.2.2.2.2.2.2.2
  have eB : inside C = B := by
    ext z
    constructor
    · rintro ⟨hz,b⟩
      rcases split.le hz with k | k
      · exact absurd (hA z k ▸ b) uA
      · exact k
    · exact fun k => ⟨split.ge (Or.inr k),(hB z k).symm ▸ bB⟩
  have eA : outside C = A := by
    unfold outside
    rw [compl_union,split,eB]
    ext z
    constructor
    · rintro ⟨n,k | k⟩
      · exact k
      · exact absurd k n
    · exact fun k => ⟨fun l => disjoint_left.mp d k l,Or.inl k⟩
  rw [eA,eB]
  exact s

section
variable {C : Set ℂ} (h : Loop C)
include h

lemma Loop.closed : IsClosed C := h.compact.isClosed

lemma inside_component {z : ℂ} (hz : z ∈ inside C) : connectedComponentIn Cᶜ z = inside C :=
  h.separates.2.2.2.2.2.2.2 z hz

lemma outside_component {z : ℂ} (hz : z ∈ outside C) : connectedComponentIn Cᶜ z = outside C :=
  h.separates.2.2.2.2.2.2.1 z hz

lemma inside_nonempty : (inside C).Nonempty := h.separates.2.2.2.1

lemma outside_nonempty : (outside C).Nonempty := h.separates.2.2.1

lemma inside_open : IsOpen (inside C) := by
  obtain ⟨z,hz⟩ := inside_nonempty h
  exact inside_component h hz ▸ h.closed.isOpen_compl.connectedComponentIn

lemma outside_open : IsOpen (outside C) := by
  obtain ⟨z,hz⟩ := outside_nonempty h
  exact outside_component h hz ▸ h.closed.isOpen_compl.connectedComponentIn

lemma inside_connected : IsConnected (inside C) := by
  obtain ⟨z,hz⟩ := inside_nonempty h
  exact ⟨⟨z,hz⟩,inside_component h hz ▸ isPreconnected_connectedComponentIn⟩

lemma outside_connected : IsConnected (outside C) := by
  obtain ⟨z,hz⟩ := outside_nonempty h
  exact ⟨⟨z,hz⟩,outside_component h hz ▸ isPreconnected_connectedComponentIn⟩

lemma inside_bounded : IsBounded (inside C) := h.separates.2.2.2.2.2.1

lemma outside_unbounded : ¬ IsBounded (outside C) := h.separates.2.2.2.2.1

lemma inside_frontier : frontier (inside C) = C := (jordan_boundary h h.separates).2

lemma outside_frontier : frontier (outside C) = C := (jordan_boundary h h.separates).1

lemma inside_closure : closure (inside C) = inside C ∪ C := by
  rw [closure_eq_self_union_frontier,inside_frontier h]

lemma outside_closure : closure (outside C) = outside C ∪ C := by
  rw [closure_eq_self_union_frontier,outside_frontier h]

lemma sheet_compact : IsCompact (inside C ∪ C) := by
  rw [← inside_closure h]
  exact (inside_bounded h).isCompact_closure

/-- A connected set off the loop which meets the inside lies in it. -/
lemma stay_inside {T : Set ℂ} (hT : IsPreconnected T) (d : ∀ z ∈ T, z ∉ C) {z : ℂ}
    (hz : z ∈ T) (k : z ∈ inside C) : T ⊆ inside C :=
  (hT.subset_connectedComponentIn hz d).trans (inside_component h k).le

lemma stay_outside {T : Set ℂ} (hT : IsPreconnected T) (d : ∀ z ∈ T, z ∉ C) {z : ℂ}
    (hz : z ∈ T) (k : z ∈ outside C) : T ⊆ outside C :=
  (hT.subset_connectedComponentIn hz d).trans (outside_component h k).le

/-- The inside is recognized by its boundary. -/
lemma inside_unique {V : Set ℂ} (oV : IsOpen V) (cV : IsConnected V) (bV : IsBounded V)
    (d : ∀ z ∈ V, z ∉ C) (f : frontier V ⊆ C) : inside C = V := by
  obtain ⟨z,hz⟩ := cV.nonempty
  have sub := cV.isPreconnected.subset_connectedComponentIn hz d
  have eq : connectedComponentIn Cᶜ z = V := by
    refine Subset.antisymm ?_ sub
    refine isPreconnected_connectedComponentIn.subset_of_closure_inter_subset oV
      ⟨z,mem_connectedComponentIn (d z hz),hz⟩ ?_
    rintro w ⟨hw,k⟩
    by_contra n
    exact connectedComponentIn_subset _ _ k (f (oV.frontier_eq ▸ ⟨hw,n⟩))
  rw [← eq]
  exact (inside_component h ⟨d z hz,eq ▸ bV⟩).symm

end

lemma inside_injective {C D : Set ℂ} (h : Loop C) (k : Loop D) (e : inside C = inside D) :
    C = D := by
  rw [← inside_frontier h,e,inside_frontier k]

private lemma half_inside {A B S : Set ℂ} (h : Loop (A ∪ B)) (k : Loop (A ∪ S))
    (across : S ⊆ inside (A ∪ B) ∪ (A ∪ B)) :
    inside (A ∪ S) ⊆ inside (A ∪ B) \ S ∧ outside (A ∪ B) ⊆ outside (A ∪ S) := by
  have E : ∀ z ∈ outside (A ∪ B), z ∉ A ∪ S := by
    rintro z hz (a | s)
    · exact hz (Or.inr (Or.inl a))
    · exact hz (across s)
  have far : outside (A ∪ B) ⊆ outside (A ∪ S) := by
    obtain ⟨z,hz⟩ := outside_nonempty h
    by_cases i : z ∈ inside (A ∪ S)
    · exact absurd ((inside_bounded k).subset
        (stay_inside k (outside_connected h).isPreconnected E hz i)) (outside_unbounded h)
    · exact stay_outside k (outside_connected h).isPreconnected E hz
        (fun l => l.elim i (E z hz))
  refine ⟨fun z hz => ?_,far⟩
  have d : Disjoint (inside (A ∪ S)) (closure (outside (A ∪ B))) := by
    refine Disjoint.closure_right ?_ (inside_open k)
    exact disjoint_left.mpr fun w hw ho => far ho (Or.inl hw)
  have n := disjoint_left.mp d hz
  rw [outside_closure h] at n
  refine ⟨?_,fun s => hz.1 (Or.inr s)⟩
  by_contra m
  exact n (Or.inl fun l => l.elim m fun c => n (Or.inr c))

/-- An arc across the inside of a loop cuts it into the insides of two loops. -/
theorem theta {A B S : Set ℂ} {p q : ℂ} (a : Arc A p q) (b : Arc B p q) (s : Arc S p q)
    (meet : A ∩ B ⊆ {p,q}) (across : S ⊆ inside (A ∪ B) ∪ {p,q}) :
    Loop (A ∪ S) ∧ Loop (B ∪ S) ∧ Disjoint (inside (A ∪ S)) (inside (B ∪ S)) ∧
      inside (A ∪ S) ∪ inside (B ∪ S) = inside (A ∪ B) \ S := by
  have cross {D : Set ℂ} (hD : D ⊆ A ∪ B) : D ∩ S ⊆ {p,q} := by
    rintro z ⟨d,t⟩
    exact (across t).resolve_left fun i => i.1 (hD d)
  have h := loop_of_arcs a b meet
  have h1 := loop_of_arcs a s (cross subset_union_left)
  have h2 := loop_of_arcs b s (cross subset_union_right)
  have pq : ({p,q} : Set ℂ) ⊆ A ∪ B := by
    rintro z (rfl | rfl)
    · exact Or.inl a.left
    · exact Or.inl a.right
  have sub : S ⊆ inside (A ∪ B) ∪ (A ∪ B) := across.trans (union_subset_union_right _ pq)
  obtain ⟨i1,o1⟩ := half_inside h h1 sub
  have h' : Loop (B ∪ A) := union_comm A B ▸ h
  obtain ⟨i2,o2⟩ := half_inside h' h2 (by rwa [union_comm B A])
  rw [union_comm B A] at i2 o2
  have d : Disjoint (inside (A ∪ S)) (inside (B ∪ S)) := by
    refine disjoint_left.mpr fun z z1 z2 => ?_
    have s1 : inside (A ∪ S) ⊆ inside (B ∪ S) :=
      stay_inside h2 (inside_connected h1).isPreconnected (fun w hw k => k.elim
        (fun k => (i1 hw).1.1 (Or.inr k)) (i1 hw).2) z1 z2
    have s2 : inside (B ∪ S) ⊆ inside (A ∪ S) :=
      stay_inside h1 (inside_connected h2).isPreconnected (fun w hw k => k.elim
        (fun k => (i2 hw).1.1 (Or.inl k)) (i2 hw).2) z2 z1
    have e := inside_injective h1 h2 (Subset.antisymm s1 s2)
    obtain ⟨m,hm,n1,n2⟩ := a.middle
    have off : m ∉ ({p,q} : Set ℂ) := fun k => k.elim n1 n2
    rcases e.le (Or.inl hm) with k | k
    · exact off (meet ⟨hm,k⟩)
    · exact off (cross subset_union_left ⟨hm,k⟩)
  refine ⟨h1,h2,d,Subset.antisymm (union_subset i1 i2) fun z hz => ?_⟩
  by_contra n
  have n1 : z ∉ inside (A ∪ S) := fun k => n (Or.inl k)
  have n2 : z ∉ inside (B ∪ S) := fun k => n (Or.inr k)
  have z1 : z ∈ outside (A ∪ S) := fun k => k.elim n1
    fun k => k.elim (fun k => hz.1.1 (Or.inl k)) hz.2
  have z2 : z ∈ outside (B ∪ S) := fun k => k.elim n2
    fun k => k.elim (fun k => hz.1.1 (Or.inr k)) hz.2
  obtain ⟨e,he⟩ := outside_nonempty h
  have whole : (A ∪ S) ∪ (B ∪ S) = (A ∪ B) ∪ S := by
    ext w; simp only [mem_union]; tauto
  have shared : (A ∪ S) ∩ (B ∪ S) = S := by
    rw [← inter_union_distrib_right]
    refine union_eq_right.mpr (meet.trans ?_)
    rintro w (rfl | rfl)
    · exact s.left
    · exact s.right
  have zo : z ∉ (A ∪ B) ∪ S := fun k => k.elim hz.1.1 hz.2
  have small : connectedComponentIn ((A ∪ B) ∪ S)ᶜ z ⊆ inside (A ∪ B) :=
    stay_inside h isPreconnected_connectedComponentIn
      (fun w hw k => connectedComponentIn_subset _ _ hw (Or.inl k))
      (mem_connectedComponentIn zo) hz.1
  have j := janiszewski h1.closed h2.closed (by rw [shared]; exact s.connected) (x := z) (y := e)
    (by rw [outside_component h1 z1]; exact o1 he) (by rw [outside_component h2 z2]; exact o2 he)
    (by rw [whole]; exact (inside_bounded h).subset small)
  rw [whole] at j
  exact he (Or.inl (small j))

end
end Kinsey.TopologyOfSurfaces.Chapter10.Tiling
