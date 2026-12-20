import Lebl.TastyBitsOfSeveralComplexVariables.Chapter06.Components
import Mathlib.RingTheory.Ideal.Operations

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
open Chapter01 Filter Set
open scoped Topology
variable {n : ℕ} {p : Space n} {X Y Z : Set (Space n)}

def Below (p : Space n) (Y X : Set (Space n)) := ∀ᶠ z in 𝓝 p, z ∈ Y → z ∈ X

lemma Below.trans (a : Below p X Y) (b : Below p Y Z) : Below p X Z := by
  filter_upwards [a,b] with z h k using k ∘ h

lemma below_iff (h : EquationsAt p X) :
    Below p Y X ↔ VanishingIdeal p X ≤ VanishingIdeal p Y := by
  obtain ⟨_,A,e⟩ := exercise_6_5_3 h
  rw [p183_l49 A]
  constructor
  · intro l
    filter_upwards [l,e] with _ u v using fun t => Eq.mpr v (u t)
  · intro l
    filter_upwards [l,e] with _ u v using fun t => Eq.mp v (u t)

def Pieces (p : Space n) (X : Set (Space n)) (s : Finset (Set (Space n))) :=
  (∀ Y ∈ s, EquationsAt p Y ∧ p ∈ Y ∧ ¬ definition_6_7_1 Y p) ∧
  ∀ᶠ z in 𝓝 p, z ∈ X ↔ ∃ Y ∈ s, z ∈ Y

def Irredundant (p : Space n) (s : Finset (Set (Space n))) :=
  ∀ Y ∈ s, ∀ Z ∈ s, Below p Y Z → Y = Z

private lemma finite_cover (a : EquationsAt p X) : ∃ s, Pieces p X s := by
  classical
  have induct (J : Ideal (O p)) : ∀ T, EquationsAt p T → VanishingIdeal p T = J →
      ∃ s, Pieces p T s := by
    induction J using (theorem_6_4_1 p).wf.induction with
    | h J ih =>
      rintro T hT rfl
      by_cases m : p ∈ T
      · by_cases r : definition_6_7_1 T p
        · obtain ⟨_,A,B,u,v,e,i,j⟩ := r
          have iv : VanishingIdeal p T < VanishingIdeal p A := by
            refine lt_of_le_not_ge ((below_iff hT).mp ?_) ?_
            · filter_upwards [e] with _ w using fun t => Eq.mpr w (Or.inl t)
            · intro l
              apply j
              filter_upwards [e,(below_iff u).mpr l] with _ w f using fun t => f (Eq.mpr w (Or.inr t))
          have jv : VanishingIdeal p T < VanishingIdeal p B := by
            refine lt_of_le_not_ge ((below_iff hT).mp ?_) ?_
            · filter_upwards [e] with _ w using fun t => Eq.mpr w (Or.inr t)
            · intro l
              apply i
              filter_upwards [e,(below_iff v).mpr l] with _ w f using fun t => f (Eq.mpr w (Or.inl t))
          obtain ⟨s,hs,es⟩ := ih _ iv A u rfl
          obtain ⟨t,ht,et⟩ := ih _ jv B v rfl
          refine ⟨s ∪ t,fun Y l => (Finset.mem_union.mp l).elim (hs Y) (ht Y),?_⟩
          filter_upwards [e,es,et] with z h b c
          rw [show z ∈ T ↔ z ∈ A ∪ B from iff_of_eq h,mem_union,b,c]
          simp only [Finset.mem_union,or_and_right,exists_or]
        · exact ⟨{T},by simpa using And.intro hT (And.intro m r),
            Eventually.of_forall fun _ => by simp⟩
      · obtain ⟨V,F,o,y,d,e⟩ := hT
        obtain ⟨f,hf,ne⟩ := not_forall.mp (mt (e p y).mpr m) |>.imp
          fun _ h => Classical.not_imp.mp h
        refine ⟨∅,by simp,?_⟩
        filter_upwards [o.mem_nhds y,
          (d f hf).continuousOn.continuousAt (o.mem_nhds y) |>.eventually_ne ne] with z hz nz
        exact iff_of_false (fun q => nz ((e _ hz).mp q _ hf)) (by simp)
  exact induct _ X a rfl

theorem proposition_6_7_3 (a : EquationsAt p X) :
    ∃ s, Pieces p X s ∧ Irredundant p s := by
  classical
  obtain ⟨t,h⟩ := finite_cover a
  have u : ∃ k, ∃ s, Pieces p X s ∧ s.card = k := ⟨_,t,h,rfl⟩
  obtain ⟨s,b,e⟩ := Nat.find_spec u
  refine ⟨s,b,?_⟩
  intro Y y Z z l
  by_contra ne
  have v : Pieces p X (s.erase Y) := by
    refine ⟨fun _ m => b.1 _ (Finset.mem_of_mem_erase m),?_⟩
    filter_upwards [b.2,l] with x hx i
    rw [hx]
    constructor
    · rintro ⟨T,m,q⟩
      by_cases r : T = Y
      · subst T; exact ⟨Z,Finset.mem_erase.mpr ⟨Ne.symm ne,z⟩,i q⟩
      exact ⟨T,Finset.mem_erase.mpr ⟨r,m⟩,q⟩
    · rintro ⟨T,m,q⟩
      exact ⟨T,Finset.mem_of_mem_erase m,q⟩
  exact (Finset.card_erase_lt_of_mem y).not_ge
    (e.symm ▸ Nat.find_min' u (show ∃ t, Pieces p X t ∧ t.card = (s.erase Y).card from ⟨_,v,rfl⟩))
abbrev IrredundantGermDecomposition := @proposition_6_7_3

variable {s : Finset (Set (Space n))}

lemma Pieces.below (b : Pieces p X s) (m : Y ∈ s) : Below p Y X :=
  b.2.mono fun _ t u => t.mpr ⟨_,m,u⟩

lemma Pieces.capture (b : Pieces p X s) (h : EquationsAt p Y) (m : p ∈ Y)
    (r : ¬ definition_6_7_1 Y p) (l : Below p Y X) :
    ∃ Z ∈ s, Below p Y Z := by
  have u : s.inf (VanishingIdeal p) ≤ VanishingIdeal p Y := by
    intro a q
    obtain ⟨f,d,rfl⟩ := represent a
    have e (T) (t : T ∈ s) : ∀ᶠ z in 𝓝 p, z ∈ T → f z = 0 :=
      mem_van.mp ((show s.inf (VanishingIdeal p) ≤ VanishingIdeal p T from Finset.inf_le t) q)
    apply mem_van.mpr
    filter_upwards [l,b.2,(eventually_all_finset s).mpr e] with z v w j
    intro a
    obtain ⟨T,t,i⟩ := w.mp (v a)
    exact j T t i
  obtain ⟨Z,t,j⟩ := (exercise_6_7_1_forward h m r).inf_le'.mp u
  exact ⟨Z,t,(below_iff (b.1 _ t).1).mpr j⟩

theorem p194_l18_unique (b : Pieces p X s) (a : Irredundant p s) :
    p194_l17 X Y p ↔ ∃ Z ∈ s, Y =ᶠ[𝓝 p] Z := by
  refine ⟨?_,?_⟩
  · rintro ⟨h,m,r,l,t⟩
    obtain ⟨Z,i,j⟩ := b.capture h m r l
    exact ⟨Z,i,(t Z (b.1 _ i).1 (b.1 _ i).2.2 j (b.below i)).symm⟩
  rintro ⟨Z,i,e⟩
  obtain ⟨h,m,r⟩ := b.1 _ i
  have f : EquationsAt p Y := by
    obtain ⟨V,F,o,t,d,u⟩ := h
    obtain ⟨W,v,w,k⟩ := _root_.mem_nhds_iff.mp e
    exact ⟨_,F,o.inter w,⟨t,k⟩,fun _ q => (d _ q).mono inter_subset_left,
      fun x q => (iff_of_eq (v q.2)).trans (u x q.1)⟩
  have t : p ∈ Y := Eq.mpr e.self_of_nhds m
  have u : Below p Y Z := e.mono fun _ v => Eq.mp v
  have v : Below p Z Y := e.mono fun _ v => Eq.mpr v
  refine ⟨f,t,(exercise_6_7_1 f t).mpr (by rw [p183_l40 e]; exact exercise_6_7_1_forward h m r),
    u.trans (b.below i),?_⟩
  intro W g c y x
  obtain ⟨T,j,q⟩ := b.capture g (y.self_of_nhds t) c x
  have eq := a _ i _ j ((v.trans y).trans q)
  subst T
  filter_upwards [q.trans v,y] with _ l k using propext ⟨l,k⟩
abbrev ComponentsAreIntrinsic := @p194_l18_unique

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
