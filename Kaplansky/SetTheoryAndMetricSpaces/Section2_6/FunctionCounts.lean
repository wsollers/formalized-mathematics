import Kaplansky.SetTheoryAndMetricSpaces.Section2_6.Exponentiation

noncomputable section
namespace Kaplansky.SetTheoryAndMetricSpaces.Section2_6
open Set Function Cardinal
universe u

theorem exercise_7 (D E : Type u) :
    (∀ f : E → D, BijOn (fun x => (x, f x)) Set.univ (functionGraph f)) ∧
    (Infinite D → #E ≤ #D → #(E ↪ D) = #D ^ #E) := by
  refine ⟨?_, ?_⟩
  · intro f
    exact (show Injective (fun x : E => (x, f x)) from fun _ _ h => congrArg Prod.fst h).injOn.bijOn_image
  · intro hD hED
    rw [Cardinal.mk_embedding_eq_arrow_of_le hED, Cardinal.power_def]
abbrev GraphsAndInjectionCardinality := exercise_7

theorem exercise_8 (D : Type u) [Infinite D] :
    #{S : Set D // #S = #D} = 2 ^ #D := by
  classical
  obtain ⟨e⟩ : Nonempty ((D × D) ≃ D) := Cardinal.eq.mp (by simp [Cardinal.mk_prod])
  let T (f : D → D) := range (fun x => e (x, f x))
  have hT (f : D → D) : #(T f) = #D :=
    (Equiv.ofInjective (fun x => e (x, f x))
      (fun _ _ h => congrArg Prod.fst (e.injective h))).cardinal_eq.symm
  have hinj : Injective T := by
    intro f g hfg
    funext x
    have hx : e (x, f x) ∈ T g := hfg ▸ mem_range_self x
    obtain ⟨y, hy⟩ := hx
    have hyx : y = x := congrArg Prod.fst (e.injective hy)
    subst y
    exact (congrArg Prod.snd (e.injective hy)).symm
  apply le_antisymm ((Cardinal.mk_set_le _).trans_eq Cardinal.mk_set)
  calc
    2 ^ #D = #(D → D) := by rw [← Cardinal.power_def, Cardinal.power_self_eq (Cardinal.aleph0_le_mk D)]
    _ ≤ #{S : Set D // #S = #D} := Cardinal.mk_le_of_injective
      (f := fun f => (⟨T f, hT f⟩ : {S : Set D // #S = #D}))
      (fun _ _ h => hinj (congrArg Subtype.val h))
abbrev EquinumerousSubsetsCardinality := exercise_8

theorem exercise_9 (D : Type u) [Infinite D] : #(Equiv.Perm D) = 2 ^ #D :=
  Cardinal.mk_perm_eq_two_power
abbrev PermutationsCardinality := exercise_9

theorem exercise_10 (D : Type u) [Infinite D] (c : Cardinal.{u}) (hc : c ≤ #D) :
    #{S : Set D // #S = c} = #D ^ c ∧ #{S : Set D // #S ≤ c} = #D ^ c := by
  classical
  have hub := Cardinal.mk_bounded_set_le_of_infinite D c
  have hmid : #{S : Set D // #S = c} ≤ #{S : Set D // #S ≤ c} :=
    Cardinal.mk_le_of_injective (f := fun S => (⟨S.val, S.property.le⟩ : {S : Set D // #S ≤ c}))
      (fun _ _ h => Subtype.ext (congrArg (fun S : {S : Set D // #S ≤ c} => S.val) h))
  have hlow : #D ^ c ≤ #{S : Set D // #S = c} := by
    by_cases hc0 : c = 0
    · subst c
      simpa only [Cardinal.power_zero, Cardinal.one_le_iff_ne_zero, Cardinal.mk_ne_zero_iff] using
        (show Nonempty {S : Set D // #S = 0} from ⟨⟨∅, by simp⟩⟩)
    obtain ⟨e⟩ : Nonempty ((c.out × D) ≃ D) := Cardinal.eq.mp (by
      simpa only [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.mk_out] using
        Cardinal.mul_eq_right (Cardinal.aleph0_le_mk D) hc hc0)
    let T (f : c.out → D) := range (fun x => e (x, f x))
    have hT (f : c.out → D) : #(T f) = c :=
      (Equiv.ofInjective (fun x => e (x, f x))
        (fun _ _ h => congrArg Prod.fst (e.injective h))).cardinal_eq.symm.trans (Cardinal.mk_out c)
    have hinj : Injective T := by
      intro f g hfg
      funext x
      have hx : e (x, f x) ∈ T g := hfg ▸ mem_range_self x
      obtain ⟨y, hy⟩ := hx
      have hyx : y = x := congrArg Prod.fst (e.injective hy)
      subst y
      exact (congrArg Prod.snd (e.injective hy)).symm
    calc
      #D ^ c = #(c.out → D) := by rw [← Cardinal.power_def, Cardinal.mk_out]
      _ ≤ #{S : Set D // #S = c} := Cardinal.mk_le_of_injective
        (f := fun f => (⟨T f, hT f⟩ : {S : Set D // #S = c}))
        (fun _ _ h => hinj (congrArg Subtype.val h))
  exact ⟨le_antisymm (hmid.trans hub) hlow, le_antisymm hub (hlow.trans hmid)⟩
abbrev FixedAndBoundedSizeSubsetsCardinality := exercise_10

theorem exercise_11 (D E : Type u) [Infinite E] (h : #D ≤ #E) :
    #{f : E → D // Surjective f} = #D ^ #E := by
  exact (Cardinal.mk_surjective_eq_arrow_of_le h).trans (Cardinal.power_def D E).symm
abbrev SurjectionsCardinality := exercise_11

end Kaplansky.SetTheoryAndMetricSpaces.Section2_6
