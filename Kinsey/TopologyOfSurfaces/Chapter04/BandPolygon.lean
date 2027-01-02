import Kinsey.TopologyOfSurfaces.Chapter04.WordModels

/-! The band as a polygon: a square with one pair of opposite sides pasted in agreement. -/

namespace Kinsey.TopologyOfSurfaces.Chapter04.Words
open Chapter03 Set Topology Function
noncomputable section

private abbrev D := Chapter01.Disc
private abbrev I := unitInterval

instance : ConnectedSpace MobiusBand := mobius_surj.connectedSpace mobius_cont

/-- The square whose vertical sides are pasted with a half-turn and whose other sides are free. -/
theorem band_word : Nonempty (Pasted [[Mark.mk 1 true,Mark.mk 0 true,Mark.mk 2 true,Mark.mk 0 true]] ≃ₜ
    MobiusBand) := by
  obtain ⟨s,s0,s1,s2,s3⟩ := squareCell
  set w := [Mark.mk 1 true,Mark.mk 0 true,Mark.mk 2 true,Mark.mk 0 true] with hw
  have read {z : D} {c : ℕ} {t : I} (h : Marks w z c t) :
      (c = 1 ∧ s z = (t,0)) ∨ (c = 2 ∧ s z = (unitInterval.symm t,1)) ∨
        (c = 0 ∧ (s z = (1,t) ∨ s z = (0,unitInterval.symm t))) := by
    rcases four h with ⟨i,hi,rfl⟩ | ⟨i,hi,rfl⟩ <;> fin_cases i <;> simp at hi
    · exact .inl ⟨hi.symm,s0 t⟩
    · exact .inr (.inr ⟨hi.symm,.inl (s1 t)⟩)
    · exact .inr (.inl ⟨hi.symm,s2 _⟩)
    · exact .inr (.inr ⟨hi.symm,.inr (s3 _)⟩)
  let T (p : Square) := top w [] (s.symm p)
  have vertical (t : I) : T (1,t) = T (0,unitInterval.symm t) := Quot.sound ⟨0,t,
    ⟨1,true,rfl,by rw [Homeomorph.symm_apply_eq]; exact (s1 t).symm⟩,
    ⟨3,true,rfl,by rw [Homeomorph.symm_apply_eq]; exact (s3 _).symm⟩⟩
  have flip {a b : I} (h : a.val + b.val = 1) : b = unitInterval.symm a := by
    refine Subtype.ext ?_
    rw [unitInterval.coe_symm_eq]; linarith
  have glued {p q : Square} (h : Chapter03.twist p q) : T p = T q := by
    obtain ⟨p1,p2⟩ := p
    obtain ⟨q1,q2⟩ := q
    rcases h with h | ⟨⟨a,b⟩ | ⟨a,b⟩,e⟩
    · rw [h]
    · obtain rfl : p1 = 0 := a
      obtain rfl : q1 = 1 := b
      obtain rfl : p2 = unitInterval.symm q2 := flip ((add_comm _ _).trans e)
      exact (vertical q2).symm
    · obtain rfl : p1 = 1 := a
      obtain rfl : q1 = 0 := b
      obtain rfl : q2 = unitInterval.symm p2 := flip e
      exact vertical p2
  have seam (t : I) : mobiusMap (1,t) = mobiusMap (0,unitInterval.symm t) :=
    (twist_fiber _ _).mpr (.inr ⟨.inr ⟨rfl,rfl⟩,by rw [unitInterval.coe_symm_eq]; ring⟩)
  refine modelled ⟨mobiusMap ∘ s,mobius_cont.comp s.continuous⟩ (mobius_surj.comp s.surjective) ?_ ?_
  · intro x y c t hx hy
    change mobiusMap (s x) = mobiusMap (s y)
    rcases read hx with ⟨e,h⟩ | ⟨e,h⟩ | ⟨e,h | h⟩ <;> rcases read hy with ⟨e',k⟩ | ⟨e',k⟩ | ⟨e',k | k⟩ <;>
      first
      | omega
      | (rw [h,k]; done)
      | (rw [h,k]; first | exact seam t | exact (seam t).symm)
  · intro x y h
    have : T (s x) = T (s y) := glued ((twist_fiber _ _).mp h)
    simpa only [T,Homeomorph.symm_apply_apply] using this

end
end Kinsey.TopologyOfSurfaces.Chapter04.Words
