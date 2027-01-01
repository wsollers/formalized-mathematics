import Kinsey.TopologyOfSurfaces.Chapter04.Assembly
import Kinsey.TopologyOfSurfaces.Chapter04.Hemispheres

namespace Kinsey.TopologyOfSurfaces.Chapter04.Words

open Set Function
open Chapter03 (shrink)
private abbrev D := Chapter01.Disc
private abbrev I := unitInterval
noncomputable section

/-- Every rim point of a nonempty polygon lies on a marked side. -/
lemma rim_marked {w : Word} (hw : w ≠ []) (z : Circle) : ∃ c t, Marks w (Chapter01.rim z) c t := by
  have hN := List.length_pos_iff.mpr hw
  obtain ⟨r,r0,rN,hr⟩ := rim_position hN z
  obtain ⟨i,hi,t,ht⟩ : ∃ i < w.length, ∃ t : I, (i:ℝ) + t.val = r := by
    rcases rN.lt_or_eq with h | h
    · exact ⟨⌊r⌋₊,(Nat.floor_lt r0).mpr h,
        ⟨r-⌊r⌋₊,by linarith [Nat.floor_le r0],by linarith [Nat.lt_floor_add_one r]⟩,by simp⟩
    · refine ⟨w.length-1,by omega,1,?_⟩
      rw [h,Nat.cast_sub (by omega)]
      simp
  rcases hm : w[i] with ⟨c,b⟩
  exact ⟨c,toward b t,i,b,by rw [List.getElem?_eq_getElem hi,hm],by
    rw [toward_twice,side,ht,hr]⟩

lemma shrink_zero {z : D} : shrink z = 0 ↔ ‖z.val‖ = 1 := by
  have h := mem_closedBall_zero_iff.mp z.property
  rw [shrink,Real.sqrt_eq_zero',Complex.normSq_eq_norm_sq]
  constructor
  · intro k; nlinarith [norm_nonneg z.val]
  · intro k; rw [k]; norm_num

/-- Two equally labelled discs close up to a sphere. -/
theorem two_discs {a d : ℕ} (ad : a ≠ d) :
    Nonempty (Pasted [[Mark.mk a true,Mark.mk d true],[Mark.mk a true,Mark.mk d true]] ≃ₜ
      Chapter01.Globe) := by
  set w := [Mark.mk a true,Mark.mk d true] with hw
  let n : C(D,Chapter01.Globe) := ⟨north,north_cont⟩
  let s : C(D,Chapter01.Globe) := ⟨fun z => (south z).val,
    continuous_subtype_val.comp lowerChart.continuous⟩
  let e : ℕ → I → Chapter01.Globe := fun c t => north (side 2 (if c = a then 0 else 1) t)
  have ns (z : D) (hz : ‖z.val‖ = 1) : n z = s z := by
    apply Subtype.ext
    change (z.val,shrink z) = (z.val,-shrink z)
    rw [shrink_zero.mpr hz,neg_zero]
  have rn : Reads w n e := reads_of (by
    intro i c b hi t
    have hl : i < 2 := get_lt hi
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · obtain ⟨rfl,rfl⟩ := Mark.mk.inj (Option.some.inj hi)
      change _ = north _
      rw [if_pos rfl]; rfl
    · obtain ⟨rfl,rfl⟩ := Mark.mk.inj (Option.some.inj hi)
      change _ = north _
      rw [if_neg ad.symm]; rfl)
  have rs : Reads w s e := by
    intro z c t h
    rw [← rn z c t h]
    obtain ⟨i,b,_,rfl⟩ := h
    exact (ns _ (Circle.norm_coe _)).symm
  let F := stack w [w] n (fun _ => s) e rn (by
    intro j
    obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
    exact rs)
  have F0 (z : D) : F (top w [w] z) = north z := rfl
  have F1 (z : D) : F (under w [w] ⟨0,by simp⟩ z) = (south z).val := rfl
  have parts (p : Pasted [w,w]) : (∃ z, p = top w [w] z) ∨ ∃ z, p = under w [w] ⟨0,by simp⟩ z := by
    obtain ⟨⟨i,hi⟩,z,rfl⟩ := tile_cover _ p
    have hi' : i < 2 := hi
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · exact .inl ⟨z,rfl⟩
    · exact .inr ⟨z,rfl⟩
  have mix (x y : D) (h : north x = (south y).val) :
      top w [w] x = under w [w] ⟨0,by simp⟩ y := by
    have h1 : x = y := Subtype.ext (congrArg (fun p : Chapter01.Globe => p.val.1) h)
    subst h1
    have h2 : shrink x = -shrink x := congrArg (fun p : Chapter01.Globe => p.val.2) h
    have h3 := shrink_zero.mp (show shrink x = 0 by linarith)
    obtain ⟨c,t,m⟩ := rim_marked (w := w) (by simp [hw]) ⟨x.val,mem_sphere_zero_iff_norm.mpr h3⟩
    exact Quot.sound ⟨c,t,m,m⟩
  have inj : Injective F := by
    intro p q h
    rcases parts p with ⟨x,rfl⟩ | ⟨x,rfl⟩ <;> rcases parts q with ⟨y,rfl⟩ | ⟨y,rfl⟩ <;>
      simp only [F0,F1] at h
    · exact congrArg _ (Subtype.ext (congrArg (fun p : Chapter01.Globe => p.val.1) h))
    · exact mix x y h
    · exact (mix y x h.symm).symm
    · exact congrArg _ (Subtype.ext (congrArg (fun p : Chapter01.Globe => p.val.1) h))
  have surj : Surjective F := by
    intro x
    have h := shrink_eq_abs x
    rcases le_total 0 x.val.2 with k | k
    · exact ⟨top w [w] (equatorial x),Subtype.ext (Prod.ext rfl (h.trans (abs_of_nonneg k)))⟩
    · refine ⟨under w [w] ⟨0,by simp⟩ (equatorial x),Subtype.ext (Prod.ext rfl ?_)⟩
      change -shrink (equatorial x) = _
      rw [h,abs_of_nonpos k,neg_neg]
  exact ⟨F.continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective F ⟨inj,surj⟩)⟩

/-- A polygon with one opposing pair is a sphere. -/
theorem sphere_word (a : ℕ) :
    Nonempty (Pasted [[Mark.mk a true,Mark.mk a false]] ≃ₜ Chapter01.Globe) := by
  have ad : a ≠ a+1 := by omega
  have k1 := cut (A := [Mark.mk a true]) (B := [Mark.mk a false]) (R := []) (d := a+1) (by simp)
    (by simp) (free_single.mpr ad) (free_single.mpr ad) (by simp)
  have sw (x y : Word) : Same [x,y] [y,x] := shuffle (List.Perm.swap _ _ _)
  have k2 := sw [Mark.mk a true,Mark.mk (a+1) true] [Mark.mk a false,Mark.mk (a+1) false]
  have k3 := overturn [Mark.mk a false,Mark.mk (a+1) false] [[Mark.mk a true,Mark.mk (a+1) true]]
  have k4 := roll [Mark.mk (a+1) true] [Mark.mk a true] [[Mark.mk a true,Mark.mk (a+1) true]]
  obtain ⟨e⟩ := k1.trans (k2.trans (k3.trans k4))
  obtain ⟨f⟩ := two_discs ad
  exact ⟨e.trans f⟩

end
end Kinsey.TopologyOfSurfaces.Chapter04.Words
