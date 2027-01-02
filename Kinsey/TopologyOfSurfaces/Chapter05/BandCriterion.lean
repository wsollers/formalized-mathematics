import Kinsey.TopologyOfSurfaces.Chapter05.BandSplit
import Kinsey.TopologyOfSurfaces.Chapter05.SurfaceClassification
import Kinsey.TopologyOfSurfaces.Chapter05.EulerInvariance
import Kinsey.TopologyOfSurfaces.Chapter05.SimplexCells
import Kinsey.TopologyOfSurfaces.Chapter04.OneCorner

/-!
A closed surface contains a Möbius band exactly when its triangles cannot be directed
consistently, and then it is a sum of projective planes. With the Euler characteristic this
decides the surface.
-/
namespace Kinsey.TopologyOfSurfaces.Chapter05
open Chapter03 Chapter04 Chapter04.Words Set Topology Function Metric
noncomputable section

/-- A connected sum with a projective plane contains a Möbius band. -/
theorem sum_band {X : Type} [TopologicalSpace X] (hX : Surface X) (hP : Surface ProjectivePlane)
    (p : Patch X) (q : Patch ProjectivePlane) (φ : Circle ≃ₜ Circle) :
    ContainsMobiusBand (ConnectedSum hX hP p q φ) := by
  letI := hX.1
  letI := hP.1
  letI : ConnectedSpace ProjectivePlane := by
    letI : ConnectedSpace Chapter01.Disc := isConnected_iff_connectedSpace.mp
      ((convex_closedBall (0:ℂ) 1).isConnected ⟨0,mem_closedBall_self zero_le_one⟩)
    exact (show Surjective project from rangeFactorization_surjective).connectedSpace project_cont
  haveI : CompactSpace MobiusBand := band_surj.compactSpace band_cont
  obtain ⟨F,hF,Fe⟩ := p077_l08
  obtain ⟨m,_,mc,_⟩ := disc_move hP middle q
  have off (x : MobiusBand) : m (F x) ∈ q.coreᶜ := by
    rw [← mc]
    rintro ⟨_,⟨z,hz,rfl⟩,e⟩
    obtain ⟨r,rfl⟩ := band_surj x
    have e := m.injective e
    rw [Fe] at e
    have hz : ‖z.val‖ < 1 := hz
    have n : ‖(1/2:ℂ)*z.val‖ < 1/2 := by rw [norm_mul]; norm_num; linarith
    have l : 1/2 ≤ ‖(polar (outer r)).val‖ := by
      rw [polar_norm]
      change 1/2 ≤ (1+r.2.val)/2
      linarith [r.2.2.1]
    rcases (figure_4_29.1 _ _).mp e with k | ⟨-,k⟩
    · rw [← k] at l; exact absurd l (not_le.mpr n)
    · have k : (1/2:ℂ)*z.val = _ := k
      rw [k,norm_neg] at n; exact absurd l (not_le.mpr n)
  have s : Sewn (fun z => (.inl (p.edge z) : p.rest ⊕ q.rest)) (fun z => .inr (q.edge (φ z)))
      (fun y => (Quotient.mk _ y : Glue p.edge (q.edge ∘ φ))) :=
    sewn (continuous_inl.comp p.edge_cont) (continuous_inr.comp (q.edge_cont.comp φ.continuous))
      (Sum.inl_injective.comp p.edge_inj)
      (Sum.inr_injective.comp (q.edge_inj.comp φ.injective)) fun _ _ => Sum.inl_ne_inr
  haveI := s.hausdorff
  refine ⟨fun x => Quotient.mk _ (.inr ⟨m (F x),off x⟩),(Continuous.isClosedEmbedding
    (s.quot.continuous.comp (continuous_inr.comp
      (Continuous.subtype_mk (m.continuous.comp hF.continuous) _))) ?_).isEmbedding⟩
  intro x y h
  rcases (s.fib _ _).mp h with h | ⟨_,h,_⟩ | ⟨_,_,h⟩
  · exact hF.injective (m.injective (congrArg Subtype.val (Sum.inr_injective h)))
  · exact absurd h Sum.inr_ne_inl
  · exact absurd h Sum.inr_ne_inl

/-- Every sum of projective planes contains a Möbius band. -/
theorem projective_band {n : ℕ} {X : Type} [TopologicalSpace X]
    (h : IteratedSum ProjectivePlane n X) : ContainsMobiusBand X := by
  cases h with
  | one e => exact (p074_l19 e).mpr p077_l08_nonorientable
  | add _ h ha p q φ e => exact (p074_l19 e).mpr (sum_band h ha p q φ)

private lemma word_fits (a : Normal) : Paired a.word ∧ a.word ≠ [] := by
  have hp := a.positive
  rw [Normal.word]
  split_ifs with t g
  · obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (hp t).ne'
    exact ⟨crosscap_paired _,hn ▸ crosscap_ne n⟩
  · refine ⟨paired_of ?_,by simp⟩
    decide
  · obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero g
    exact ⟨handle_paired _,hn ▸ handle_ne n⟩

/-- A surface contains a Möbius band exactly when its standard polygon is twisted. -/
theorem band_twisted {X : Type} [TopologicalSpace X] [CompactSpace X] [ConnectedSpace X]
    (hX : Surface X) {a : Normal} (ha : a.holes = 0) (e : X ≃ₜ Pasted [a.word]) :
    ContainsMobiusBand X ↔ a.twisted = true := by
  constructor
  · intro h
    obtain ⟨Y,_,_,_,hY,p,q,⟨f⟩⟩ := band_sum hX h
    obtain ⟨b,hb,⟨g⟩⟩ := surface_normal hY
    obtain ⟨k,hk⟩ := fresh [b.word]
    have kf : Free k b.word := hk _ (by simp)
    obtain ⟨i⟩ := plane_word k
    obtain ⟨-,p',q',⟨j⟩⟩ := add_word (w := b.word) (v := [⟨k,true⟩,⟨k,true⟩]) (word_fits b).2
      (by simp) (by simpa using kf) (twin_unwinds k) g.symm i hY p077_l04
    letI : ConnectedSpace ProjectivePlane := by
      haveI := one_connected [⟨k,true⟩,⟨k,true⟩]
      exact i.surjective.connectedSpace i.continuous
    obtain ⟨u⟩ := sum_unique hY p077_l04 hY p077_l04 plane_flexible (.refl _) (.refl _)
      p q (.refl _) p' q' (Homeomorph.inv Circle)
    have pw : Paired (b.word ++ [⟨k,true⟩,⟨k,true⟩]) := by
      intro c
      have : tally c (b.word ++ [⟨k,true⟩,⟨k,true⟩]) =
        tally c b.word + tally c [⟨k,true⟩,⟨k,true⟩] := by simp [tally,List.count_append]
      rw [this]
      by_cases hc : k = c
      · subst hc
        rw [free_tally.mp kf]; right; simp [tally]
      · rw [show tally c [⟨k,true⟩,⟨k,true⟩] = 0 by simp [tally,hc]]
        exact (word_fits b).1 c
    have nl : ¬ Level (b.word ++ [⟨k,true⟩,⟨k,true⟩]) := fun l => by
      have := l k
      rw [tilt_append,tilt_free kf] at this
      simp [tilt_cons,tilt_nil] at this
    rcases word_types pw (by simp) with ⟨l,_⟩ | ⟨_,n,⟨s⟩⟩
    · exact absurd l nl
    · have := (p096_l07 (b := ⟨true,n+1,0,by simp⟩) ha rfl).mp
        ⟨e.symm.trans ((f.trans (u.trans j.symm)).trans s)⟩
      rw [this]
  · intro t
    have w : a.word = CrosscapWord a.genus := by simp [Normal.word,t]
    rw [w] at e
    exact projective_band ((p078_l10 (a.positive t)).2.congr e)

end
end Kinsey.TopologyOfSurfaces.Chapter05
