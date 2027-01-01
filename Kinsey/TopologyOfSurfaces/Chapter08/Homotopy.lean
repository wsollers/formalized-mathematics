import Kinsey.TopologyOfSurfaces.Chapter08.Functor
import Mathlib.Topology.Homotopy.Basic

/-! Homotopic maps of triangulated compact spaces act in the same way on
simplicial homology. Two maps that are close enough have a common vertex
approximation after subdividing the source, and along a homotopy this makes
the action locally constant. -/

namespace Kinsey.TopologyOfSurfaces.Chapter08
open Chapter06 Chapter07 Set
noncomputable section

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace X]

theorem common_stars (K : Frame X) (L : Frame Y) {f g : X → Y} (hf : Continuous f)
    (hg : Continuous g)
    (close : ∀ x, ∃ v, f x ∈ Star L.support v ∧ g x ∈ Star L.support v) (j : ℕ) :
    induced K L hf j = induced K L hg j := by
  obtain ⟨k,hk⟩ := p184_l17 K
    (fun v => f ⁻¹' Star L.support v ∩ g ⁻¹' Star L.support v)
    (fun v => ((L.star_open v).preimage hf).inter ((L.star_open v).preimage hg)) close
  choose a ha using hk
  have p : Approx K L f k a :=
    p184_l22 hf fun v => image_subset_iff.mpr ((ha v).trans inter_subset_left)
  have q : Approx K L g k a :=
    p184_l22 hg fun v => image_subset_iff.mpr ((ha v).trans inter_subset_right)
  rw [via p,via q]
  rfl

theorem homotopic_induced (K : Frame X) (L : Frame Y) {f g : C(X,Y)} (h : f.Homotopic g)
    (j : ℕ) : induced K L f.continuous j = induced K L g.continuous j := by
  obtain ⟨F⟩ := h
  have cont (t : unitInterval) : Continuous fun x => F (t,x) := by fun_prop
  have near (t : unitInterval) : ∀ᶠ s in nhds t, ∀ x, ∃ v,
      F (t,x) ∈ Star L.support v ∧ F (s,x) ∈ Star L.support v := by
    have point (x : X) (_ : x ∈ (univ : Set X)) : ∀ᶠ z : unitInterval × X in nhds (t,x), ∃ v,
        F (t,z.2) ∈ Star L.support v ∧ F (z.1,z.2) ∈ Star L.support v := by
      obtain ⟨v,hv⟩ := L.support.inhabited (F (t,x))
      have a : Continuous fun z : unitInterval × X => F (t,z.2) := by fun_prop
      have b : Continuous fun z : unitInterval × X => F (z.1,z.2) := F.continuous
      filter_upwards [((L.star_open v).preimage a).mem_nhds (show F (t,x) ∈ Star L.support v from hv),
        ((L.star_open v).preimage b).mem_nhds (show F (t,x) ∈ Star L.support v from hv)] with z hz hz'
      exact ⟨v,hz,hz'⟩
    have all := isCompact_univ.eventually_forall_of_forall_eventually
      (P := fun s x => ∃ v, F (t,x) ∈ Star L.support v ∧ F (s,x) ∈ Star L.support v) point
    filter_upwards [all] with s hs x using hs x (mem_univ x)
  have steady : IsLocallyConstant fun t => induced K L (cont t) j := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro t
    filter_upwards [near t] with s hs
    exact (common_stars K L (cont t) (cont s) hs j).symm
  have ends := steady.apply_eq_of_isPreconnected isPreconnected_univ
    (mem_univ (0 : unitInterval)) (mem_univ 1)
  have zero : (fun x => F (0,x)) = f := funext F.apply_zero
  have one : (fun x => F (1,x)) = g := funext F.apply_one
  simpa only [zero,one] using ends

/-- A constant map acts as zero in every positive degree. -/
theorem constant_induced (K : Frame X) (L : Frame Y) (y : Y) (j : ℕ) (hj : 0 < j) :
    induced K L (continuous_const (y := y)) j = 0 := by
  obtain ⟨w,hw⟩ := L.support.inhabited y
  have p : Approx K L (fun _ => y) 0 (fun _ => w) :=
    p184_l22 continuous_const fun v => by rintro _ ⟨_,_,rfl⟩; exact hw
  rw [via p]
  apply LinearMap.ext
  intro z
  obtain ⟨u,rfl⟩ := (relations ((simplices K.support).window j).d
    ((simplices K.support).window j).b).mkQ_surjective z
  have vanish : push (fun _ : K.V => w) (u.val : supported K.support j).val = 0 := by
    refine eqWords ((supported_eq K.support j).le (u.val : supported K.support j).property)
      (push _) 0 fun t ht _ => ?_
    rw [pushWord,LinearMap.zero_apply]
    apply p160_l02
    match t, ht with
    | [], ht => simp at ht
    | [_], ht => simp at ht; omega
    | a::b::t, _ => simp
  change cls ((simplices L.support).window j) ((simplicialArrow p.2.1 j).cycles u) = 0
  rw [show (simplicialArrow p.2.1 j).cycles u = 0 from Subtype.ext (Subtype.ext vanish)]
  exact map_zero (relations ((simplices L.support).window j).d
    ((simplices L.support).window j).b).mkQ

end
end Kinsey.TopologyOfSurfaces.Chapter08
