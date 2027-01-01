import Kinsey.TopologyOfSurfaces.Chapter10.PlaneLogs
import Mathlib.Topology.UrysohnsLemma

/-! Circle-valued maps on a set modulo those with a continuous angle. Taking out a point raises
the rank by one as soon as some map turns once around that point. -/

namespace Kinsey.TopologyOfSurfaces.Chapter05.Angles
open Set Topology Filter
noncomputable section

variable {X : Type*} [TopologicalSpace X]

/-- Circle-valued functions continuous on `S`; the values elsewhere are irrelevant. -/
def cont (S : Set X) : Subgroup (X → Circle) where
  carrier := {f | ContinuousOn f S}
  one_mem' := continuousOn_const
  mul_mem' := fun a b => a.mul b
  inv_mem' := fun a => a.inv

/-- Those with a continuous angle on `S`. -/
def ang (S : Set X) : Subgroup (X → Circle) where
  carrier := {f | ∃ θ : X → ℝ, ContinuousOn θ S ∧ ∀ x ∈ S, Circle.exp (θ x) = f x}
  one_mem' := ⟨fun _ => 0,continuousOn_const,fun _ _ => by simp⟩
  mul_mem' := by
    rintro f g ⟨θ,hθ,a⟩ ⟨η,hη,b⟩
    exact ⟨fun x => θ x+η x,hθ.add hη,fun x hx => by rw [Circle.exp_add,a x hx,b x hx]; rfl⟩
  inv_mem' := by
    rintro f ⟨θ,hθ,a⟩
    exact ⟨fun x => -θ x,hθ.neg,fun x hx => by rw [Circle.exp_neg,a x hx]; rfl⟩

lemma ang_le (S : Set X) : ang S ≤ cont S := by
  rintro f ⟨θ,hθ,a⟩
  exact (Circle.exp.continuous.comp_continuousOn hθ).congr fun x hx => (a x hx).symm

lemma cont_mono {S T : Set X} (h : S ⊆ T) : cont T ≤ cont S := fun _ a => ContinuousOn.mono a h

lemma ang_mono {S T : Set X} (h : S ⊆ T) : ang T ≤ ang S := by
  rintro f ⟨θ,hθ,a⟩
  exact ⟨θ,hθ.mono h,fun x hx => a x (h hx)⟩

lemma ang_congr {S : Set X} {f g : X → Circle} (hf : f ∈ ang S) (h : EqOn f g S) : g ∈ ang S := by
  obtain ⟨θ,hθ,a⟩ := hf
  exact ⟨θ,hθ,fun x hx => (a x hx).trans (h hx)⟩

lemma ang_mul_iff {S : Set X} {f g : X → Circle} (hg : g ∈ ang S) : f*g ∈ ang S ↔ f ∈ ang S :=
  Subgroup.mul_mem_cancel_right _ hg

/-- Circle-valued functions on a punctured neighborhood of `p`. -/
def mild (p : X) : Subgroup (X → Circle) where
  carrier := {f | ∃ U ∈ 𝓝 p, f ∈ cont (U \ {p})}
  one_mem' := ⟨univ,univ_mem,one_mem _⟩
  mul_mem' := by
    rintro f g ⟨U,hU,a⟩ ⟨V,hV,b⟩
    exact ⟨U∩V,inter_mem hU hV,mul_mem (cont_mono (sdiff_subset_sdiff_left inter_subset_left) a)
      (cont_mono (sdiff_subset_sdiff_left inter_subset_right) b)⟩
  inv_mem' := by
    rintro f ⟨U,hU,a⟩
    exact ⟨U,hU,inv_mem a⟩

/-- Those with an angle on some punctured neighborhood. -/
def near (p : X) : Subgroup (X → Circle) where
  carrier := {f | ∃ U ∈ 𝓝 p, f ∈ ang (U \ {p})}
  one_mem' := ⟨univ,univ_mem,one_mem _⟩
  mul_mem' := by
    rintro f g ⟨U,hU,a⟩ ⟨V,hV,b⟩
    exact ⟨U∩V,inter_mem hU hV,mul_mem (ang_mono (sdiff_subset_sdiff_left inter_subset_left) a)
      (ang_mono (sdiff_subset_sdiff_left inter_subset_right) b)⟩
  inv_mem' := by
    rintro f ⟨U,hU,a⟩
    exact ⟨U,hU,inv_mem a⟩

lemma near_le (p : X) : near p ≤ mild p := fun _ ⟨U,hU,a⟩ => ⟨U,hU,ang_le _ a⟩

lemma near_congr {p : X} {f g : X → Circle} (hf : f ∈ near p) (h : f =ᶠ[𝓝[≠] p] g) :
    g ∈ near p := by
  obtain ⟨U,hU,a⟩ := hf
  obtain ⟨V,hV,b⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp h
  refine ⟨U∩V,inter_mem hU hV,ang_congr (ang_mono (sdiff_subset_sdiff_left inter_subset_left) a) ?_⟩
  intro x hx
  exact b ⟨hx.1.2,hx.2⟩

/-- A function that is close to one value has an angle. -/
lemma ang_close {S : Set X} {f : X → Circle} (hf : f ∈ cont S) (c : Circle)
    (h : ∀ x ∈ S, ((f x*c⁻¹ : Circle) : ℂ) ∈ Complex.slitPlane) : f ∈ ang S := by
  refine ⟨fun x => Complex.arg (f x*c⁻¹ : Circle)+Complex.arg c,?_,fun x hx => ?_⟩
  · refine ContinuousOn.add ?_ continuousOn_const
    intro x hx
    refine ContinuousAt.comp_continuousWithinAt (g := Complex.arg) (f := fun x => ((f x*c⁻¹ : Circle) : ℂ))
      (Complex.continuousAt_arg (h x hx)) ?_
    exact (continuous_subtype_val (p := fun z : ℂ => z ∈ Submonoid.unitSphere ℂ)).continuousAt.comp_continuousWithinAt
      ((hf x hx).mul continuousWithinAt_const)
  · rw [Circle.exp_add,Circle.exp_arg,Circle.exp_arg]; simp

lemma slit_open : IsOpen {z : Circle | (z : ℂ) ∈ Complex.slitPlane} :=
  Complex.isOpen_slitPlane.preimage (continuous_subtype_val (p := fun z : ℂ => z ∈ Submonoid.unitSphere ℂ))

lemma slit_one : ((1 : Circle) : ℂ) ∈ Complex.slitPlane := by simp

/-- A function continuous at `p` itself has an angle around `p`. -/
lemma local_angle {S : Set X} {p : X} {f : X → Circle} (hS : S ∈ 𝓝 p) (hf : f ∈ cont S) :
    ∃ U ∈ 𝓝 p, U ⊆ S ∧ f ∈ ang U := by
  have c : ContinuousAt (fun x => f x*(f p)⁻¹) p := (ContinuousOn.continuousAt hf hS).mul continuousAt_const
  have e := c.preimage_mem_nhds (slit_open.mem_nhds (by
    change ((f p*(f p)⁻¹ : Circle) : ℂ) ∈ Complex.slitPlane
    rw [mul_inv_cancel]; exact slit_one))
  exact ⟨_,inter_mem hS e,inter_subset_left,ang_close (cont_mono inter_subset_left hf) (f p) fun x hx => hx.2⟩

lemma near_of_cont {S : Set X} {p : X} {f : X → Circle} (hS : S ∈ 𝓝 p) (hf : f ∈ cont S) : f ∈ near p := by
  obtain ⟨U,hU,-,a⟩ := local_angle hS hf
  exact ⟨U,hU,ang_mono sdiff_subset a⟩

/-- `g` turns once around `p`: up to an angle every function near `p` is a power of `g`,
in one way. -/
structure Once (p : X) (g : X → Circle) : Prop where
  mild : g ∈ mild p
  all : ∀ f ∈ Angles.mild p, ∃ n : ℤ, f*g^n ∈ near p
  free : ∀ n : ℤ, g^n ∈ near p → n = 0

lemma Once.unique {p : X} {g f : X → Circle} (h : Once p g) {m n : ℤ} (a : f*g^m ∈ near p)
    (b : f*g^n ∈ near p) : m = n := by
  have := h.free (m-n) (by
    have := div_mem a b
    rwa [mul_div_mul_left_eq_div,div_eq_mul_inv,← zpow_sub] at this)
  omega

lemma Once.inv {p : X} {g : X → Circle} (h : Once p g) : Once p g⁻¹ := by
  refine ⟨inv_mem h.mild,fun f hf => ?_,fun n hn => ?_⟩
  · obtain ⟨n,hn⟩ := h.all f hf
    exact ⟨-n,by rwa [inv_zpow',neg_neg]⟩
  · rw [inv_zpow'] at hn
    have := h.free _ hn; omega

lemma Once.mul {p : X} {g k : X → Circle} (h : Once p g) (hk : k ∈ near p) : Once p (g*k) := by
  refine ⟨mul_mem h.mild (near_le p hk),fun f hf => ?_,fun n hn => ?_⟩
  · obtain ⟨n,hn⟩ := h.all f hf
    exact ⟨n,by rw [mul_zpow,← mul_assoc]; exact mul_mem hn (zpow_mem hk n)⟩
  · rw [mul_zpow] at hn
    exact h.free n ((Subgroup.mul_mem_cancel_right _ (zpow_mem hk n)).mp hn)

/-- Two functions turning once agree up to direction. -/
lemma Once.compare {p : X} {g k : X → Circle} (h : Once p g) (hk : Once p k) :
    g*k ∈ near p ∨ g*k⁻¹ ∈ near p := by
  obtain ⟨m,hm⟩ := h.all k hk.mild
  obtain ⟨n,hn⟩ := hk.all g h.mild
  have : g^(1-m*n) ∈ near p := by
    have := div_mem hn (zpow_mem hm n)
    have e : g*k^n/(k*g^m)^n = g^(1-m*n) := by
      rw [mul_zpow,zpow_sub,zpow_one,zpow_mul,mul_comm (k^n),mul_div_mul_right_eq_div,div_eq_mul_inv]
    rwa [e] at this
  have u : m*n = 1 := by have := h.free _ this; omega
  rcases Int.eq_one_or_neg_one_of_mul_eq_one' u with ⟨-,rfl⟩ | ⟨-,rfl⟩
  · left; simpa using hn
  · right; simpa using hn

end
end Kinsey.TopologyOfSurfaces.Chapter05.Angles
