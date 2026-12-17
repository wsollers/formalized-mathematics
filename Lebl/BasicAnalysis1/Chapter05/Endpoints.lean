import Lebl.BasicAnalysis1.Chapter05.Improper

noncomputable section
namespace Lebl.BasicAnalysis1.Chapter05
open Set Filter
open scoped Topology
variable {s : Set ℝ} {a b c L : ℝ} {f : ℝ → ℝ} {l r : Filter ℝ}

theorem LocalOn.split (h : LocalOn f s) (i : a ∈ s) (j : b ∈ s) (k : c ∈ s) :
    area f a c = area f a b + area f b c := by
  have p : min (min a b) c ∈ s := by
    rcases min_choice (min a b) c with u|u <;> rw [u]
    · rcases min_choice a b with v|v <;> rwa [v]
    exact k
  have q : max (max a b) c ∈ s := by
    rcases max_choice (max a b) c with u|u <;> rw [u]
    · rcases max_choice a b with v|v <;> rwa [v]
    exact k
  exact exercise_5_2_8 (h _ p _ q (by grind))
    (by constructor <;> grind) (by constructor <;> grind) (by constructor <;> grind)

theorem p215_l24 (h : LocalOn f s) (i : a ∈ s) (j : b ∈ s) (k : s ∈ l) :
    (Tendsto (area f a) l (𝓝 L) ↔ Tendsto (area f b) l (𝓝 (L-area f a b))) ∧
    (Tendsto (fun x => area f x b) l (𝓝 L) ↔
      Tendsto (fun x => area f x a) l (𝓝 (L-area f a b))) := by
  constructor <;> constructor
  · intro t
    exact (t.sub_const _).congr' (by filter_upwards [k] with x hx; rw [h.split i j hx,add_sub_cancel_left])
  · intro t
    have u := t.const_add (area f a b)
    rw [add_sub_cancel] at u
    exact u.congr' (by filter_upwards [k] with x hx using (h.split i j hx).symm)
  · intro t
    exact (t.sub_const _).congr' (by filter_upwards [k] with x hx; rw [h.split hx i j,add_sub_cancel_right])
  intro t
  have u := t.add_const (area f a b)
  rw [sub_add_cancel] at u
  exact u.congr' (by filter_upwards [k] with x hx using (h.split hx i j).symm)
abbrev MoveRegularEndpoint := @p215_l24

def EndpointLaw (F : ℝ → ℝ) (s : Set ℝ) (l : Filter ℝ) :=
  (∀ L, Tendsto F l (𝓝 L) ↔ IsLUB (F '' s) L) ∧
  (¬ BddAbove (F '' s) → Tendsto F l atTop) ∧
  ∀ (u : ℕ → ℝ), Tendsto u atTop l → ∀ L, Tendsto F l (𝓝 L) ↔ Tendsto (F ∘ u) atTop (𝓝 L)

theorem endpointLaw [l.NeBot] (F : ℝ → ℝ) (k : s ∈ l)
    (w : ∀ x ∈ s, ∀ᶠ y in l, F x ≤ F y) : EndpointLaw F s l := by
  have b (L : ℝ) (h : IsLUB (F '' s) L) : Tendsto F l (𝓝 L) := by
    refine tendsto_order.mpr ⟨fun z i => ?_,fun z i => ?_⟩
    · have t : ∃ x ∈ s, z < F x := by
        by_contra! n
        exact i.not_ge (h.2 (by rintro _ ⟨x,hx,rfl⟩; exact n x hx))
      obtain ⟨x,hx,j⟩ := t
      exact (w x hx).mono fun _ e => j.trans_le e
    filter_upwards [k] with x hx using lt_of_le_of_lt (h.1 ⟨_,hx,rfl⟩) i
  refine ⟨fun L => ⟨fun t => ⟨?_,?_⟩,b L⟩,?_,fun u i L => ⟨fun t => t.comp i,fun t => b L ⟨?_,?_⟩⟩⟩
  · rintro _ ⟨x,hx,rfl⟩; exact ge_of_tendsto t (w x hx)
  · intro z hz; exact le_of_tendsto t (by filter_upwards [k] with x hx using hz ⟨_,hx,rfl⟩)
  · intro n
    apply tendsto_atTop.mpr
    intro z
    obtain ⟨_,⟨x,hx,rfl⟩,j⟩ := not_bddAbove_iff.mp n z
    exact (w _ hx).mono fun _ e => j.le.trans e
  · rintro _ ⟨x,hx,rfl⟩; exact ge_of_tendsto t (i.eventually (w x hx))
  intro z hz
  exact le_of_tendsto t (by filter_upwards [i k] with n hn using hz ⟨u n,hn,rfl⟩)

-- On a right tail take s = [a,b) or [a,∞); on a left tail take
-- s = (b,a] or (−∞,a]. The cofinality hypotheses orient the cutoff.
theorem p215_l63 [l.NeBot] (h : LocalOn f s) (i : a ∈ s) (k : s ∈ l)
    (w : ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ Icc x y, 0 ≤ f z) :
    ((∀ x ∈ s, ∀ᶠ y in l, x ≤ y) → EndpointLaw (area f a) s l) ∧
    ((∀ x ∈ s, ∀ᶠ y in l, y ≤ x) → EndpointLaw (fun x => area f x a) s l) := by
  constructor
  · intro u
    apply endpointLaw _ k
    intro x hx
    filter_upwards [k,u x hx] with y hy e
    rw [h.split i hx hy]
    exact le_add_of_nonneg_right ((h x hx y hy e).nonneg (w x hx y hy))
  intro u
  apply endpointLaw _ k
  intro x hx
  filter_upwards [k,u x hx] with y hy e
  rw [h.split hy hx i]
  exact le_add_of_nonneg_left ((h y hy x hx e).nonneg (w y hy x hx))
abbrev PositiveLimitsAtEitherEndpoint := @p215_l63

def Reversed (f : ℝ → ℝ) (s : Set ℝ) (l r : Filter ℝ) (L : ℝ) :=
  LocalOn f s ∧ ∃ g : ℝ → ℝ, (∀ y ∈ s, Tendsto (fun x => area f x y) l (𝓝 (g y))) ∧
    Tendsto g r (𝓝 L)

theorem p218_l91 [l.NeBot] [r.NeBot] (i : a ∈ s) (u : s ∈ l) (v : s ∈ r) :
    Iterated f s l r L ↔ Reversed f s l r L := by
  constructor
  · rintro ⟨h,g,k,t⟩
    have eq (x) (hx : x ∈ s) : g x = area f x a+g a :=
      tendsto_nhds_unique (k x hx) (((k a i).const_add _).congr'
        (by filter_upwards [v] with y hy using (h.split hx i hy).symm))
    have m : Tendsto (fun x => area f x a) l (𝓝 (L-g a)) :=
      (t.sub_const _).congr' (by filter_upwards [u] with x hx; rw [eq x hx,add_sub_cancel_right])
    refine ⟨h,fun y => L-g a+area f a y,fun y hy => (m.add_const _).congr' ?_,?_⟩
    · filter_upwards [u] with x hx using (h.split hx i hy).symm
    simpa using (k a i).const_add (L-g a)
  rintro ⟨h,g,k,t⟩
  have eq (y) (hy : y ∈ s) : g y = g a+area f a y :=
    tendsto_nhds_unique (k y hy) (((k a i).add_const _).congr'
      (by filter_upwards [u] with x hx using (h.split hx i hy).symm))
  have m : Tendsto (area f a) r (𝓝 (L-g a)) :=
    (t.sub_const _).congr' (by filter_upwards [v] with y hy; rw [eq y hy,add_sub_cancel_left])
  refine ⟨h,fun x => area f x a+(L-g a),fun x hx => (m.const_add _).congr' ?_,?_⟩
  · filter_upwards [v] with y hy using (h.split hx i hy).symm
  simpa using (k a i).add_const (L-g a)
abbrev ReverseFiniteOrInfiniteLimits := @p218_l91

end Lebl.BasicAnalysis1.Chapter05
