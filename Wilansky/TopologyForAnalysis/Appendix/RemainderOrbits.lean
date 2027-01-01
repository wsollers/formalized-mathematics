import Wilansky.TopologyForAnalysis.Chapter05.ConvexDomains
import Wilansky.TopologyForAnalysis.Chapter08.Beta
import Mathlib.SetTheory.Cardinal.Continuum

/-! The remainder of the naturals in their Stone–Čech compactification is not
homogeneous. Relative to a fixed discrete sequence, every ultrafilter describes
a point of the remainder. If all points were alike, one point would describe
every ultrafilter through a map of the naturals, and there are too few maps. -/

noncomputable section
namespace Wilansky.TopologyForAnalysis.Appendix
open Set Filter Topology Cardinal Chapter04 Chapter05 Chapter08

namespace NaturalRemainder

abbrev Free := {u : Ultrafilter ℕ // u ∉ range (pure : ℕ → Ultrafilter ℕ)}

def block (n : ℕ) : Set ℕ := {k | (Nat.unpair k).1 = n}

def sample (n : ℕ) : Ultrafilter ℕ := (hyperfilter ℕ).map (Nat.pair n)

theorem block_mem (n : ℕ) : block n ∈ sample n := by
  change Nat.pair n ⁻¹' block n ∈ hyperfilter ℕ
  have : Nat.pair n ⁻¹' block n = Set.univ := by ext; simp [block]
  rw [this]; exact univ_mem

theorem sample_free (n m : ℕ) : {m}ᶜ ∈ sample n := by
  change Nat.pair n ⁻¹' {m}ᶜ ∈ (hyperfilter ℕ : Filter ℕ)
  apply hyperfilter_le_cofinite
  rw [mem_cofinite, preimage_compl, compl_compl]
  exact (finite_singleton m).preimage fun _ _ _ _ h => (Nat.pair_eq_pair.mp h).2

/-- The limit of the samples along `q`. -/
def limit (q : Ultrafilter ℕ) : Free := ⟨q.bind sample, by
  rintro ⟨m, h⟩
  have single : ({m} : Set ℕ) ∈ q.bind sample := h ▸ Ultrafilter.mem_pure.mpr rfl
  have other : ({m} : Set ℕ)ᶜ ∈ q.bind sample :=
    show {n | ({m} : Set ℕ)ᶜ ∈ sample n} ∈ (q : Filter ℕ) from
      univ_mem' fun n => sample_free n m
  exact Ultrafilter.compl_notMem_iff.mpr single other⟩

def point (n : ℕ) : Free := ⟨sample n, by
  rintro ⟨m, h⟩
  exact Ultrafilter.compl_notMem_iff.mpr (h ▸ Ultrafilter.mem_pure.mpr rfl : {m} ∈ sample n)
    (sample_free n m)⟩

theorem basic_open (A : Set ℕ) : IsOpen {u : Free | A ∈ u.1} :=
  (ultrafilter_isOpen_basic A).preimage continuous_subtype_val

theorem basic_mem {U : Set Free} (opened : IsOpen U) {u : Free} (hu : u ∈ U) :
    ∃ A ∈ u.1, ∀ v : Free, A ∈ v.1 → v ∈ U := by
  obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.mp opened
  obtain ⟨_, ⟨A, rfl⟩, hA, sub⟩ := ultrafilterBasis_is_basis.mem_nhds_iff.mp (hV.mem_nhds hu)
  exact ⟨A, hA, fun v hv => sub hv⟩

/-- A homeomorphism recovers `q` from the point that it carries to `limit q`. -/
theorem recover (q : Ultrafilter ℕ) (p : Free) (h : Free ≃ₜ Free) (hp : h p = limit q) :
    ∃ f : ℕ → ℕ, p.1.map f = q := by
  classical
  let y (n : ℕ) := h.symm (point n)
  have image (n : ℕ) : h (y n) = point n := h.apply_symm_apply _
  have cells (n : ℕ) : ∃ A ∈ (y n).1, ∀ v : Free, A ∈ v.1 → block n ∈ (h v).1 :=
    basic_mem ((basic_open (block n)).preimage h.continuous)
      (show block n ∈ (h (y n)).1 by rw [image]; exact block_mem n)
  choose A hA inside using cells
  let f (k : ℕ) : ℕ := if c : ∃ n, k ∈ A n then Nat.find c else 0
  have value (n : ℕ) : f ⁻¹' {n} ∈ (y n).1 := by
    have later : ∀ m ∈ Iio n, (A m)ᶜ ∈ ((y n).1 : Filter ℕ) := fun m hm => by
      refine Ultrafilter.compl_mem_iff_notMem.mpr fun bad => ?_
      have first := inside m (y n) bad
      rw [image] at first
      obtain ⟨k, hk, hk'⟩ := (point n).1.nonempty_of_mem (inter_mem first (block_mem n))
      exact (mem_Iio.mp hm).ne ((show (Nat.unpair k).1 = m from hk).symm.trans hk')
    filter_upwards [hA n, (biInter_mem (finite_Iio n)).mpr later] with k hk hk'
    have c : ∃ n, k ∈ A n := ⟨n, hk⟩
    change f k = n
    simp only [f, dif_pos c]
    exact (Nat.find_eq_iff c).mpr ⟨hk, fun m hm => mem_iInter₂.mp hk' m hm⟩
  refine ⟨f, (Ultrafilter.eq_of_le fun E hE => ?_)⟩
  change f ⁻¹' E ∈ p.1
  by_contra bad
  have near : IsOpen (h.symm ⁻¹' {u : Free | (f ⁻¹' E)ᶜ ∈ u.1}) :=
    (basic_open _).preimage h.symm.continuous
  obtain ⟨B, hB, sub⟩ := basic_mem near (u := limit q) (by
    change (f ⁻¹' E)ᶜ ∈ (h.symm (limit q)).1
    rw [← hp, h.symm_apply_apply]
    exact Ultrafilter.compl_mem_iff_notMem.mpr bad)
  have many : {n | B ∈ sample n} ∈ q := hB
  obtain ⟨n, hn, hn'⟩ := q.nonempty_of_mem (inter_mem many hE)
  have miss : (f ⁻¹' E)ᶜ ∈ (y n).1 := sub (point n) hn
  obtain ⟨k, hk, hk'⟩ := (y n).1.nonempty_of_mem (inter_mem miss (value n))
  exact hk (by rw [mem_preimage, show f k = n from hk']; exact hn')

/-- A finite set of naturals with a finite collection of traces on it. -/
abbrev Trace := Finset ℕ × Finset (Finset ℕ)

open Classical in
def traces (u : Ultrafilter Trace) : Set (Set ℕ) :=
  {A | {t : Trace | t.1.filter (· ∈ A) ∈ t.2} ∈ u}

open Classical in
theorem all_traces : Function.Surjective traces := by
  intro S
  have separate (s : Finset (Set ℕ)) : ∃ F : Finset ℕ, ∀ A ∈ s, ∀ B ∈ s, A ≠ B →
      F.filter (· ∈ A) ≠ F.filter (· ∈ B) := by
    have differ (q : Set ℕ × Set ℕ) : ∃ k, q.1 ≠ q.2 → ¬ (k ∈ q.1 ↔ k ∈ q.2) := by
      by_cases h : q.1 = q.2
      · exact ⟨0, fun n => absurd h n⟩
      · obtain ⟨k, hk⟩ := not_forall.mp (mt Set.ext h)
        exact ⟨k, fun _ => hk⟩
    choose k hk using differ
    refine ⟨(s ×ˢ s).image k, fun A hA B hB ne same => hk (A, B) ne ?_⟩
    have inside : k (A, B) ∈ (s ×ˢ s).image k :=
      Finset.mem_image_of_mem k (Finset.mk_mem_product hA hB)
    have := Finset.ext_iff.mp same (k (A, B))
    simpa [Finset.mem_filter, inside] using this
  choose F hF using separate
  let shape (s : Finset (Set ℕ)) : Trace :=
    (F s, (s.filter (· ∈ S)).image fun B => (F s).filter (· ∈ B))
  let large : Ultrafilter (Finset (Set ℕ)) := Ultrafilter.of atTop
  refine ⟨large.map shape, Set.ext fun A => ?_⟩
  have eventually : ∀ᶠ s in (large : Filter (Finset (Set ℕ))), A ∈ s :=
    Ultrafilter.of_le atTop ((eventually_ge_atTop {A}).mono fun s h =>
      h (Finset.mem_singleton_self A))
  have key : ∀ᶠ s in (large : Filter (Finset (Set ℕ))),
      ((shape s).1.filter (· ∈ A) ∈ (shape s).2 ↔ A ∈ S) := eventually.mono fun s hs => by
    simp only [shape, Finset.mem_image, Finset.mem_filter]
    refine ⟨fun ⟨B, ⟨hB, hBS⟩, same⟩ => ?_, fun h => ⟨A, ⟨hs, h⟩, rfl⟩⟩
    by_contra miss
    exact hF s B hB A hs (fun e => miss (e ▸ hBS)) same
  change (∀ᶠ s in (large : Filter (Finset (Set ℕ))), (shape s).1.filter (· ∈ A) ∈ (shape s).2) ↔ _
  refine ⟨fun h => ?_, fun h => key.mono fun s hs => hs.mpr h⟩
  obtain ⟨s, hs, hs'⟩ := (h.and key).exists
  exact hs'.mp hs

theorem many : 𝔠 < #(Ultrafilter ℕ) := by
  have large : 𝔠 < #(Set (Set ℕ)) := by
    rw [mk_set, mk_set_nat]
    exact cantor _
  refine large.trans_le ((mk_le_of_surjective all_traces).trans ?_)
  obtain ⟨e⟩ : Nonempty (Trace ≃ ℕ) := nonempty_equiv_of_countable
  refine mk_le_of_injective (f := Ultrafilter.map e) fun u v same => ?_
  have := congrArg (Ultrafilter.map e.symm) same
  simpa [Ultrafilter.map_map] using this

theorem free_not_homogeneous : ¬ Homogeneous Free := by
  intro all
  let p := limit (pure 0)
  have code (q : Ultrafilter ℕ) : ∃ f : ℕ → ℕ, p.1.map f = q := by
    obtain ⟨h, hp⟩ := all p (limit q)
    exact recover q p h hp
  choose f hf using code
  have injective : Function.Injective f := fun q r same => by rw [← hf q, same, hf r]
  have := mk_le_of_injective injective
  rw [← power_def, mk_nat, aleph0_power_aleph0] at this
  exact many.not_ge this

/-- Ultrafilters are the points of the Stone–Čech compactification. -/
def model : Ultrafilter ℕ ≃ₜ Beta ℕ :=
  have back : Continuous (Ultrafilter.extend (eta : ℕ → Beta ℕ)) :=
    continuous_ultrafilter_extend _
  let forth : C(Beta ℕ, Ultrafilter ℕ) := extendCompact ⟨pure, continuous_of_discreteTopology⟩
  have left : forth ∘ Ultrafilter.extend (eta : ℕ → Beta ℕ) = id :=
    denseRange_pure.equalizer (forth.continuous.comp back) continuous_id (funext fun n => by
      simp only [Function.comp_apply, id, ultrafilter_extend_pure]
      exact extendCompact_eta _ _)
  have right : Ultrafilter.extend (eta : ℕ → Beta ℕ) ∘ forth = id :=
    etaDense.equalizer (back.comp forth.continuous) continuous_id (funext fun n => by
      simp only [Function.comp_apply, id]
      rw [show forth (eta n) = pure n from extendCompact_eta _ _, ultrafilter_extend_pure])
  { toFun := Ultrafilter.extend eta
    invFun := forth
    left_inv := congrFun left
    right_inv := congrFun right
    continuous_toFun := back
    continuous_invFun := forth.continuous }

end NaturalRemainder
open NaturalRemainder

-- Supplied proof of Table 15 (printed p. 344, PDF 364:37).
theorem p364_l37 : ¬ Homogeneous ↥(range (eta : ℕ → Beta ℕ))ᶜ := by
  intro all
  let e : Free ≃ₜ ↥(range (eta : ℕ → Beta ℕ))ᶜ := model.subtype fun u => by
    have value (n : ℕ) : model (pure n) = eta n := ultrafilter_extend_pure _ _
    refine not_congr ⟨?_, ?_⟩
    · rintro ⟨n, rfl⟩; exact ⟨n, (value n).symm⟩
    · rintro ⟨n, h⟩; exact ⟨n, model.injective ((value n).trans h)⟩
  refine free_not_homogeneous fun x y => ?_
  obtain ⟨h, hx⟩ := all (e x) (e y)
  exact ⟨(e.trans h).trans e.symm, by simp [hx]⟩
abbrev NaturalRemainderNotHomogeneous := p364_l37

end Wilansky.TopologyForAnalysis.Appendix
