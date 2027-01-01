import Wilansky.TopologyForAnalysis.Chapter10.Finiteness
import Wilansky.TopologyForAnalysis.Chapter11.Precompact
import Mathlib.Topology.Algebra.IsUniformGroup.Basic
import Mathlib.Order.Filter.Ultrafilter.Basic

/-! Products of pseudocompact groups. In a pseudocompact group every sequence
of nonempty open sets has a limit point along any prescribed ultrafilter on the
naturals. Limit points along one ultrafilter can be chosen coordinatewise, so
the property passes to products and bounds every continuous real function. -/

noncomputable section
namespace Wilansky.TopologyForAnalysis.Appendix
open Set Filter Topology Chapter04 Chapter10
open scoped Pointwise

namespace PseudocompactGroup

theorem cluster {X : Type*} [TopologicalSpace X] [CompletelyRegularSpace X]
    (bounded : Pseudocompact X) {D : ℕ → Set X} (down : Antitone D)
    (opened : ∀ n, IsOpen (D n)) (inhabited : ∀ n, (D n).Nonempty) :
    ∃ c, ∀ n, c ∈ closure (D n) := by
  by_contra! none
  refine finiteOpenSequence bounded (fun x => ?_) opened inhabited
  obtain ⟨n, hn⟩ := none x
  refine ⟨(closure (D n))ᶜ, isClosed_closure.isOpen_compl.mem_nhds hn, ?_⟩
  refine (finite_lt_nat n).subset fun k ⟨y, hy, out⟩ => ?_
  by_contra late
  exact out (subset_closure (down (not_lt.mp late) hy))

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

theorem symmetric {W : Set G} (hW : W ∈ 𝓝 (1 : G)) :
    ∃ O : Set G, IsOpen O ∧ 1 ∈ O ∧ (∀ x ∈ O, x⁻¹ ∈ O) ∧ ∀ x ∈ O, ∀ y ∈ O, x * y ∈ W := by
  obtain ⟨V, hV, one, sub⟩ := exists_open_nhds_one_mul_subset hW
  refine ⟨V ∩ V⁻¹, hV.inter hV.inv, ⟨one, by simpa using one⟩,
    fun x hx => ⟨hx.2, by simpa using hx.1⟩, fun x hx y hy => sub (mul_mem_mul hx.1 hy.1)⟩

theorem regular : CompletelyRegularSpace G := by
  letI := IsTopologicalGroup.rightUniformSpace G
  infer_instance

/-- Finitely many left translates of a neighborhood of the identity cover. -/
theorem translates (bounded : Pseudocompact G) {O : Set G} (hO : O ∈ 𝓝 (1 : G)) :
    ∃ t : Set G, t.Finite ∧ ∀ g, ∃ x ∈ t, x⁻¹ * g ∈ O := by
  letI := IsTopologicalGroup.rightUniformSpace G
  have total := Chapter11.problem_11_3_22_a bounded
  have near : {q : G × G | q.2 * q.1⁻¹ ∈ O} ∈ uniformity G := by
    rw [uniformity_eq_comap_nhds_one' G]
    exact ⟨O, hO, fun q h => h⟩
  obtain ⟨t, finite, cover⟩ := total _ near
  refine ⟨t⁻¹, finite.inv, fun g => ?_⟩
  obtain ⟨y, hy, h⟩ := mem_iUnion₂.mp (cover (mem_univ g⁻¹))
  exact ⟨y⁻¹, by simpa using hy, by simpa using h⟩

/-- Along any ultrafilter, nonempty open sets have a limit point. -/
theorem limitPoint (bounded : Pseudocompact G) (p : Ultrafilter ℕ) {U : ℕ → Set G}
    (opened : ∀ n, IsOpen (U n)) (inhabited : ∀ n, (U n).Nonempty) :
    ∃ z, ∀ V, IsOpen V → z ∈ V → ∀ᶠ n in (p : Filter ℕ), (V ∩ U n).Nonempty := by
  haveI : CompletelyRegularSpace G := regular
  choose g hg using inhabited
  have around (n : ℕ) : {x | g n * x ∈ U n} ∈ 𝓝 (1 : G) :=
    ((opened n).preimage (continuous_const_mul (g n))).mem_nhds (by simpa using hg n)
  choose shrink so s1 sinv smul using fun W : {W : Set G // W ∈ 𝓝 1} => symmetric W.2
  let O' : ℕ → {W : Set G // IsOpen W ∧ 1 ∈ W} := Nat.rec
    ⟨shrink ⟨_, around 0⟩, so _, s1 _⟩
    fun n W => ⟨shrink ⟨_, inter_mem (W.2.1.mem_nhds W.2.2) (around (n + 1))⟩, so _, s1 _⟩
  let O (n : ℕ) : Set G := (O' n).1
  have Oo (n : ℕ) : IsOpen (O n) := (O' n).2.1
  have O1 (n : ℕ) : 1 ∈ O n := (O' n).2.2
  have Oinv (n : ℕ) : ∀ x ∈ O n, x⁻¹ ∈ O n := by cases n <;> exact sinv _
  have Omul (n : ℕ) : ∀ x ∈ O (n + 1), ∀ y ∈ O (n + 1), x * y ∈ O n :=
    fun x hx y hy => (smul _ x hx y hy).1
  have Oin (n : ℕ) : ∀ x ∈ O n, g n * x ∈ U n := by
    cases n with
    | zero => exact fun x hx => by simpa using smul _ x hx 1 (s1 _)
    | succ n => exact fun x hx => by simpa using (smul _ x hx 1 (s1 _)).2
  have down : Antitone O := antitone_nat_of_succ_le fun n x hx => by
    simpa using Omul n x hx 1 (O1 (n + 1))
  have closed (n : ℕ) (a : G) {x : G} (hx : x ∈ closure {y | a * y ∈ O (n + 1)}) :
      a * x ∈ O n := by
    have : {y | x⁻¹ * y ∈ O (n + 1)} ∈ 𝓝 x :=
      IsOpen.mem_nhds ((Oo (n + 1)).preimage (continuous_const_mul x⁻¹))
        (show x⁻¹ * x ∈ O (n + 1) by rw [inv_mul_cancel]; exact O1 (n + 1))
    obtain ⟨y, hy, hy'⟩ := mem_closure_iff_nhds.mp hx _ this
    have := Omul n _ hy' _ (Oinv (n + 1) _ hy)
    simpa [mul_assoc] using this
  let N : Set G := {x | ∀ n, x ∈ O n}
  have Ninv {x : G} (hx : x ∈ N) : x⁻¹ ∈ N := fun n => Oinv n x (hx n)
  -- The chosen neighborhoods shrink to `N` in the original topology.
  have tube {V : Set G} (hV : V ∈ 𝓝 (1 : G)) : ∃ n, O n ⊆ V * N := by
    obtain ⟨V', Vo, V1, Vinv, Vmul⟩ := symmetric hV
    by_contra! far
    have opn : IsOpen (V' * N) := Vo.mul_right
    have sep {x : G} (hx : x ∈ closure (V' * N)) : x ∈ V * N := by
      have : {y | y * x⁻¹ ∈ V'} ∈ 𝓝 x :=
        (Vo.preimage (continuous_mul_const x⁻¹)).mem_nhds (by simpa using V1)
      obtain ⟨_, hy, v, hv, m, hm, rfl⟩ := mem_closure_iff_nhds.mp hx _ this
      refine ⟨_, Vmul _ (Vinv _ hy) _ hv, m, hm, ?_⟩
      simp [mul_assoc]
    obtain ⟨c, hc⟩ := cluster bounded (D := fun n => O n \ closure (V' * N))
      (fun i j h => sdiff_subset_sdiff_left (down h)) (fun n => (Oo n).sdiff isClosed_closure)
      fun n => by
        obtain ⟨x, hx, out⟩ := not_subset.mp (far n)
        exact ⟨x, hx, fun h => out (sep h)⟩
    have cN : c ∈ N := fun n => by
      simpa using closed n 1 (closure_mono (fun y hy => by simpa using hy.1) (hc (n + 1)))
    obtain ⟨y, hy, hy'⟩ := mem_closure_iff_nhds.mp (hc 0) _
      (opn.mem_nhds ⟨1, V1, c, cN, one_mul c⟩)
    exact hy'.2 (subset_closure hy)
  have pick (k : ℕ) : ∃ x, ∀ᶠ n in (p : Filter ℕ), x⁻¹ * g n ∈ O k := by
    obtain ⟨t, finite, cover⟩ := translates bounded ((Oo k).mem_nhds (O1 k))
    have : ∀ᶠ n in (p : Filter ℕ), ∃ x ∈ t, x⁻¹ * g n ∈ O k := Eventually.of_forall fun n => cover _
    obtain ⟨x, -, hx⟩ := (Ultrafilter.eventually_exists_mem_iff finite).mp this
    exact ⟨x, hx⟩
  choose x hx using pick
  obtain ⟨z, hz⟩ := cluster bounded (D := fun k => ⋂ j ∈ Iic k, {y | (x j)⁻¹ * y ∈ O j})
    (fun i j h => biInter_subset_biInter_left (Iic_subset_Iic.mpr h))
    (fun k => (finite_Iic k).isOpen_biInter fun j _ => (Oo j).preimage (continuous_const_mul _))
    fun k => by
      obtain ⟨n, hn⟩ := ((eventually_all_finite (finite_Iic k)).mpr fun j _ => hx j).exists
      exact ⟨g n, mem_iInter₂.mpr hn⟩
  refine ⟨z, fun V Vo zV => ?_⟩
  obtain ⟨k, hk⟩ := tube (V := {y | z * y ∈ V})
    ((Vo.preimage (continuous_const_mul z)).mem_nhds (by simpa using zV))
  have near : (x (k + 2))⁻¹ * z ∈ O (k + 1) := closed (k + 1) _
    (closure_mono (fun y hy => mem_iInter₂.mp hy (k + 2) (mem_Iic.mpr le_rfl)) (hz (k + 2)))
  filter_upwards [hx (k + 2)] with n hn
  have step := Omul k _ (Oinv (k + 1) _ near) _ (down (Nat.le_succ (k + 1)) hn)
  obtain ⟨v, hv, m, hm, e⟩ := hk step
  have same : z * v = g n * m⁻¹ := by
    have : v * m = z⁻¹ * g n := by simpa [mul_assoc] using e
    rw [eq_mul_inv_iff_mul_eq, mul_assoc, this, mul_inv_cancel_left]
  exact ⟨z * v, hv, same ▸ Oin n _ (Ninv hm n)⟩

end PseudocompactGroup
open PseudocompactGroup

-- Supplied proof of Table 24 (printed p. 352, PDF 372:27).
theorem p372_l27 {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
    [∀ i, IsTopologicalGroup (G i)] (bounded : ∀ i, Pseudocompact (G i)) :
    Pseudocompact (∀ i, G i) := by
  classical
  by_contra failure
  obtain ⟨f, large⟩ := p212_l45 failure
  choose g hg using fun n : ℕ => large n
  have box (n : ℕ) : ∃ U : ∀ i, Set (G i), (∀ i, IsOpen (U i)) ∧ (∀ i, g n i ∈ U i) ∧
      univ.pi U ⊆ {x | (n : ℝ) < f x} := by
    obtain ⟨I, u, hu, sub⟩ := isOpen_pi_iff.mp (isOpen_lt continuous_const f.continuous) _ (hg n)
    refine ⟨fun i => if i ∈ I then u i else univ, fun i => ?_, fun i => ?_, fun x hx => sub ?_⟩
    · by_cases h : i ∈ I <;> simp [h, hu]
    · by_cases h : i ∈ I <;> simp [h, hu]
    · intro i hi
      simpa [Finset.mem_coe.mp hi] using hx i (mem_univ i)
  choose U opened hits sub using box
  choose z hz using fun i => limitPoint (bounded i) (hyperfilter ℕ) (fun n => opened n i)
    fun n => ⟨g n i, hits n i⟩
  obtain ⟨I, V, hV, small⟩ := isOpen_pi_iff.mp
    (isOpen_lt f.continuous (continuous_const (y := f z + 1))) z (lt_add_one (f z))
  have often : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), ∀ i ∈ I, (V i ∩ U n i).Nonempty :=
    (eventually_all_finset I).mpr fun i hi => hz i _ (hV i hi).1 (hV i hi).2
  obtain ⟨m, hm⟩ := exists_nat_gt (f z + 1)
  have late : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), m ≤ n :=
    Nat.hyperfilter_le_atTop (eventually_ge_atTop m)
  obtain ⟨n, meets, hn⟩ := (often.and late).exists
  let y (i : ι) : G i := if h : i ∈ I then (meets i h).some else g n i
  have inV : f y < f z + 1 := small fun i hi => by
    have hi := Finset.mem_coe.mp hi
    simpa [y, hi] using (meets i hi).some_mem.1
  have inU : (n : ℝ) < f y := sub n fun i _ => by
    by_cases h : i ∈ I
    · simpa [y, h] using (meets i h).some_mem.2
    · simpa [y, h] using hits n i
  have : (m : ℝ) ≤ n := Nat.cast_le.mpr hn
  linarith
abbrev ProductsOfPseudocompactGroups := @p372_l27

end Wilansky.TopologyForAnalysis.Appendix
