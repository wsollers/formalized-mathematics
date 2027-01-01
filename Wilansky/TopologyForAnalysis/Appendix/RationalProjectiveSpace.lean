import Wilansky.TopologyForAnalysis.Chapter05.ConvexDomains
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.Instances.Rat
import Mathlib.Data.Finsupp.Encodable

/-! Lines through zero in the finitely supported rational sequences, with the
quotient of the product topology, form a countable connected homogeneous
Hausdorff space. -/

noncomputable section
namespace Wilansky.TopologyForAnalysis.Appendix
open Set Filter Topology Chapter05

namespace RationalProjective

/-- Rational sequences with finitely many nonzero terms. -/
def Sequences : Submodule ℚ (ℕ → ℚ) where
  carrier := {w | (Function.support w).Finite}
  zero_mem' := by simp
  add_mem' ha hb := (ha.union hb).subset (Function.support_add _ _)
  smul_mem' c _ h := h.subset (Function.support_const_smul_subset c _)

abbrev Vectors := {w : Sequences // w ≠ 0}

def proportional : Setoid Vectors where
  r v w := ∃ c : ℚ, c ≠ 0 ∧ c • v.1 = w.1
  iseqv :=
    { refl := fun _ => ⟨1, one_ne_zero, one_smul _ _⟩
      symm := fun ⟨c, hc, h⟩ => ⟨c⁻¹, inv_ne_zero hc, by rw [← h, inv_smul_smul₀ hc]⟩
      trans := fun ⟨c, hc, h⟩ ⟨d, hd, k⟩ => ⟨d * c, mul_ne_zero hd hc, by rw [mul_smul, h, k]⟩ }

abbrev Lines := Quotient proportional

def line (v : Vectors) : Lines := Quotient.mk proportional v

theorem line_eq {v w : Vectors} : line v = line w ↔ ∃ c : ℚ, c ≠ 0 ∧ c • v.1 = w.1 := Quotient.eq

theorem continuous_line : Continuous line := continuous_quotient_mk'

theorem continuous_entry (i : ℕ) : Continuous fun v : Vectors => v.1.1 i :=
  (continuous_apply i).comp (continuous_subtype_val.comp continuous_subtype_val)

theorem nonzero_entry (v : Vectors) : ∃ i, v.1.1 i ≠ 0 := by
  by_contra! h
  exact v.2 (Subtype.ext (funext h))

instance : Countable Sequences := by
  refine Function.Injective.countable (β := ℕ →₀ ℚ)
    (f := fun w => Finsupp.ofSupportFinite w.1 w.2) fun v w same => Subtype.ext ?_
  exact congrArg (fun f : ℕ →₀ ℚ => (f : ℕ → ℚ)) same

instance : Countable Lines := Quotient.countable

/-- The vector with entries `1` and `n`, then zeros. -/
def sample (n : ℕ) : Vectors :=
  ⟨⟨fun i => if i = 0 then 1 else if i = 1 then n else 0,
    (finite_le_nat 1).subset fun i hi => by
      by_contra! h
      have : ¬ i ≤ 1 := h
      simp [show i ≠ 0 by omega, show i ≠ 1 by omega] at hi⟩,
    fun h => by simpa using congrFun (congrArg Subtype.val h) 0⟩

instance : Infinite Lines := by
  refine Infinite.of_injective (fun n => line (sample n)) fun m n same => ?_
  obtain ⟨c, -, h⟩ := line_eq.mp same
  have zero := congrFun (congrArg Subtype.val h) 0
  have one := congrFun (congrArg Subtype.val h) 1
  simp only [sample, SetLike.val_smul, Pi.smul_apply, smul_eq_mul, if_true, mul_one,
    one_ne_zero, if_false] at zero one
  rw [zero, one_mul] at one
  exact_mod_cast one

/-- Failure of proportionality to `u` in entries `i` and `j`. -/
def defect (u : Vectors) (i j : ℕ) (w : Vectors) : ℚ :=
  (w.1.1 i * u.1.1 j - w.1.1 j * u.1.1 i) ^ 2

theorem continuous_defect (u : Vectors) (i j : ℕ) : Continuous (defect u i j) := by
  have hi := continuous_entry i
  have hj := continuous_entry j
  unfold defect
  fun_prop

theorem defect_scale (u : Vectors) (i j : ℕ) {v w : Vectors} {c : ℚ} (h : c • v.1 = w.1) :
    defect u i j w = c ^ 2 * defect u i j v := by
  have entry (k : ℕ) : w.1.1 k = c * v.1.1 k := by rw [← h]; rfl
  simp only [defect, entry]; ring

theorem saturated_open {A : Set Vectors} (opened : IsOpen A)
    (saturated : ∀ v w : Vectors, line v = line w → v ∈ A → w ∈ A) : IsOpen (line '' A) := by
  refine isOpen_coinduced.mpr ?_
  convert opened using 1
  ext w
  exact ⟨fun ⟨v, hv, same⟩ => saturated v w same hv, fun hw => ⟨w, hw, rfl⟩⟩

instance : T2Space Lines := by
  refine ⟨fun p q different => ?_⟩
  induction p using Quotient.inductionOn with | h x => ?_
  induction q using Quotient.inductionOn with | h y => ?_
  have minor : ∃ i j, x.1.1 i * y.1.1 j ≠ x.1.1 j * y.1.1 i := by
    by_contra! all
    obtain ⟨i, hi⟩ := nonzero_entry x
    have hy : y.1.1 i ≠ 0 := by
      intro zero
      obtain ⟨j, hj⟩ := nonzero_entry y
      have := all i j
      rw [zero, mul_zero] at this
      exact (mul_ne_zero hi hj) this
    refine different (line_eq.mpr ⟨y.1.1 i / x.1.1 i, div_ne_zero hy hi,
      Subtype.ext (funext fun j => ?_)⟩)
    change y.1.1 i / x.1.1 i * x.1.1 j = y.1.1 j
    rw [div_mul_eq_mul_div, div_eq_iff hi]
    linarith [all i j]
  obtain ⟨i, j, minor⟩ := minor
  have compare (u v : Vectors) : IsOpen (line '' {w | defect u i j w < defect v i j w}) := by
    refine saturated_open (isOpen_lt (continuous_defect u i j) (continuous_defect v i j)) ?_
    intro a b same less
    obtain ⟨c, hc, h⟩ := line_eq.mp same
    change defect u i j b < defect v i j b
    rw [defect_scale u i j h, defect_scale v i j h]
    exact mul_lt_mul_of_pos_left less (by positivity)
  have self (u : Vectors) : defect u i j u = 0 := by unfold defect; ring
  have positive : 0 < defect y i j x := by
    have : x.1.1 i * y.1.1 j - x.1.1 j * y.1.1 i ≠ 0 := sub_ne_zero.mpr minor
    unfold defect; positivity
  have positive' : 0 < defect x i j y := by
    have : defect x i j y = defect y i j x := by unfold defect; ring
    rwa [this]
  refine ⟨_, _, compare x y, compare y x, ⟨x, by simpa [self] using positive, rfl⟩,
    ⟨y, by simpa [self] using positive', rfl⟩, disjoint_left.mpr ?_⟩
  rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, same⟩
  obtain ⟨c, hc, h⟩ := line_eq.mp same
  have ha' : defect x i j a < defect y i j a := ha
  rw [defect_scale x i j h, defect_scale y i j h] at ha'
  exact lt_asymm (lt_of_mul_lt_mul_left ha' (sq_nonneg c)) hb

/-- A nonempty clopen union of lines contains every vector with enough leading zeros. -/
theorem contains_tail {A : Set Vectors} (clopen : IsClopen A)
    (saturated : ∀ v w : Vectors, line v = line w → v ∈ A → w ∈ A) {x : Vectors} (hx : x ∈ A) :
    ∃ n : ℕ, ∀ z : Vectors, (∀ i < n, z.1.1 i = 0) → z ∈ A := by
  have induced : IsInducing fun v : Vectors => v.1.1 :=
    IsInducing.subtypeVal.comp IsInducing.subtypeVal
  obtain ⟨O, opened, rfl⟩ := induced.isOpen_iff.mp clopen.isOpen
  obtain ⟨F, windows, inside, box⟩ := isOpen_pi_iff.mp opened _ hx
  refine ⟨F.sup id + 1, fun z leading => ?_⟩
  let n := F.sup id + 1
  -- Keep the first entries of `x` and multiply the tail `z` by a large factor.
  let w (k : ℕ) : Vectors :=
    ⟨⟨fun i => if i < n then x.1.1 i else (k + 1 : ℚ) * z.1.1 i,
      (x.1.2.union z.1.2).subset fun i hi => by
        by_contra h
        simp only [mem_union, Function.mem_support, not_or, not_not] at h
        simp [h.1, h.2] at hi⟩, fun h => by
          obtain ⟨i, hi⟩ := nonzero_entry z
          have large : ¬ i < n := fun less => hi (leading i less)
          have := congrFun (congrArg Subtype.val h) i
          simp only [large, if_false] at this
          exact (mul_ne_zero (by positivity) hi) this⟩
  have member (k : ℕ) : w k ∈ (fun v : Vectors => v.1.1) ⁻¹' O := box fun i hi => by
    have less : i < n := Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
    change (if i < n then x.1.1 i else _) ∈ windows i
    rw [if_pos less]
    exact (inside i hi).2
  let scaled (k : ℕ) : Vectors := ⟨(k + 1 : ℚ)⁻¹ • (w k).1,
    smul_ne_zero (by positivity) (w k).2⟩
  have scaledMember (k : ℕ) : scaled k ∈ (fun v : Vectors => v.1.1) ⁻¹' O :=
    saturated (w k) (scaled k) (line_eq.mpr ⟨_, by positivity, rfl⟩) (member k)
  refine clopen.isClosed.mem_of_tendsto (b := atTop) (f := scaled) ?_
    (Eventually.of_forall scaledMember)
  rw [induced.tendsto_nhds_iff, tendsto_pi_nhds]
  intro i
  change Tendsto (fun k : ℕ => (k + 1 : ℚ)⁻¹ * if i < n then x.1.1 i else (k + 1 : ℚ) * z.1.1 i)
    atTop (𝓝 (z.1.1 i))
  by_cases less : i < n
  · simp only [less, if_true, leading i less]
    have zero : Tendsto (fun k : ℕ => (k + 1 : ℚ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    simpa using zero.mul_const (x.1.1 i)
  · simp only [less, if_false]
    refine tendsto_const_nhds.congr fun k => ?_
    rw [inv_mul_cancel_left₀ (by positivity)]

/-- A vector supported at a single late place. -/
def late (n : ℕ) : Vectors :=
  ⟨⟨Pi.single n 1, (finite_singleton n).subset Pi.support_single_subset⟩,
    fun h => by simpa using congrFun (congrArg Subtype.val h) n⟩

instance : PreconnectedSpace Lines := by
  refine preconnectedSpace_iff_clopen.mpr fun U clopen => ?_
  by_contra! h
  obtain ⟨⟨p, hp⟩, q, hq⟩ := And.imp_right (ne_univ_iff_exists_notMem U).mp h
  induction p using Quotient.inductionOn with | h x => ?_
  induction q using Quotient.inductionOn with | h y => ?_
  have pulled := clopen.preimage continuous_line
  obtain ⟨m, inU⟩ := contains_tail pulled
    (fun v w same hv => by change line w ∈ U; rw [← same]; exact hv) (x := x) hp
  obtain ⟨n, outU⟩ := contains_tail pulled.compl
    (fun v w same hv => by change line w ∉ U; rw [← same]; exact hv) (x := y) hq
  have zeros (i : ℕ) (h : i < max m n) : (late (max m n)).1.1 i = 0 :=
    Pi.single_eq_of_ne h.ne 1
  exact outU _ (fun i hi => zeros i (hi.trans_le (le_max_right _ _)))
    (inU _ fun i hi => zeros i (hi.trans_le (le_max_left _ _)))

/-- A linear symmetry induces a symmetry of the space of lines. -/
def induced (T : Sequences ≃L[ℚ] Sequences) : Lines ≃ₜ Lines := by
  let move (S : Sequences ≃L[ℚ] Sequences) (v : Vectors) : Vectors :=
    ⟨S v.1, S.map_ne_zero_iff.mpr v.2⟩
  have respects (S : Sequences ≃L[ℚ] Sequences) (v w : Vectors) :
      proportional v w → proportional (move S v) (move S w) := fun ⟨c, hc, h⟩ =>
    ⟨c, hc, by change c • S v.1 = S w.1; rw [← map_smul, h]⟩
  have continuous (S : Sequences ≃L[ℚ] Sequences) :
      Continuous (Quotient.map (move S) (respects S)) :=
    ((S.continuous.comp continuous_subtype_val).subtype_mk _).quotient_map' (respects S)
  refine ⟨⟨Quotient.map (move T) (respects T), Quotient.map (move T.symm) (respects T.symm),
    fun p => ?_, fun p => ?_⟩, continuous T, continuous T.symm⟩
  · induction p using Quotient.inductionOn with | h v => ?_
    exact congrArg line (Subtype.ext (T.symm_apply_apply v.1))
  · induction p using Quotient.inductionOn with | h v => ?_
    exact congrArg line (Subtype.ext (T.apply_symm_apply v.1))

/-- Add a multiple of a vector killed by the functional. -/
def transvection (φ : Sequences →L[ℚ] ℚ) (d : Sequences) (kills : φ d = 0) :
    Sequences ≃L[ℚ] Sequences :=
  ContinuousLinearEquiv.equivOfInverse (.id ℚ _ + φ.smulRight d) (.id ℚ _ - φ.smulRight d)
    (fun v => by simp [kills]) (fun v => by simp [kills])

def entry (i : ℕ) : Sequences →L[ℚ] ℚ := (ContinuousLinearMap.proj i).comp Sequences.subtypeL

theorem move_normalized (x y : Vectors) (φ : Sequences →L[ℚ] ℚ) (hx : φ x.1 = 1)
    (hy : φ y.1 = 1) : ∃ e : Lines ≃ₜ Lines, e (line x) = line y := by
  let T := transvection φ (y.1 - x.1) (by rw [map_sub, hx, hy, sub_self])
  refine ⟨induced T, congrArg line (Subtype.ext ?_)⟩
  change x.1 + φ x.1 • (y.1 - x.1) = y.1
  rw [hx, one_smul, add_sub_cancel]

theorem homogeneous : Homogeneous Lines := by
  intro p q
  induction p using Quotient.inductionOn with | h x => ?_
  induction q using Quotient.inductionOn with | h y => ?_
  by_cases common : ∃ i, x.1.1 i ≠ 0 ∧ y.1.1 i ≠ 0
  · obtain ⟨i, hx, hy⟩ := common
    let y' : Vectors := ⟨(x.1.1 i / y.1.1 i) • y.1, smul_ne_zero (div_ne_zero hx hy) y.2⟩
    have same : line y = line y' := line_eq.mpr ⟨_, div_ne_zero hx hy, rfl⟩
    change ∃ e : Lines ≃ₜ Lines, e (line x) = line y
    rw [same]
    refine move_normalized x y' ((x.1.1 i)⁻¹ • entry i) (inv_mul_cancel₀ hx) ?_
    change (x.1.1 i)⁻¹ * (x.1.1 i / y.1.1 i * y.1.1 i) = 1
    rw [div_mul_cancel₀ _ hy, inv_mul_cancel₀ hx]
  · push Not at common
    obtain ⟨i, hx⟩ := nonzero_entry x
    obtain ⟨j, hy⟩ := nonzero_entry y
    have yi := common i hx
    have xj : x.1.1 j = 0 := by_contra fun h => hy (common j h)
    refine move_normalized x y ((x.1.1 i)⁻¹ • entry i + (y.1.1 j)⁻¹ • entry j) ?_ ?_
    · change (x.1.1 i)⁻¹ * x.1.1 i + (y.1.1 j)⁻¹ * x.1.1 j = 1
      rw [xj, inv_mul_cancel₀ hx]; ring
    · change (x.1.1 i)⁻¹ * y.1.1 i + (y.1.1 j)⁻¹ * y.1.1 j = 1
      rw [yi, inv_mul_cancel₀ hy]; ring

end RationalProjective

-- Supplied proof of Table 15 (printed p. 344, PDF 364:47).
theorem p364_l47 : ∃ (X : Type) (_ : TopologicalSpace X), Countable X ∧ Infinite X ∧
    T2Space X ∧ PreconnectedSpace X ∧ Homogeneous X :=
  ⟨RationalProjective.Lines, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, RationalProjective.homogeneous⟩
abbrev CountableConnectedHomogeneousHausdorffSpace := p364_l47

end Wilansky.TopologyForAnalysis.Appendix
