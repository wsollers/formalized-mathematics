import Wilansky.TopologyForAnalysis.Chapter01.Cardinalities
import Wilansky.TopologyForAnalysis.Chapter03.SequentialSpaces
import Mathlib.Data.Nat.Factorization.Basic

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter03
open Set Filter Topology
variable {X : Type*}

def pointed (z : X) (large : Set X → Prop) (whole : large univ)
    (up : ∀ {U V}, large U → U ⊆ V → large V)
    (both : ∀ {U V}, large U → large V → large (U ∩ V)) : TopologicalSpace X where
  IsOpen U := z ∈ U → large U
  isOpen_univ _ := whole
  isOpen_inter _ _ left right h := both (left h.1) (right h.2)
  isOpen_sUnion _ family h := by
    obtain ⟨U,member,inside⟩ := h
    exact up (family U member inside) (subset_sUnion_of_mem member)

def problem_3_1_208_a (z : X) (blocks : ℕ → Set X) : TopologicalSpace X :=
  pointed z (fun U => ∀ k, (blocks k \ U).Finite) (fun _ => by simp)
    (fun small larger k => (small k).subset fun _ h => ⟨h.1,fun inside => h.2 (larger inside)⟩)
    (fun {U V} left right k => ((left k).union (right k)).subset fun y h => by
      by_cases inside : y ∈ U
      · exact Or.inr ⟨h.1,fun also => h.2 ⟨inside,also⟩⟩
      · exact Or.inl ⟨h.1,inside⟩)
abbrev BlockFan := @problem_3_1_208_a

theorem p051_l05 (z : X) (blocks : ℕ → Set X) (U : Set X) :
    U ∈ @nhds X (BlockFan z blocks) z ↔ z ∈ U ∧ ∀ k, (blocks k \ U).Finite := by
  letI := BlockFan z blocks
  refine ⟨fun near => ?_,fun h => (show IsOpen U from fun _ => h.2).mem_nhds h.1⟩
  obtain ⟨V,inside,opened,member⟩ := mem_nhds_iff.1 near
  exact ⟨inside member,fun k => (opened member k).subset fun _ h => ⟨h.1,fun hv => h.2 (inside hv)⟩⟩
abbrev BlockFanNeighborhoods := @p051_l05

theorem problem_3_1_208_b (z : X) (blocks : ℕ → Set X)
    (infinite : ∀ k, (blocks k).Infinite) (disjoint : Pairwise (fun i j => Disjoint (blocks i) (blocks j)))
    (away : ∀ k, z ∉ blocks k) : ¬ @FirstCountableAt X (BlockFan z blocks) z := by
  letI := BlockFan z blocks
  intro countable
  obtain ⟨V,_,base⟩ := problem_3_1_7 countable
  have meets (k : ℕ) : (V k ∩ blocks k).Nonempty := by
    have omitted := ((p051_l05 z blocks _).1 (base.1 _ ⟨k,rfl⟩)).2 k
    by_contra empty
    exact infinite k (omitted.subset fun x hx => ⟨hx,fun member => empty ⟨x,member,hx⟩⟩)
  choose selected belongs using meets
  have near : (range selected)ᶜ ∈ 𝓝 z := by
    apply (p051_l05 z blocks _).2
    refine ⟨?_,fun k => (finite_singleton (selected k)).subset ?_⟩
    · rintro ⟨k,rfl⟩; exact away k (belongs k).2
    · intro y h
      obtain ⟨i,rfl⟩ := not_not.mp h.2
      by_cases same : i = k
      · rw [same]; exact rfl
      · exact (disjoint_left.1 (disjoint same) (belongs i).2 h.1).elim
  obtain ⟨_,⟨k,rfl⟩,inside⟩ := base.2 _ near
  exact inside (belongs k).1 (mem_range_self k)
abbrev BlockFanNotFirstCountable := @problem_3_1_208_b

theorem problem_3_1_203_a (z : X) (blocks : ℕ → Set X) :
    @FrechetUrysohnSpace X (BlockFan z blocks) := by
  letI := BlockFan z blocks
  constructor
  intro S x adherent
  by_cases member : x ∈ S
  · exact ⟨fun _ => x,fun _ => member,tendsto_const_nhds⟩
  have same : x = z := by
    by_contra different
    have opened : IsOpen ({x} : Set X) := fun h => (different (Eq.symm h)).elim
    obtain ⟨y,rfl,inside⟩ := mem_closure_iff.1 adherent _ opened rfl
    exact member inside
  subst x
  have many : ∃ k, (blocks k ∩ S).Infinite := by
    by_contra! small
    have near : Sᶜ ∈ 𝓝 z := (p051_l05 z blocks _).2
      ⟨member,fun k => (small k).subset fun _ h => ⟨h.1,not_not.mp h.2⟩⟩
    obtain ⟨_,outside,inside⟩ := mem_closure_iff_nhds.1 adherent _ near
    exact outside inside
  obtain ⟨k,infinite⟩ := many
  let sequence := Set.Infinite.natEmbedding _ infinite
  let u := fun n => (sequence n).val
  have injective : Function.Injective u := fun _ _ equal => sequence.injective (Subtype.ext equal)
  refine ⟨u,fun n => (sequence n).property.2,fun N near => ?_⟩
  have small := ((p051_l05 z blocks N).1 near).2 k
  have avoids := (injective.tendsto_cofinite.mono_left atTop_le_cofinite)
    (show (blocks k \ N)ᶜ ∈ Filter.cofinite by rw [mem_cofinite,compl_compl]; exact small)
  exact mem_map.mpr (mem_of_superset (mem_map.mp avoids) fun n h => Classical.byContradiction
    fun outside => h ⟨(sequence n).property.1,outside⟩)
abbrev BlockFanClosureSequential := @problem_3_1_203_a

theorem problem_3_1_208_c :
    ∃ blocks : ℕ → Set (Option ℕ+), (⋃ k, blocks k) = {none}ᶜ ∧
      (∀ k, (blocks k).Infinite) ∧ Pairwise (fun i j => Disjoint (blocks i) (blocks j)) ∧
      (∀ U : Set (Option ℕ+), none ∉ U → IsOpen[BlockFan none blocks] U) ∧
      ¬ @FirstCountableAt _ (BlockFan none blocks) none := by
  obtain ⟨pieces,cover,infinite,disjoint⟩ := Chapter01.problem_1_2_104
  let index : ℕ ≃ ℕ+ := Equiv.pnatEquivNat.symm
  let blocks := fun i => some '' pieces (index i)
  have many (i : ℕ) : (blocks i).Infinite := (infinite _).image (by simp [Set.InjOn])
  have separate : Pairwise (fun i j => Disjoint (blocks i) (blocks j)) := by
    intro i j different
    apply disjoint_left.2
    rintro _ ⟨x,left,rfl⟩ ⟨y,right,equal⟩
    exact disjoint_left.1 (disjoint (index.injective.ne different)) left (Option.some.inj equal ▸ right)
  have away (i : ℕ) : none ∉ blocks i := by simp [blocks]
  refine ⟨blocks,?_,many,separate,fun U absent h => (absent h).elim,
    problem_3_1_208_b _ _ many separate away⟩
  ext point
  cases point with
  | none => simp [away]
  | some a =>
    obtain ⟨k,member⟩ := mem_iUnion.1 (show a ∈ ⋃ k, pieces k by rw [cover]; trivial)
    exact iff_of_true (mem_iUnion.2 ⟨index.symm k,a,by simpa using member,rfl⟩) (by simp)
abbrev CountableFanFromPositivePartition := problem_3_1_208_c

theorem problem_3_1_203_b : ∃ t : TopologicalSpace (Option ℕ+),
    @FrechetUrysohnSpace _ t ∧ ¬ @FirstCountableTopology _ t := by
  obtain ⟨blocks,_,_,_,_,failure⟩ := problem_3_1_208_c
  exact ⟨_,problem_3_1_203_a none blocks,fun countable => failure (countable.nhds_generated_countable _)⟩
abbrev CountableFrechetFan := problem_3_1_203_b

def p050_l31 (k : ℕ) := range fun j : ℕ => 2^k * (2*j+1)
abbrev OddMultipleBlock := p050_l31

theorem problem_3_1_203_hint :
    (⋃ k, OddMultipleBlock k) = {0}ᶜ ∧
    @FrechetUrysohnSpace ℕ (BlockFan 0 OddMultipleBlock) ∧
    ¬ @FirstCountableAt ℕ (BlockFan 0 OddMultipleBlock) 0 := by
  have away (k : ℕ) : 0 ∉ OddMultipleBlock k := by
    rintro ⟨j,equal⟩
    exact (by positivity : 0 < 2^k * (2*j+1)).ne' equal
  have infinite (k : ℕ) : (OddMultipleBlock k).Infinite := by
    apply infinite_range_of_injective
    intro i j same
    have := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < (2 : ℕ)^k) same
    omega
  have separated {k l : ℕ} (earlier : k < l) : Disjoint (OddMultipleBlock k) (OddMultipleBlock l) := by
    apply disjoint_left.2
    rintro _ ⟨i,rfl⟩ ⟨j,same⟩
    obtain ⟨s,hs⟩ := Nat.exists_eq_add_of_le (show k+1 ≤ l from earlier)
    change 2^l * (2*j+1) = 2^k * (2*i+1) at same
    simp only [hs, pow_add, pow_one, mul_assoc] at same
    have impossible := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < (2 : ℕ)^k) same
    omega
  have disjoint : Pairwise (fun i j => Disjoint (OddMultipleBlock i) (OddMultipleBlock j)) :=
    fun _ _ different => (lt_or_gt_of_ne different).elim separated (fun h => (separated h).symm)
  refine ⟨?_,problem_3_1_203_a _ _,problem_3_1_208_b _ _ infinite disjoint away⟩
  ext n
  constructor
  · intro member equal
    obtain ⟨k,belongs⟩ := mem_iUnion.1 member
    exact away k ((show n = 0 from equal) ▸ belongs)
  · intro nonzero
    obtain ⟨k,m,odd,factorization⟩ := Nat.exists_eq_two_pow_mul_odd (show n ≠ 0 from nonzero)
    obtain ⟨j,rfl⟩ := odd
    exact mem_iUnion.2 ⟨k,j,factorization.symm⟩
abbrev OddMultipleFan := problem_3_1_203_hint

theorem p050_l30 (U : Set ℕ) :
    (∀ k, (OddMultipleBlock k \ U).Finite) ↔
    ∃ m : ℕ → ℕ, StrictMono m ∧ ∀ k j, m k < j → 2^k * (2*j+1) ∈ U := by
  have row (k : ℕ) : Function.Injective (fun j : ℕ => 2^k * (2*j+1)) := by
    intro i j equal
    have := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < (2 : ℕ)^k) equal
    omega
  constructor
  · intro finite
    have tail (k : ℕ) : ∀ᶠ i in atTop, ∀ j > i, 2^k * (2*j+1) ∈ U := by
      have outside := ((row k).tendsto_cofinite.mono_left atTop_le_cofinite)
        (show (OddMultipleBlock k \ U)ᶜ ∈ Filter.cofinite by
          rw [mem_cofinite,compl_compl]; exact finite k)
      obtain ⟨start,avoids⟩ := mem_atTop_sets.1 outside
      exact (eventually_ge_atTop start).mono fun i late j later =>
        Classical.byContradiction fun missing => avoids j (late.trans later.le) ⟨⟨j,rfl⟩,missing⟩
    exact extraction_forall_of_eventually tail
  · rintro ⟨m,_,tail⟩ k
    apply ((finite_Iic (m k)).image (fun j : ℕ => 2^k * (2*j+1))).subset
    rintro _ ⟨⟨j,rfl⟩,outside⟩
    exact ⟨j,le_of_not_gt fun late => outside (tail k j late),rfl⟩
abbrev IncreasingFanThresholds := p050_l30

end Wilansky.TopologyForAnalysis.Chapter03
