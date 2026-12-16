import Rudin.PrinciplesOfMathematicalAnalysis.Chapter11.SetSeries

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter11
open Filter Topology Set
noncomputable section

open MeasureTheory Set Filter
variable {X : Type*} {C : Set (Set X)} {A B : Set X} {φ : Set X → EReal}

local notation "R" => definition_11_1
local notation "S" => definition_11_1_sigma
local notation "Φ" => definition_11_2
local notation "Add" => definition_11_2_add
local notation "CA" => definition_11_2_countable

open scoped Function

theorem definition_11_2_empty (r : R C) (u : Φ C φ) (h : Add C φ) : φ ∅ = 0 := by
  obtain ⟨A,a,x,l⟩ := u.1
  have t := h (helper_ring r ⟨A,a⟩).empty_mem a (by simp)
  rw [empty_union,l] at t
  have e := congrArg (fun z : EReal => z - x) t
  rwa [EReal.add_sub_cancel_right,← EReal.coe_sub,sub_self,EReal.coe_zero,eq_comm] at e
noncomputable abbrev EmptySetValue := @definition_11_2_empty

theorem definition_11_2_finite (r : R C) (u : Φ C φ) (h : Add C φ)
    {ι : Type*} (s : ι → Set X) (F : Finset ι) (m : ∀ i, s i ∈ C) (d : Pairwise (Disjoint on s)) :
    φ (⋃ i ∈ F, s i) = ∑ i ∈ F, φ (s i) := by
  classical
  induction F using Finset.induction with
  | empty => simpa using definition_11_2_empty r u h
  | @insert i F hi ih =>
    have a := (helper_ring r ⟨_,m i⟩).biUnion_mem (s := s) F fun j _ => m j
    simp only [Finset.set_biUnion_insert,Finset.sum_insert hi]
    rw [h (m i) a,ih]
    exact disjoint_iUnion_right.mpr fun j => disjoint_iUnion_right.mpr fun hj =>
      d (show i ≠ j from fun e => hi (e.symm ▸ hj))
noncomputable abbrev DisjointFiniteValue := @definition_11_2_finite

theorem definition_11_2_modular (r : R C) (h : Add C φ) (a : A ∈ C) (b : B ∈ C) :
    φ (A ∪ B) + φ (A ∩ B) = φ A + φ B := by
  have d := (r a b).2
  have j := (definition_11_1_inter r a b).2
  have l := h d b disjoint_sdiff_left
  have e := h d j (disjoint_sdiff_left.mono_right inter_subset_right)
  rw [show A \ B ∪ B = A ∪ B by ext; simp] at l
  rw [show A \ B ∪ A ∩ B = A by ext; simp] at e
  rw [l,e,add_right_comm]
noncomputable abbrev ModularIdentity := @definition_11_2_modular

theorem definition_11_2_mono (r : R C) (h : Add C φ) (l : ∀ A ∈ C, 0 ≤ φ A)
    (a : A ∈ C) (b : B ∈ C) (s : A ⊆ B) : φ A ≤ φ B := by
  have e := h (r b a).2 a disjoint_sdiff_left
  rw [sdiff_union_of_subset s] at e
  rw [e]
  exact le_add_of_nonneg_left (l _ (r b a).2)
noncomputable abbrev NonnegativeMonotonicity := @definition_11_2_mono

theorem definition_11_2_diff (r : R C) (h : Add C φ) (a : A ∈ C) (b : B ∈ C)
    (s : B ⊆ A) (t : φ B ≠ ⊤) (l : φ B ≠ ⊥) : φ (A \ B) = φ A - φ B := by
  have e := h (r a b).2 b disjoint_sdiff_left
  rw [sdiff_union_of_subset s] at e
  rw [e,← EReal.coe_toReal t l,EReal.add_sub_cancel_right]
noncomputable abbrev FiniteSubtraction := @definition_11_2_diff

theorem helper_countable_add (r : R C) (u : Φ C φ) (h : CA C φ) : Add C φ := by
  obtain ⟨U,m,x,e⟩ := u.1
  have w := (helper_ring r ⟨U,m⟩).empty_mem
  let s := fun n : ℕ => if n = 0 then U else ∅
  have b : (⋃ n, s n) = U := by ext; simp [s]
  have p := h s (fun i => by unfold s; split <;> assumption)
    (by intro i j ij; change Disjoint (s i) (s j); unfold s; split_ifs <;> simp_all) (by rwa [b])
  rw [b,e] at p
  have z : φ ∅ = 0 := by
    have c := EReal.continuousAt_add (p := ((x:EReal),φ ∅))
      (.inl (EReal.coe_ne_top x)) (.inl (EReal.coe_ne_bot x))
    have l : Tendsto (fun n => (∑ i ∈ Finset.range n, φ (s i)) + φ ∅) atTop (𝓝 ((x:EReal)+φ ∅)) :=
      c.tendsto.comp (p.prodMk_nhds tendsto_const_nhds)
    have a := p.comp (tendsto_add_atTop_nat 1)
    have y : (x:EReal) = x + φ ∅ := tendsto_nhds_unique
      (a.congr' (show _ =ᶠ[atTop] (fun n => (∑ i ∈ Finset.range n, φ (s i)) + φ ∅) by
        filter_upwards [eventually_gt_atTop 0] with n hn
        simp [Function.comp_def,Finset.sum_range_succ,s,hn.ne'])) l
    have f := congrArg (fun z : EReal => z - x) y
    rwa [EReal.add_sub_cancel_left,← EReal.coe_sub,sub_self,EReal.coe_zero,eq_comm] at f
  intro A B a b' d
  let t := fun n : ℕ => if n = 0 then A else if n = 1 then B else ∅
  have k : (⋃ n, t n) = A ∪ B := by
    ext y; simp only [mem_iUnion,mem_union]
    constructor
    · rintro ⟨n,hn⟩
      unfold t at hn;split_ifs at hn <;> simp_all
    rintro (ha|hb)
    · exact ⟨0,ha⟩
    exact ⟨1,hb⟩
  have q := h t (fun i => by unfold t; split_ifs <;> assumption)
    (by intro i j ij; change Disjoint (t i) (t j); unfold t;split_ifs <;> simp_all [d.symm]) (by rw [k]; exact (r a b').1)
  rw [k] at q
  refine tendsto_nhds_unique q (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop 2] with n hn
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hn
  induction n with
  | zero => simp [Finset.sum_range_succ,t]
  | succ n ih =>
    rw [← Nat.add_assoc,Finset.sum_range_succ]
    simp [t,z,show 2+n ≠ 1 by omega] at ih ⊢
    exact ih
noncomputable abbrev CountableImpliesBinary := @helper_countable_add

theorem theorem_11_3 (r : R C) (u : Φ C φ) (h : CA C φ)
    {s : ℕ → Set X} (a : ∀ n, s n ∈ C) (l : Monotone s) (m : (⋃ i, s i) ∈ C) :
    Tendsto (fun n => φ (s n)) atTop (𝓝 (φ (⋃ i, s i))) := by
  have q := (helper_ring r ⟨_,m⟩).disjointed_mem a
  have e := h (disjointed s) q (disjoint_disjointed s) (by rwa [iUnion_disjointed])
  rw [iUnion_disjointed] at e
  refine (e.comp (tendsto_add_atTop_nat 1)).congr' (Eventually.of_forall fun n => ?_)
  dsimp only [Function.comp_apply]
  rw [← definition_11_2_finite r u (helper_countable_add r u h) _ _ q (disjoint_disjointed s),
    biUnion_range_succ_disjointed,l.partialSups_eq]
noncomputable abbrev IncreasingSetContinuity := @theorem_11_3

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter11
