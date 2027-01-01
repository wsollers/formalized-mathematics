import Kinsey.TopologyOfSurfaces.Chapter05.EdgeValues
import Mathlib.Algebra.Field.ZMod

/-! Coefficients on the triangles of a closed surface whose boundaries cancel along every edge.
Over two elements there is one such choice besides zero. Over a field in which `2` is not zero
there is one exactly when the triangles can be directed. -/

namespace Kinsey.TopologyOfSurfaces.Chapter05.EdgeValues
open Chapter04 Chapter04.Words Function Module
noncomputable section
open scoped Classical

variable {m n : ℕ} {T : Fin m → Corners n} {K : Type*} [Field K]

variable (T K) in
def Cancelling : Submodule K (Fin m → K) := LinearMap.ker (rim T K).transpose.mulVecLin

lemma mem_cancelling {x : Fin m → K} :
    x ∈ Cancelling T K ↔ ∀ e : Edge T, ∑ i, x i * (along (T i) e.1.1 e.1.2 : K) = 0 := by
  rw [Cancelling,LinearMap.mem_ker,funext_iff]
  refine forall_congr' fun e => ?_
  change ∑ i, (along (T i) e.1.1 e.1.2 : K) * x i = 0 ↔ _
  simp only [mul_comm]

lemma two_faces (h : ClosedSurfaceIncidence fun i => corners (T i)) (e : Edge T) :
    ∃ i j, i ≠ j ∧ ∀ k, Holds T k e.1.1 e.1.2 ↔ k = i ∨ k = j := by
  obtain ⟨t,ht⟩ := e.2.2
  have sub (k) : ({e.1.1,e.1.2} : Finset (Fin n)) ⊆ corners (T k) ↔ Holds T k e.1.1 e.1.2 := by
    simp [Finset.insert_subset_iff,Holds]
  obtain ⟨i,j,ne,eq⟩ := h.2.2.1 {e.1.1,e.1.2} (Finset.card_pair e.2.1.ne) ⟨t,(sub t).mpr ht⟩
  refine ⟨i,j,ne,fun k => (sub k).symm.trans ?_⟩
  have := Set.ext_iff.mp eq k
  simpa [edgeStar] using this

lemma shared_edge (h : ClosedSurfaceIncidence fun i => corners (T i)) {i j : Fin m}
    (adj : adjacent (fun i => corners (T i)) i j) :
    i ≠ j ∧ ∃ e : Edge T, ∀ k, Holds T k e.1.1 e.1.2 ↔ k = i ∨ k = j := by
  have two : (corners (T i) ∩ corners (T j)).card = 2 := adj
  have ne : i ≠ j := by
    rintro rfl
    have : (corners (T i)).card = 3 := h.1 i
    rw [Finset.inter_self] at two
    omega
  obtain ⟨e,hi,hj⟩ : ∃ e : Edge T, Holds T i e.1.1 e.1.2 ∧ Holds T j e.1.1 e.1.2 := by
    obtain ⟨a,b,ab,eq⟩ := Finset.card_eq_two.mp two
    have ha := Finset.mem_inter.mp (eq ▸ Finset.mem_insert_self a {b})
    have hb := Finset.mem_inter.mp (eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
    rcases lt_or_gt_of_ne ab with k | k
    · exact ⟨⟨(a,b),k,i,ha.1,hb.1⟩,⟨ha.1,hb.1⟩,ha.2,hb.2⟩
    · exact ⟨⟨(b,a),k,i,hb.1,ha.1⟩,⟨hb.1,ha.1⟩,hb.2,ha.2⟩
  refine ⟨ne,e,?_⟩
  obtain ⟨p,q,_,eq⟩ := two_faces h e
  intro k
  rw [eq k]
  have a := (eq i).mp hi
  have b := (eq j).mp hj
  grind

lemma two_terms {R : Type*} [CommRing R] {a b : Fin n} {i j : Fin m} (ne : i ≠ j)
    (only : ∀ k, Holds T k a b ↔ k = i ∨ k = j) (x : Fin m → R) :
    ∑ k, x k * (along (T k) a b : R) = x i * (along (T i) a b : R) + x j * (along (T j) a b : R) := by
  refine Finset.sum_eq_add i j ne (fun k _ hk => ?_) (fun h => absurd (Finset.mem_univ _) h)
    (fun h => absurd (Finset.mem_univ _) h)
  rw [along_off (fun h => by have := (only k).mp h; grind),Int.cast_zero,mul_zero]

lemma sign_of (up : ∀ i, Rising (T i)) {e : Edge T} {i : Fin m} (h : Holds T i e.1.1 e.1.2) :
    along (T i) e.1.1 e.1.2 = 1 ∨ along (T i) e.1.1 e.1.2 = -1 := along_on (up i) e.2.1 h.1 h.2

/-- The coefficients agree up to sign. -/
lemma passes (up : ∀ i, Rising (T i)) (h : ClosedSurfaceIncidence fun i => corners (T i))
    (link : Linked T) {x : Fin m → K} (hx : x ∈ Cancelling T K) (i j : Fin m) :
    x j = x i ∨ x j = -x i := by
  refine link (fun k => x k = x i ∨ x k = -x i) ?_ i j (Or.inl rfl)
  intro a b ha adj
  obtain ⟨ne,e,only⟩ := shared_edge h adj
  have eq := mem_cancelling.mp hx e
  rw [two_terms ne only] at eq
  rcases sign_of up ((only a).mpr (Or.inl rfl)) with p | p <;>
    rcases sign_of up ((only b).mpr (Or.inr rfl)) with q | q <;>
    rw [p,q] at eq <;> push_cast at eq <;> rcases ha with ha | ha <;> rw [ha] at eq
  · exact Or.inr (by linear_combination eq)
  · exact Or.inl (by linear_combination eq)
  · exact Or.inl (by linear_combination -eq)
  · exact Or.inr (by linear_combination -eq)
  · exact Or.inl (by linear_combination eq)
  · exact Or.inr (by linear_combination eq)
  · exact Or.inr (by linear_combination -eq)
  · exact Or.inl (by linear_combination -eq)

lemma at_most (up : ∀ i, Rising (T i)) (h : ClosedSurfaceIncidence fun i => corners (T i))
    (link : Linked T) (root : Fin m) : finrank K (Cancelling T K) ≤ 1 := by
  let c : Cancelling T K →ₗ[K] K :=
    { toFun := fun x => x.1 root, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have inj : Injective c := (injective_iff_map_eq_zero c).mpr fun x hx => by
    apply Subtype.ext; funext j
    have z : x.1 root = 0 := hx
    have := passes up h link x.2 root j
    rw [z,neg_zero,or_self] at this
    exact this
  simpa using LinearMap.finrank_le_finrank_of_injective inj

lemma exactly (up : ∀ i, Rising (T i)) (h : ClosedSurfaceIncidence fun i => corners (T i))
    (link : Linked T) (root : Fin m) {x : Fin m → K} (hx : x ∈ Cancelling T K)
    (ne : x root ≠ 0) : finrank K (Cancelling T K) = 1 := by
  refine le_antisymm (at_most up h link root) ?_
  have : Nontrivial (Cancelling T K) := ⟨⟨x,hx⟩,0,fun e => ne (congrFun (congrArg Subtype.val e) root)⟩
  exact finrank_pos

theorem mod_two (up : ∀ i, Rising (T i)) (h : ClosedSurfaceIncidence fun i => corners (T i))
    (link : Linked T) (root : Fin m) : finrank (ZMod 2) (Cancelling T (ZMod 2)) = 1 := by
  refine exactly up h link root (x := fun _ => 1) (mem_cancelling.mpr fun e => ?_) one_ne_zero
  obtain ⟨i,j,ne,only⟩ := two_faces h e
  rw [two_terms ne only]
  rcases sign_of up ((only i).mpr (Or.inl rfl)) with p | p <;>
    rcases sign_of up ((only j).mpr (Or.inr rfl)) with q | q <;> rw [p,q] <;> decide

/-- Away from characteristic two the cancelling coefficients decide the orientation. -/
theorem directed_rank (two : (2:K) ≠ 0) (up : ∀ i, Rising (T i))
    (h : ClosedSurfaceIncidence fun i => corners (T i)) (link : Linked T) (root : Fin m) :
    (Directed T → finrank K (Cancelling T K) = 1) ∧
      (¬ Directed T → finrank K (Cancelling T K) = 0) := by
  constructor
  · rintro ⟨s,unit,sum⟩
    refine exactly up h link root (x := fun i => (s i : K)) (mem_cancelling.mpr fun e => ?_) ?_
    · have := congrArg (Int.cast : ℤ → K) (sum e.1.1 e.1.2)
      push_cast at this
      exact this
    · rcases unit root with k | k <;> simp [k]
  · intro no
    by_contra pos
    have := Nat.pos_of_ne_zero pos
    have : Nontrivial (Cancelling T K) := finrank_pos_iff.mp this
    obtain ⟨⟨x,hx⟩,ne⟩ := exists_ne (0 : Cancelling T K)
    have r : x root ≠ 0 := fun z => ne (Subtype.ext (funext fun j => by
      have := passes up h link hx root j
      rw [z,neg_zero,or_self] at this
      exact this))
    have rr : x root ≠ -x root := fun e => r (by
      have : 2 * x root = 0 := by linear_combination e
      exact (mul_eq_zero.mp this).resolve_left two)
    apply no
    refine ⟨fun i => if x i = x root then 1 else -1,fun i => by beta_reduce; split <;> simp,?_⟩
    intro a b
    by_cases ab : a < b ∧ ∃ i, Holds T i a b
    · obtain ⟨i,j,ne,only⟩ := two_faces h ⟨(a,b),ab⟩
      have eq := mem_cancelling.mp hx ⟨(a,b),ab⟩
      rw [two_terms ne only] at eq
      have t := two_terms (R := ℤ) ne only (fun i => if x i = x root then 1 else -1)
      simp only [Int.cast_id] at t
      refine t.trans ?_
      have rn := Ne.symm rr
      rcases sign_of (e := ⟨(a,b),ab⟩) up ((only i).mpr (Or.inl rfl)) with p | p <;>
        rcases sign_of (e := ⟨(a,b),ab⟩) up ((only j).mpr (Or.inr rfl)) with q | q <;>
        rcases passes up h link hx root i with c | c <;>
        rcases passes up h link hx root j with d | d <;>
        dsimp only at p q eq ⊢ <;> rw [p,q,c,d] at eq ⊢ <;> push_cast at eq <;>
        simp only [if_true,if_neg rn] <;> norm_num <;>
        first | exact rr (by linear_combination eq) | exact rr (by linear_combination -eq)
    · refine Finset.sum_eq_zero fun i _ => ?_
      by_cases lt : a < b
      · rw [along_off (fun k => ab ⟨lt,i,k⟩),mul_zero]
      · rw [along_down (up i) lt,mul_zero]

end
end Kinsey.TopologyOfSurfaces.Chapter05.EdgeValues
