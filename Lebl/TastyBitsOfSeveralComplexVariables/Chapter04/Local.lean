import Lebl.TastyBitsOfSeveralComplexVariables.Chapter04.OneForms

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter04
open Chapter01 Set Function Filter Metric Complex
open scoped ContDiff Topology
variable {n q : ℕ} {a : Space n} {s r : Radius n} {U V : Set (Space n)}

lemma inside_box (a : Space n) (h : ∀ i, s.val i < r.val i) :
    closure (definition_1_1_1 a s) ⊆ definition_1_1_1 a r := by
  rw [closed_box]
  exact fun _ hx i => closedBall_subset_ball (h i) (hx i)

lemma middle_box (h : ∀ i, s.val i < r.val i) :
    ∃ t : Radius n, (∀ i, s.val i < t.val i) ∧ (∀ i, t.val i < r.val i) := by
  choose t l u using fun i => exists_between (h i)
  exact ⟨⟨t,fun i => (s.property i).trans (l i)⟩,l,u⟩

lemma graded_restrict {c : Column n} (d : degree U q c) (h : V ⊆ U) : degree V q c :=
  ⟨fun S => (d.1 S).mono h,fun S t => (d.2 S t).mono h⟩

lemma cycle_restrict {c : Column n} (d : Cycle U q c) (h : V ⊆ U) : Cycle V q c :=
  ⟨graded_restrict d.1 h,fun S => (d.2 S).mono h⟩

lemma db_sub {c d : Column n} (o : IsOpen U) (hc : degree U q c) (hd : degree U q d)
    (S) {x} (hx : x ∈ U) : db (c-d) S x = db c S x - db d S x := by
  unfold db p138_l30
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  change signAt S i * B i (fun z => c (S.erase i) z - d (S.erase i) z) x = _
  rw [bar_sub (der_at o hc hx _) (der_at o hd hx _),mul_sub]

lemma graded_sub {c d : Column n} (h : degree U q c) (k : degree U q d) :
    degree U q (c-d) :=
  ⟨fun S => (h.1 S).sub (k.1 S),fun S t x hx => by simp [h.2 S t hx,k.2 S t hx]⟩

lemma cutoff_product {f φ : Space n → ℂ} (o : IsOpen U) (d : ContDiffOn ℝ ∞ f U)
    (e : ContDiff ℝ ∞ φ) (h : tsupport φ ⊆ U) :
    ContDiff ℝ ∞ (fun z => φ z * f z) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases m : x ∈ U
  · exact e.contDiffAt.mul (d.contDiffAt (o.mem_nhds m))
  apply (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq
  filter_upwards [notMem_tsupport_iff_eventuallyEq.mp (show x ∉ tsupport φ from
    fun p => m (h p))] with y hy
  simp [hy]

-- The outer cutoff gives compact support in the parameter directions too.
-- In a cylinder over the smaller box only the one-variable cutoff varies.
theorem p143_l19 (a : Space n) (h : ∀ i, s.val i < r.val i) (i : Fin n)
    {f : Space n → ℂ} (d : ContDiffOn ℝ ∞ f (definition_1_1_1 a r)) :
    ∃ v : Space n → ℂ, ContDiff ℝ ∞ v ∧ EqOn (B i v) f (definition_1_1_1 a s) ∧
      ∀ j, j ≠ i → EqOn (B j f) 0 (definition_1_1_1 a r) →
        EqOn (B j v) 0 (definition_1_1_1 a s) := by
  obtain ⟨t,l,u⟩ := middle_box h
  let b : ContDiffBump (a i) := ⟨s.val i,t.val i,s.property i,l i⟩
  obtain ⟨φ,e,k,p,m⟩ := exercise_4_3_1 (box_open a r) (compact_box a t) (inside_box a u)
  let χ (x : Space n) : ℂ := b (x i)
  let g (x : Space n) := χ x * (φ x * f x)
  have dc : ContDiff ℝ ∞ χ := ofRealCLM.contDiff.comp (b.contDiff.comp (show ContDiff ℝ ∞ (fun x : Space n => x i) by fun_prop))
  have dg : ContDiff ℝ ∞ g := dc.mul (cutoff_product (box_open a r) d e p)
  have kg : HasCompactSupport g := (k.mul_right (f' := f)).mul_left
  have D : ContDiff ℝ 1 g := dg.of_le (by simp)
  have E (j) (x) : B j (potential (axis i) g) x = potential (axis i) (B j g) x :=
    exercise_4_2_2 (axis_norm i) D kg _ _ _
  refine ⟨_,p133_l16_smooth (axis_norm i) dg kg,fun x hx => ?_,fun j ne z x hx => ?_⟩
  · erw [E,p133_l63 (axis_norm i) D kg x]
    have ex : φ x = 1 := (m x (inside_box a l (subset_closure hx) |> subset_closure)).eq_of_nhds
    have bx : b (x i) = 1 := b.one_of_mem_closedBall (ball_subset_closedBall (hx i))
    simp [g,χ,ex,bx]
  rw [E,p133_l16]
  have zero (w : ℂ) : B j g (update x i w) = 0 := by
    let y := update x i w
    by_cases hw : w ∈ closedBall (a i) (t.val i)
    · have hy : y ∈ closure (definition_1_1_1 a t) :=
        change_coord (subset_closure (inside_box a l (subset_closure hx))) hw
      have q := inside_box a u hy
      have eq : g =ᶠ[𝓝 y] fun p => χ p * f p := by
        filter_upwards [m y hy] with p hp
        simp [g,hp]
      have dz := dc.differentiable (by simp) y
      have c : B j χ y = 0 := by
        have hs : slice χ y j = fun _ => χ y := by
          funext v; simp [slice,χ,update_of_ne ne.symm]
        have dh := slice_diff dz j
        rw [hs,fderiv_const_apply] at dh
        have h₀ (v) : fderiv ℝ χ y (axis j v) = 0 := DFunLike.congr_fun dh.symm v
        simp [B,p132_l37,barred,h₀]
      rw [bar_local eq,bar_mul dz ((d.contDiffAt ((box_open a r).mem_nhds q)).differentiableAt
        (by simp)),c,z q]
      simp
    have no : g =ᶠ[𝓝 y] 0 := by
      have ny : y i ∈ (closedBall (a i) (t.val i))ᶜ := by simpa [y] using hw
      filter_upwards [(continuous_apply i).continuousAt.preimage_mem_nhds
        (isClosed_closedBall.isOpen_compl.mem_nhds ny)] with p hp
      have a₁ : b (p i) = 0 :=
        b.zero_of_le_dist (le_of_not_ge (mt mem_closedBall.mpr hp))
      simp [g,χ,a₁]
    rw [bar_local no]
    simp [B,p132_l37,barred]
  simp [zero]
abbrev SolveOneDirectionPreservingParameters := @p143_l19

def usesOnly (U : Set (Space n)) (J : Block n) (c : Column n) :=
  ∀ S, ¬ S ⊆ J → EqOn (c S) 0 U

theorem p143_l25 (h : ∀ i, s.val i < r.val i) {c : Column n}
    (d : Cycle (definition_1_1_1 a r) (q+1) c)
    {J : Block n} {i : Fin n} (hi : i ∉ J) (t : usesOnly (definition_1_1_1 a r) (insert i J) c) :
    ∃ b, degree (definition_1_1_1 a s) q b ∧
      Cycle (definition_1_1_1 a s) (q+1) (c-db b) ∧ usesOnly (definition_1_1_1 a s) J (c-db b) := by
  classical
  choose v dv eq reg using fun T : Block n => p143_l19 a h i (d.1.1 (insert i T))
  let b : Column n := fun T => if T.card = q ∧ T ⊆ J then
      fun x => signAt (insert i T) i * v T x else 0
  have db₁ : degree (definition_1_1_1 a s) q b := by
    refine ⟨fun T => ?_,fun T a => by simp [b,a,EqOn]⟩
    unfold b; split
    · exact (contDiff_const.mul (dv T)).contDiffOn
    exact contDiffOn_const
  have sub := subset_closure.trans (inside_box a h)
  have o := box_open a s
  have cd := graded_restrict d.1 sub
  have bd := p138_l40 o db₁
  have rd := graded_sub cd bd
  refine ⟨b,db₁,⟨rd,fun S x hx => ?_⟩,fun S no x hx => ?_⟩
  · rw [db_sub o cd bd S hx,d.2 S (sub hx),exercise_4_4_2 o db₁.1 S hx]; simp
  by_cases size : S.card = q+1
  case neg => exact rd.2 S size hx
  have vanish (T : Block n) (e : ¬ T ⊆ J) (j) : B j (b T) x = 0 := by
    simp [b,e,B,p132_l37,barred]
  change c S x - (∑ j ∈ S, signAt S j * B j (b (S.erase j)) x) = 0
  by_cases small : S ⊆ insert i J
  · have mi : i ∈ S := by
      by_contra a
      exact no fun j hj => (Finset.mem_insert.mp (small hj)).resolve_left fun e => a (e ▸ hj)
    have sub' : S.erase i ⊆ J := fun j hj =>
      (Finset.mem_insert.mp (small (Finset.mem_erase.mp hj).2)).resolve_left
        (Finset.mem_erase.mp hj).1
    rw [Finset.sum_eq_single_of_mem i mi]
    · have len : (S.erase i).card = q := by rw [Finset.card_erase_of_mem mi,size]; simp
      simp only [b,if_pos (And.intro len sub'),Finset.insert_erase mi]
      rw [bar_smul ((dv _).differentiable (by simp) x),eq _ hx,Finset.insert_erase mi,
        ← mul_assoc,← sq]
      have g : signAt S i ^ 2 = 1 := by unfold signAt; rw [← pow_mul,mul_comm,pow_mul]; simp
      rw [g,one_mul,sub_self]
    intro j _ ne
    rw [vanish _ (fun p => hi (p (Finset.mem_erase.mpr ⟨ne.symm,mi⟩))),mul_zero]
  rw [t S small (sub hx),Finset.sum_eq_zero,sub_zero,Pi.zero_apply]
  intro j hj
  by_cases e : S.erase j ⊆ J
  case neg => rw [vanish _ e,mul_zero]
  have out : j ∉ insert i J := by
    intro m
    apply small
    intro k hk
    by_cases p : k = j
    · exact p.symm ▸ m
    exact Finset.mem_insert_of_mem (e (Finset.mem_erase.mpr ⟨p,hk⟩))
  have len : (S.erase j).card = q := by rw [Finset.card_erase_of_mem hj,size]; simp
  have hz := exercise_4_4_14 (box_open a r) d j (fun S hj => t S fun e => out (e hj))
    (insert i (S.erase j))
  simp only [b,if_pos (And.intro len e)]
  rw [bar_smul ((dv _).differentiable (by simp) x),reg _ j
    (fun h => out (by simp [h])) hz hx,Pi.zero_apply,mul_zero,mul_zero]
abbrev EraseOneBarredIndex := @p143_l25

theorem lemma_4_4_7 (h : ∀ i, s.val i < r.val i) {c : Column n}
    (d : Cycle (definition_1_1_1 a r) (q+1) c) : Boundary (definition_1_1_1 a s) (q+1) c := by
  suffices H : ∀ J, usesOnly (definition_1_1_1 a r) J c →
      Boundary (definition_1_1_1 a s) (q+1) c from
    H Finset.univ (fun S no => (no (Finset.subset_univ _)).elim)
  intro J
  induction J using Finset.induction_on generalizing c r with
  | empty =>
    intro t
    refine ⟨0,grade_zero,fun S x hx => ?_⟩
    have y := inside_box a h (subset_closure hx)
    rw [db_zero]
    by_cases e : S ⊆ ∅
    · obtain rfl := Finset.subset_empty.mp e
      exact (d.1.2 _ (by simp) y).symm
    exact (t _ e y).symm
  | @insert i J hi ih =>
    intro t
    obtain ⟨u,l,m⟩ := middle_box h
    obtain ⟨b,k,e,no⟩ := p143_l25 m d hi t
    obtain ⟨v,j,z⟩ := ih l e no
    have g := graded_restrict k (subset_closure.trans (inside_box a l))
    refine ⟨b+v,grade_add g j,fun S x hx => ?_⟩
    rw [db_add (box_open _ _) g j S hx,z S hx]
    simp
abbrev DolbeaultGrothendieck := @lemma_4_4_7

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter04
