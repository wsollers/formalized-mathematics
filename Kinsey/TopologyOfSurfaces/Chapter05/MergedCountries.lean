import Kinsey.TopologyOfSurfaces.Chapter05.MapColors

/-! Two countries with a common border can be made into one by erasing that border. The result is a
map on the same surface with fewer borders, and no other neighbors are lost. -/

namespace Kinsey.TopologyOfSurfaces.Chapter05.Seven
open Topology Function Chapter04 Chapter04.Words Finset
open scoped Classical
noncomputable section

/-- Countries that have a border in common. -/
def touch (W : List Word) : SimpleGraph (Fin W.length) where
  Adj i j := i ≠ j ∧ ∃ a, 0 < tally a (W.get i) ∧ 0 < tally a (W.get j)
  symm := ⟨fun _ _ ⟨h,a,b,c⟩ => ⟨h.symm,a,c,b⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Every country has a side, and every border belongs to two sides. -/
structure Sealed (W : List Word) : Prop where
  ne : ∀ w ∈ W, w ≠ []
  two : ∀ a, tally a W.flatten = 0 ∨ tally a W.flatten = 2

lemma total {M : Type*} [AddCommMonoid M] (f : Word → M) (W : List Word) :
    (W.map f).sum = ∑ k : Fin W.length, f (W.get k) := by
  have : W.map f = List.ofFn fun k => f (W.get k) := by
    conv_lhs => rw [← List.ofFn_get W,List.map_ofFn]
    rfl
  rw [this,List.sum_ofFn]

lemma tally_total (a : ℕ) (W : List Word) : tally a W.flatten = ∑ k : Fin W.length, tally a (W.get k) := by
  rw [tally_flatten,total]

lemma length_of_tally {u v : Word} (h : ∀ c, tally c u = tally c v) : u.length = v.length := by
  have := (List.perm_iff_count.mpr h).length_eq
  rwa [List.length_map,List.length_map] at this

/-- List two chosen polygons first. -/
lemma front (W : List Word) {i j : Fin W.length} (n : i ≠ j) :
    ∃ (S : List Word) (e : Fin W.length ≃ Fin (W.get i :: W.get j :: S).length),
      e i = ⟨0,by simp⟩ ∧ e j = ⟨1,by simp⟩ ∧ ∀ k, (W.get i :: W.get j :: S).get (e k) = W.get k := by
  obtain ⟨m,hm⟩ : ∃ m, W.length = m+2 := ⟨W.length-2,by
    have := i.isLt; have := j.isLt; have := Fin.val_ne_of_ne n; omega⟩
  let e0 : Fin W.length ≃ Fin (m+2) := finCongr hm
  let e1 := e0.trans (Equiv.swap (e0 i) 0)
  have h1 : e1 i = 0 := Equiv.swap_apply_left _ _
  have h1j : e1 j ≠ 0 := fun h => n (e1.injective (h1.trans h.symm))
  let e2 := e1.trans (Equiv.swap (e1 j) 1)
  have h2 : e2 i = 0 := by
    change Equiv.swap (e1 j) 1 (e1 i) = 0
    rw [h1]
    exact Equiv.swap_apply_of_ne_of_ne h1j.symm (by simp [Fin.ext_iff])
  have h2j : e2 j = 1 := Equiv.swap_apply_left _ _
  let S := List.ofFn fun k : Fin m => W.get (e2.symm k.succ.succ)
  have lS : (W.get i :: W.get j :: S).length = m+2 := by simp [S]
  have v0 : (e2 i).val = 0 := by rw [h2]; rfl
  have v1 : (e2 j).val = 1 := by rw [h2j]; rfl
  refine ⟨S,e2.trans (finCongr lS.symm),Fin.ext v0,Fin.ext v1,fun k => ?_⟩
  obtain ⟨t,rfl⟩ := e2.symm.surjective k
  rw [Equiv.trans_apply,Equiv.apply_symm_apply]
  refine Fin.cases ?_ (fun t => Fin.cases ?_ (fun t => ?_) t) t
  · rw [← h2,Equiv.symm_apply_apply]; rw [h2]; rfl
  · have : (Fin.succ 0 : Fin (m+2)) = e2 j := h2j.symm
    rw [this,Equiv.symm_apply_apply,h2j]; rfl
  · change S.get ⟨t.val,_⟩ = _
    simp [S]

lemma moved {W V : List Word} (e : Fin W.length ≃ Fin V.length) (h : ∀ k, V.get (e k) = W.get k) :
    Same W V ∧ ∀ {M : Type} [AddCommMonoid M] (f : Word → M), (W.map f).sum = (V.map f).sum := by
  refine ⟨same_pairing e fun x y => by simp only [pairing,h],fun f => ?_⟩
  rw [total,total]
  exact Fintype.sum_equiv e _ _ fun k => by rw [h]

/-- Erase a common border of two different countries. -/
theorem merge_two {W : List Word} (h : Sealed W) (hn : 3 ≤ W.length) [PreconnectedSpace (Pasted W)]
    {i j : Fin W.length} (t : (touch W).Adj i j) :
    ∃ V, Same W V ∧ Sealed V ∧ V.flatten.length < W.flatten.length ∧ V.length + 1 = W.length ∧
      ∃ φ : Fin W.length → Fin V.length, φ i = φ j ∧
        (∀ k l, φ k = φ l → k = l ∨ (k = i ∧ l = j) ∨ k = j ∧ l = i) ∧
        ∀ k l, (touch W).Adj k l → φ k ≠ φ l → (touch V).Adj (φ k) (φ l) := by
  obtain ⟨n,a,ai,aj⟩ := t
  obtain ⟨S,e,ei,ej,he⟩ := front W n
  obtain ⟨m1,m2⟩ := moved e he
  obtain ⟨Q,sQ,tQ,_⟩ := bring ai true
  obtain ⟨P,sP,tP,_⟩ := bring aj false
  have tot (c) : tally c W.flatten = tally c (W.get i) + (tally c (W.get j) + tally c S.flatten) := by
    rw [tally_flatten,m2,← tally_flatten,flatten_cons,flatten_cons]
  have q (c) := tQ c
  have p (c) := tP c
  simp only [tally_append,tally_cons,tally_nil] at q p
  have ta := tot a
  have tw := h.two a
  have qa := q a
  have pa := p a
  simp only [if_true] at qa pa
  have aQ : Free a Q := free_tally.mpr (by omega)
  have aP : Free a P := free_tally.mpr (by omega)
  have a0 : tally a S.flatten = 0 := by omega
  obtain ⟨V,nV,sV,hV⟩ := join_pair aQ aP (free_flatten a0)
  have lS : W.length = S.length+2 := by simpa using Fintype.card_congr e
  have some_ : Q ≠ [] ∨ P ≠ [] := by
    by_contra no
    push Not at no
    have oi (c) (hc : 0 < tally c (W.get i)) : c = a := by
      have := q c; rw [no.1,tally_nil] at this; split_ifs at this <;> first | (symm; assumption) | omega
    have oj (c) (hc : 0 < tally c (W.get j)) : c = a := by
      have := p c; rw [no.2,tally_nil] at this; split_ifs at this <;> first | (symm; assumption) | omega
    have inside (f : Slice W) : 0 < tally (Countries.lab W f) (W.get f.1) := by
      rw [← tally_places,card_pos]
      exact ⟨f.2,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
    have only (k) (hk : 0 < tally a (W.get k)) : k = i ∨ k = j := by
      by_contra no
      push Not at no
      have : tally a (W.get i) + tally a (W.get j) + tally a (W.get k) ≤ tally a W.flatten := by
        rw [tally_total]
        calc _ = ∑ x ∈ ({i,j,k} : Finset _), tally a (W.get x) := by
              rw [sum_insert (by simp [n,no.1.symm]),sum_pair no.2.symm,add_assoc]
          _ ≤ _ := sum_le_sum_of_subset (subset_univ _)
      omega
    have key (f g : Slice W) (e : Countries.lab W f = Countries.lab W g) (r : f.1 = i ∨ f.1 = j) :
        g.1 = i ∨ g.1 = j := by
      have hf := inside f
      have hg := inside g
      have ea : Countries.lab W f = a := by
        rcases r with r | r
        · exact oi _ (r ▸ hf)
        · exact oj _ (r ▸ hf)
      exact only _ (by rwa [← e,ea] at hg)
    have all := Countries.spread W (fun k => k = i ∨ k = j) (fun f g e => ⟨key f g e,key g f e.symm⟩) i
    have sub : (univ : Finset (Fin W.length)) ⊆ {i,j} := fun k _ => by simpa using (all k).mp (.inl rfl)
    have := (card_le_card sub).trans card_le_two
    rw [card_univ,Fintype.card_fin] at this
    omega
  obtain rfl : V = Q ++ P := by
    rcases hV with h | ⟨h1,h2,_⟩
    · exact h
    · exact (some_.elim (· h1) (· h2)).elim
  have word (k : Fin S.length) : S.get k = W.get (e.symm ⟨k.val+2,by simp⟩) := by
    rw [← he,e.apply_symm_apply]; rfl
  let φ (k : Fin W.length) : Fin ((Q ++ P) :: S).length := ⟨(e k).val - 1,by
    have := (e k).isLt; simp only [List.length_cons] at *; omega⟩
  have φv (k) : (φ k).val = (e k).val - 1 := rfl
  have vi : (e i).val = 0 := congrArg Fin.val ei
  have vj : (e j).val = 1 := congrArg Fin.val ej
  have e0 {k} (hk : (e k).val = 0) : k = i := e.injective (Fin.ext (hk.trans vi.symm))
  have e1 {k} (hk : (e k).val = 1) : k = j := e.injective (Fin.ext (hk.trans vj.symm))
  have at0 {k} (hk : k = i ∨ k = j) : ((Q ++ P) :: S).get (φ k) = Q ++ P := by
    have : φ k = ⟨0,by simp⟩ := Fin.ext (by rw [φv]; rcases hk with rfl | rfl <;> omega)
    rw [this]; rfl
  have at1 {k} (hk : ¬ (k = i ∨ k = j)) : ((Q ++ P) :: S).get (φ k) = W.get k := by
    push Not at hk
    have h2 : 2 ≤ (e k).val := by
      by_contra no
      rcases (show (e k).val = 0 ∨ (e k).val = 1 by omega) with h | h
      · exact hk.1 (e0 h)
      · exact hk.2 (e1 h)
    rw [← he k]
    have b := (e k).isLt
    simp only [List.length_cons] at b
    have l : φ k = ⟨((e k).val-2)+1,by simp only [List.length_cons]; omega⟩ := Fin.ext (by rw [φv]; simp only; omega)
    have r : e k = ⟨((e k).val-2)+1+1,by simp only [List.length_cons]; omega⟩ := Fin.ext (by simp only; omega)
    exact (congrArg _ l).trans (congrArg (W.get i :: W.get j :: S).get r.symm)
  have keep {c k} (hc : c ≠ a) (hk : 0 < tally c (W.get k)) : 0 < tally c (((Q ++ P) :: S).get (φ k)) := by
    by_cases r : k = i ∨ k = j
    · rw [at0 r,tally_append]
      have := q c; have := p c
      rw [if_neg hc.symm] at *
      rcases r with rfl | rfl <;> omega
    · rwa [at1 r]
  refine ⟨(Q ++ P) :: S,?_,⟨?_,fun c => ?_⟩,?_,by simp [lS],φ,?_,fun k l kl => ?_,fun k l kl nn => ?_⟩
  · exact m1.trans ((sQ _).trans ((shuffle (List.Perm.swap _ _ _)).trans
      ((sP _).trans ((shuffle (List.Perm.swap _ _ _)).trans sV))))
  · intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact nV
    · obtain ⟨k,rfl⟩ := List.get_of_mem hw
      rw [word]
      exact h.ne _ (List.get_mem _ _)
  · have tc := h.two c
    have := q c; have := p c
    rw [tot] at tc
    rw [flatten_cons,tally_append]
    by_cases ca : a = c
    · subst ca
      rw [free_tally.mp aQ,free_tally.mp aP,a0]; exact .inl rfl
    · rw [if_neg ca] at *
      omega
  · have l1 := m2 List.length
    have lQ : (Q.length + 1) = (W.get i).length := by rw [← length_of_tally tQ]; simp
    have lP : (P.length + 1) = (W.get j).length := by rw [← length_of_tally tP]; simp
    rw [List.length_flatten,List.length_flatten,l1]
    simp only [List.map_cons,List.sum_cons,List.length_append]
    omega
  · exact Fin.ext (by rw [φv,φv]; omega)
  · have v := congrArg Fin.val kl
    rw [φv,φv] at v
    by_cases c : (e k).val = (e l).val
    · exact .inl (e.injective (Fin.ext c))
    · rcases (show ((e k).val = 0 ∧ (e l).val = 1) ∨ ((e k).val = 1 ∧ (e l).val = 0) by omega) with ⟨a,b⟩ | ⟨a,b⟩
      · exact .inr (.inl ⟨e0 a,e1 b⟩)
      · exact .inr (.inr ⟨e1 a,e0 b⟩)
  · obtain ⟨n',c,ck,cl⟩ := kl
    refine ⟨nn,c,?_⟩
    have ca : c ≠ a := by
      rintro rfl
      have : ∀ x, 0 < tally c (W.get x) → x = i ∨ x = j := fun x hx => by
        by_contra no
        rw [← at1 no] at hx
        have hh : φ x = ⟨((e x).val-2)+1,by
            have := (e x).isLt; simp only [List.length_cons] at *; omega⟩ := Fin.ext (by
          rw [φv]; push Not at no
          have : (e x).val ≠ 0 := fun h => no.1 (e0 h)
          have : (e x).val ≠ 1 := fun h => no.2 (e1 h)
          simp only; omega)
        rw [hh] at hx
        have f := free_tally.mp (free_flatten a0 _ (List.get_mem S ⟨(e x).val-2,by
          have := (e x).isLt; simp only [List.length_cons] at this
          have : (e x).val ≠ 0 := fun h => no (.inl (e0 h))
          have : (e x).val ≠ 1 := fun h => no (.inr (e1 h))
          omega⟩))
        change 0 < tally c (S.get _) at hx
        omega
      refine nn (Fin.ext ?_)
      rw [φv,φv]
      rcases this k ck with rfl | rfl <;> rcases this l cl with rfl | rfl <;> omega
    exact ⟨keep ca ck,keep ca cl⟩

end
end Kinsey.TopologyOfSurfaces.Chapter05.Seven
