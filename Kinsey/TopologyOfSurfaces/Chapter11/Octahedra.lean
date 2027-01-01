import Kinsey.TopologyOfSurfaces.Chapter08.Carriers

/-! The boundary chain of the cross-polytope. Vertices come in opposite pairs,
one pair for each axis, and a top face takes one vertex from every pair. The
cycles carried by the top faces are the multiples of a single signed sum, and
exchanging one opposite pair changes its sign. -/

namespace Kinsey.TopologyOfSurfaces.Chapter11.Octahedra
open Chapter06 Chapter07 Chapter08
noncomputable section

variable {V ι : Type}

section Words

lemma scale_add (r : ℤ) (x y : Alternating V) : r • (x+y) = r • x + r • y := smul_add r x y
lemma scale_sub (r : ℤ) (x y : Alternating V) : r • (x-y) = r • x - r • y := smul_sub r x y
lemma scale_zero (r : ℤ) : r • (0 : Alternating V) = 0 := smul_zero r

def Clean (p : V → Prop) : Submodule ℤ (Alternating V) :=
  Submodule.span ℤ {z | ∃ t : List V, (∀ v ∈ t, ¬p v) ∧ z = word t}

lemma clean_diff {p : V → Prop} {z : Alternating V} (h : z ∈ Clean p) :
    diff V z ∈ Clean p := by
  have sub : Clean p ≤ (Clean p).comap (diff V) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨t,ht,rfl⟩
    exact onOmissions (N := Clean p) t LinearMap.id fun u _ hu =>
      Submodule.subset_span ⟨u,fun v hv => ht v (hu hv),rfl⟩
  exact sub h

open Classical in
def without (p : V → Prop) : Op V V :=
  varying fun s => if ∃ v ∈ s, p v then 0 else LinearMap.id

open Classical in
lemma without_word (p : V → Prop) (t : List V) :
    without p (word t) = if ∃ v ∈ t, p v then 0 else word t := by
  rw [without,varyingWord]
  by_cases h : ∃ v ∈ t, p v
  · rw [if_pos h,if_pos (show ∃ v ∈ letters t, p v from h)]
    rfl
  · rw [if_neg h,if_neg (show ¬∃ v ∈ letters t, p v from h)]
    rfl

lemma without_clean {p : V → Prop} {z : Alternating V} (h : z ∈ Clean p) :
    without p z = z := by
  have sub : Clean p ≤ LinearMap.eqLocus (without p) LinearMap.id := by
    apply Submodule.span_le.mpr
    rintro _ ⟨t,ht,rfl⟩
    change without p (word t) = word t
    rw [without_word,if_neg]
    rintro ⟨v,hv,hp⟩
    exact ht v hv hp
  exact sub h

lemma without_hit {p : V → Prop} {v : V} (h : p v) (z : Alternating V) :
    without p (cone v z) = 0 := by
  have e : (without p).comp (cone v) = 0 := by
    apply alternating_ext
    intro t
    rw [LinearMap.comp_apply,coneWord,without_word,if_pos ⟨v,List.mem_cons_self,h⟩]
    rfl
  exact LinearMap.congr_fun e z

lemma without_miss {p : V → Prop} {v : V} (h : ¬p v) (z : Alternating V) :
    without p (cone v z) = cone v (without p z) := by
  have e : (without p).comp (cone v) = (cone v).comp (without p) := by
    apply alternating_ext
    intro t
    rw [LinearMap.comp_apply,LinearMap.comp_apply,coneWord,without_word,without_word]
    by_cases ht : ∃ u ∈ t, p u
    · obtain ⟨u,hu,hp⟩ := ht
      rw [if_pos ⟨u,List.mem_cons_of_mem _ hu,hp⟩,if_pos ⟨u,hu,hp⟩,map_zero]
    · rw [if_neg ht,if_neg,coneWord]
      rintro ⟨u,hu,hp⟩
      rcases List.mem_cons.mp hu with rfl | hu
      · exact h hp
      · exact ht ⟨u,hu,hp⟩
  exact LinearMap.congr_fun e z

lemma push_cone (f : V → V) (v : V) (z : Alternating V) :
    push f (cone v z) = cone (f v) (push f z) := by
  have e : (push f).comp (cone v) = (cone (f v)).comp (push f) := by
    apply alternating_ext
    intro t
    simp only [LinearMap.comp_apply,coneWord,pushWord,List.map_cons]
  exact LinearMap.congr_fun e z

lemma cone_cancel {v : V} {z : Alternating V}
    (hz : diff V z = 0) (h : cone v z = 0) : z = 0 := by
  have e := coneDiff v z
  rwa [h,map_zero,hz,map_zero,sub_zero,eq_comm] at e

lemma word_perm {s t : List V} (h : s.Perm t) : word s = word t ∨ word s = -word t := by
  induction h with
  | nil => exact .inl rfl
  | cons v _ ih =>
    rw [← coneWord,← coneWord]
    rcases ih with e | e
    · exact .inl (congrArg _ e)
    · exact .inr (by rw [e,map_neg])
  | swap v w t =>
    right
    apply eq_neg_of_add_eq_zero_left
    unfold word
    rw [← map_add]
    exact (Submodule.Quotient.mk_eq_zero _).mpr (Rel.flip w v t)
  | trans _ _ a b =>
    rcases a with a | a <;> rcases b with b | b <;> rw [a,b] <;> simp

/-- The coefficient of the empty word. -/
def blank : Alternating V →ₗ[ℤ] ℤ :=
  (signs V).liftQ (definition_6_7 fun t => if t = [] then 1 else 0) (by
    intro c h
    change Rel V c at h
    rw [LinearMap.mem_ker]
    induction h with
    | zero => exact map_zero _
    | plus _ _ a b => rw [map_add,a,b,add_zero]
    | scale a _ ih => rw [map_smul,ih,smul_zero]
    | @head v x _ _ =>
      have e : (definition_6_7 fun t : List V => if t = [] then (1 : ℤ) else 0).comp
          (prepend v) = 0 := by
        apply cells_ext
        intro t
        simp [prepend]
      exact LinearMap.congr_fun e x
    | repeated v t => simp
    | flip v w t => simp)

lemma blank_word : blank (word ([] : List V)) = 1 := by
  change definition_6_7 (fun t : List V => if t = [] then (1 : ℤ) else 0) (atom []) = 1
  simp

end Words

def faces (l : List ι) : Submodule ℤ (Alternating (ι × Bool)) :=
  Submodule.span ℤ {z | ∃ s : ι → Bool, z = word (l.map fun i => (i,s i))}

def shell : List ι → Alternating (ι × Bool)
  | [] => word []
  | i::l => cone (i,true) (shell l) - cone (i,false) (shell l)

lemma faces_cons {i : ι} {l : List ι} {z : Alternating (ι × Bool)} (h : z ∈ faces (i::l)) :
    ∃ a ∈ faces l, ∃ b ∈ faces l, z = cone (i,true) a + cone (i,false) b := by
  induction h using Submodule.span_induction with
  | mem z h =>
    obtain ⟨s,rfl⟩ := h
    have m : word (l.map fun i => (i,s i)) ∈ faces l := Submodule.subset_span ⟨s,rfl⟩
    rw [List.map_cons,← coneWord]
    cases s i with
    | false => exact ⟨0,zero_mem _,_,m,by simp⟩
    | true => exact ⟨_,m,0,zero_mem _,by simp⟩
  | zero => exact ⟨0,zero_mem _,0,zero_mem _,by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a,ha,b,hb,rfl⟩ := hx
    obtain ⟨c,hc,d,hd,rfl⟩ := hy
    exact ⟨a+c,add_mem ha hc,b+d,add_mem hb hd,by simp only [map_add]; abel⟩
  | smul r x _ hx =>
    obtain ⟨a,ha,b,hb,rfl⟩ := hx
    exact ⟨r•a,Submodule.smul_mem _ r ha,r•b,Submodule.smul_mem _ r hb,
      by rw [map_smul,map_smul,scale_add]⟩

lemma faces_clean {l : List ι} {p : ι × Bool → Prop} (h : ∀ i ∈ l, ∀ b, ¬p (i,b)) :
    faces l ≤ Clean p := by
  apply Submodule.span_le.mpr
  rintro _ ⟨s,rfl⟩
  refine Submodule.subset_span ⟨_,?_,rfl⟩
  intro v hv
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hv
  exact h i hi _

lemma cone_faces [DecidableEq ι] {i : ι} {l : List ι} (hi : i ∉ l) (b : Bool)
    {z : Alternating (ι × Bool)} (h : z ∈ faces l) : cone (i,b) z ∈ faces (i::l) := by
  have sub : faces l ≤ (faces (i::l)).comap (cone (i,b)) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨s,rfl⟩
    refine Submodule.subset_span ⟨Function.update s i b,?_⟩
    rw [coneWord,List.map_cons,Function.update_self]
    congr 2
    apply List.map_congr_left
    intro j hj
    rw [Function.update_of_ne]
    rintro rfl
    exact hi hj
  exact sub h

lemma shell_faces [DecidableEq ι] : ∀ {l : List ι}, l.Nodup → shell l ∈ faces l
  | [], _ => Submodule.subset_span ⟨fun _ => true,rfl⟩
  | i::l, h => by
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp h
    exact sub_mem (cone_faces hi true (shell_faces hl)) (cone_faces hi false (shell_faces hl))

lemma shell_cycle : ∀ l : List ι, diff (ι × Bool) (shell l) = 0
  | [] => by
    change (signs _).mkQ (deletion _ (atom [])) = 0
    simp [deletion,omissions]
  | i::l => by
    rw [shell,map_sub,coneDiff,coneDiff,shell_cycle l,map_zero,map_zero,sub_self]

lemma keep {i : ι} {z : Alternating (ι × Bool)}
    (h : z ∈ Clean fun v => v.1 = i) (r : ℤ)
    (e : r • cone (i,true) z + cone (i,false) (-r • z) = 0) : r • cone (i,true) z = 0 := by
  have sub : (Clean fun v : ι × Bool => v.1 = i) ≤ Clean fun v => v = (i,false) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨t,ht,rfl⟩
    exact Submodule.subset_span ⟨t,fun v hv he => ht v hv (by rw [he]),rfl⟩
  have k := congrArg (without fun v => v = (i,false)) e
  rw [map_add,map_zero,without_hit (p := fun v => v = (i,false)) (v := (i,false)) rfl,add_zero,map_smul,
    without_miss (by simp),without_clean (sub h)] at k
  exact k

theorem shell_unique : ∀ {l : List ι}, l.Nodup → ∀ {z}, z ∈ faces l →
    diff (ι × Bool) z = 0 → ∃ c : ℤ, z = c • shell l
  | [], _, z, h, _ => by
    have e : faces ([] : List ι) ≤ Submodule.span ℤ {shell []} := by
      apply Submodule.span_le.mpr
      rintro _ ⟨s,rfl⟩
      exact Submodule.mem_span_singleton_self _
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (e h)
    exact ⟨c,hc.symm⟩
  | i::l, hn, z, h, hz => by
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp hn
    obtain ⟨a,ha,b,hb,rfl⟩ := faces_cons h
    have off : faces l ≤ Clean fun v => v.1 = i :=
      faces_clean fun j hj _ e => hi (by rw [← show j = i from e]; exact hj)
    have ca := off ha
    have cb := off hb
    rw [map_add,coneDiff,coneDiff] at hz
    have sum : a + b = 0 := by
      have k := congrArg (without fun v => v.1 = i) hz
      rw [map_add,map_sub,map_sub,map_zero,without_hit (p := fun v => v.1 = i) (v := (i,true)) rfl,
        without_hit (p := fun v => v.1 = i) (v := (i,false)) rfl,
        without_clean ca,without_clean cb,sub_zero,sub_zero] at k
      exact k
    obtain rfl : b = -a := (neg_eq_of_add_eq_zero_right sum).symm
    have flat : diff (ι × Bool) a = 0 := by
      apply cone_cancel (v := (i,true)) (diff_sq a)
      have k := keep (clean_diff ca) (-1) (by
        rw [← hz]
        simp only [map_neg,neg_smul,one_smul,neg_neg]
        abel)
      simpa using k
    obtain ⟨c,hc⟩ := shell_unique hl ha flat
    exact ⟨c,by rw [hc,shell,map_neg,map_smul,map_smul,scale_sub]; abel⟩

theorem shell_free [DecidableEq ι] : ∀ {l : List ι}, l.Nodup → ∀ {c : ℤ},
    c • shell l = 0 → c = 0
  | [], _, c, h => by
    have k := congrArg blank h
    rw [map_smul,shell,blank_word,map_zero] at k
    simpa using k
  | i::l, hn, c, h => by
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp hn
    have off : shell l ∈ Clean fun v => v.1 = i :=
      faces_clean (fun j hj _ e => hi (by rw [← show j = i from e]; exact hj)) (shell_faces hl)
    have k := keep off c (by
      rw [← h,shell,scale_sub,map_smul]
      simp only [neg_smul]
      abel)
    rw [← map_smul] at k
    exact shell_free hl (cone_cancel
      (by rw [map_smul,shell_cycle,scale_zero]) k)

def mirror [DecidableEq ι] (i : ι) (v : ι × Bool) : ι × Bool :=
  if v.1 = i then (v.1,!v.2) else v

theorem mirror_shell [DecidableEq ι] (i : ι) : ∀ {l : List ι}, l.Nodup →
    push (mirror i) (shell l) = if i ∈ l then -shell l else shell l
  | [], _ => by simp [shell,pushWord]
  | j::l, h => by
    obtain ⟨hj,hl⟩ := List.nodup_cons.mp h
    rw [shell,map_sub,push_cone,push_cone,mirror_shell i hl]
    by_cases e : j = i
    · subst j
      simp [mirror,hj]
    · by_cases m : i ∈ l
      · simp [mirror,e,m]; abel
      · simp [mirror,e,m,Ne.symm e]

/-- A word with one vertex on every axis is a top face up to sign. -/
theorem word_faces [Fintype ι] [DecidableEq ι] {l : List ι} (full : ∀ i, i ∈ l)
    {t : List (ι × Bool)} (len : t.length = l.length)
    (apart : ∀ i, (i,true) ∈ t → (i,false) ∉ t) : word t ∈ faces l := by
  by_cases hn : t.Nodup
  · have one : (t.map Prod.fst).Nodup := by
      refine hn.map_on ?_
      rintro ⟨i,a⟩ ha ⟨j,b⟩ hb (rfl : i = j)
      cases a <;> cases b
      · rfl
      · exact (apart i hb ha).elim
      · exact (apart i ha hb).elim
      · rfl
    have p : (t.map Prod.fst).Perm l :=
      (one.subperm fun i _ => full i).perm_of_length_le (by simp [len])
    have same : (t.map Prod.fst).map (fun i => (i,decide ((i,true) ∈ t))) = t := by
      rw [List.map_map]
      conv_rhs => rw [← List.map_id t]
      apply List.map_congr_left
      rintro ⟨i,b⟩ h
      cases b
      · have : (i,true) ∉ t := fun k => apart i k h
        simp [this]
      · simp [h]
    have q := p.map fun i => (i,decide ((i,true) ∈ t))
    rw [same] at q
    have m : word (l.map fun i => (i,decide ((i,true) ∈ t))) ∈ faces l :=
      Submodule.subset_span ⟨_,rfl⟩
    rcases word_perm q with e | e <;> rw [e]
    · exact m
    · exact neg_mem m
  · rw [p160_l02 _ hn]
    exact zero_mem _

end
end Kinsey.TopologyOfSurfaces.Chapter11.Octahedra
