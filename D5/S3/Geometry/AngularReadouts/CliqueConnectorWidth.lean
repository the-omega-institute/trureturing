/- GID: D5/S3/Geometry/AngularReadouts/CliqueConnectorWidth
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/CliqueConnectorWidth
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Every ordering of the edges of a clique on at least three vertices reaches a connector boundary of size at least one less than its order, attained by listing one star first. -/
import D5.S3.Geometry.AngularReadouts.ThreeColorConnectorCut

namespace D5.S3.Geometry.AngularReadouts.CliqueConnectorWidth
open ThreeColorConnectorCut
set_option autoImplicit false
variable {V : Type} [DecidableEq V]

def Covers (es : List (V × V)) := ∀ a b : V, a ≠ b → (a,b) ∈ es ∨ (b,a) ∈ es

private theorem ends {es : List (V × V)} {a b : V} (h : (a,b) ∈ es ∨ (b,a) ∈ es) :
    a ∈ vertices es ∧ b ∈ vertices es := by
  have mem {x y : V} (h : (x,y) ∈ es) : x ∈ vertices es ∧ y ∈ vertices es := by
    simp only [vertices,List.mem_toFinset,List.mem_flatMap]
    exact ⟨⟨_,h,by simp⟩,⟨_,h,by simp⟩⟩
  exact h.elim mem (fun q => (mem q).symm)

private theorem append_vertices (xs ys : List (V × V)) :
    vertices (xs++ys)=vertices xs ∪ vertices ys := by simp [vertices]

private theorem cons_vertex (e : V × V) (xs : List (V × V)) (z : V) :
    z ∈ vertices (e::xs) ↔ z=e.1 ∨ z=e.2 ∨ z ∈ vertices xs := by simp [vertices]

variable {n : ℕ}
private theorem first_full (xs ys : List (Fin n × Fin n))
    (old : vertices xs ≠ Finset.univ) (full : vertices (xs++ys)=Finset.univ) :
    ∃ l e r, xs++ys=l++e::r ∧ vertices l ≠ Finset.univ ∧ vertices (l++[e])=Finset.univ := by
  induction ys generalizing xs with
  | nil => simp_all
  | cons e ys ih =>
    by_cases seen : vertices (xs++[e])=Finset.univ
    · exact ⟨xs,e,ys,rfl,old,seen⟩
    · simpa using ih (xs++[e]) seen (by simpa using full)

private theorem sides {l r : List (Fin n × Fin n)} (h : Covers (l++r)) (large : 2≤n)
    (missing : vertices l ≠ Finset.univ) : vertices r=Finset.univ := by
  obtain ⟨a,_,ha⟩ := Finset.exists_of_ssubset (Finset.ssubset_univ_iff.mpr missing)
  apply Finset.eq_univ_iff_forall.mpr
  have other (b : Fin n) (ne : a≠b) : a ∈ vertices r ∧ b ∈ vertices r := by
    have he := h a b ne
    simp only [List.mem_append] at he
    rcases he with (hl|hr)|(hl|hr)
    · exact (ha (ends (Or.inl hl)).1).elim
    · exact ends (Or.inl hr)
    · exact (ha (ends (Or.inr hl)).1).elim
    · exact ends (Or.inr hr)
  intro b
  by_cases eq : a=b
  · obtain ⟨z,_,hz⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (show ({a} : Finset (Fin n)).card < Finset.univ.card by simpa using (show 1<n by omega))
    exact eq ▸ (other z (Ne.symm (by simpa using hz))).1
  · exact (other b eq).2

/-- The argument uses only coverage of the distinct vertex pairs; repetitions are allowed. -/
theorem lower (es : List (Fin n × Fin n)) (large : 3≤n) (h : Covers es) :
    ∃ l r, es=l++r ∧ n-1 ≤ (vertices l ∩ vertices r).card := by
  classical
  have empty : vertices ([] : List (Fin n × Fin n)) ≠ Finset.univ := by
    intro eq
    have card := congrArg Finset.card eq
    simp [vertices] at card
    omega
  have full := sides (l:=[]) (r:=es) (by simpa using h) (by omega) empty
  obtain ⟨l,e,r,divide,incomplete,after⟩ := first_full [] es empty (by simpa using full)
  simp only [List.nil_append] at divide
  have all_right := sides (l:=l) (r:=e::r) (divide ▸ h) (by omega) incomplete
  have before_or_edge (v : Fin n) : v ∈ vertices l ∨ v=e.1 ∨ v=e.2 := by
    have mem := Finset.eq_univ_iff_forall.mp after v
    rw [append_vertices,Finset.mem_union] at mem
    exact mem.imp_right fun m => by simpa [vertices] using m
  have after_or_edge (v : Fin n) : v=e.1 ∨ v=e.2 ∨ v ∈ vertices r :=
    (cons_vertex ..).mp (Finset.eq_univ_iff_forall.mp all_right v)
  have pair_card : ({e.1,e.2} : Finset (Fin n)).card ≤ 2 :=
    (Finset.card_insert_le ..).trans (by simp)
  obtain ⟨z,_,hz⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show ({e.1,e.2} : Finset (Fin n)).card < Finset.univ.card by simp only [Finset.card_univ,Fintype.card_fin]; omega)
  have nz : z≠e.1 ∧ z≠e.2 := by simpa using hz
  have inc := h e.1 z nz.1.symm
  rw [divide] at inc
  simp only [List.mem_append,List.mem_cons,Prod.ext_iff] at inc
  have appears : e.1 ∈ vertices l ∨ e.1 ∈ vertices r := by
    rcases inc with (hl|eq|hr)|(hl|eq|hr)
    · exact Or.inl (ends (Or.inl hl)).1
    · exact (nz.2 eq.2).elim
    · exact Or.inr (ends (Or.inl hr)).1
    · exact Or.inl (ends (Or.inr hl)).1
    · exact (nz.1 eq.1).elim
    · exact Or.inr (ends (Or.inr hr)).1
  have enough (s : Finset (Fin n)) (mem : ∀ v, v≠e.2 → v ∈ s) : n-1 ≤ s.card := by
    have sub : Finset.univ.erase e.2 ⊆ s := fun v hv => mem v (Finset.mem_erase.mp hv).1
    simpa using Finset.card_le_card sub
  rcases appears with hl|hr
  · refine ⟨l,e::r,divide,?_⟩
    rw [all_right,Finset.inter_univ]
    apply enough
    intro v hv
    rcases before_or_edge v with yes|rfl|eq
    · exact yes
    · exact hl
    · exact (hv eq).elim
  · refine ⟨l++[e],r,by simpa using divide,?_⟩
    rw [after,Finset.univ_inter]
    apply enough
    intro v hv
    rcases after_or_edge v with rfl|eq|yes
    · exact hr
    · exact (hv eq).elim
    · exact yes

private def star (n : ℕ) : List (Fin (n+1) × Fin (n+1)) :=
  (List.finRange n).map fun i => (0,i.succ)

private def rest (n : ℕ) : List (Fin (n+1) × Fin (n+1)) :=
  (List.finRange n).flatMap fun i => ((List.finRange n).filter fun j => i<j).map fun j => (i.succ,j.succ)

def edges (n : ℕ) := star n ++ rest n

/-- The first star separates the two observations of every vertex following vertices zero and one. -/
theorem probe_order (k : ℕ) : ∃ l r, edges (k+1)=l++r ∧ l.length=k+1 ∧
    (∀ i : Fin (k+1), ((0 : Fin (k+2)),i.succ) ∈ l) ∧
    ∀ i : Fin k, ((0 : Fin (k+1)).succ,i.succ.succ) ∈ r := by
  refine ⟨star _,rest _,rfl,by simp [star],fun i => ?_,fun i => ?_⟩
  · exact List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩
  · exact List.mem_flatMap.mpr ⟨0,List.mem_finRange _,List.mem_map.mpr
      ⟨i.succ,List.mem_filter.mpr ⟨List.mem_finRange _,decide_eq_true (Fin.succ_pos i)⟩,rfl⟩⟩

theorem covers (n : ℕ) : Covers (edges n) := by
  intro a b ne
  induction a using Fin.cases with
  | zero =>
    induction b using Fin.cases with
    | zero => exact (ne rfl).elim
    | succ j => exact Or.inl (List.mem_append_left _ (List.mem_map.mpr ⟨j,List.mem_finRange _,rfl⟩))
  | succ i =>
    induction b using Fin.cases with
    | zero => exact Or.inr (List.mem_append_left _ (List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩))
    | succ j =>
      have later (x y : Fin n) (lt : x<y) : (x.succ,y.succ) ∈ edges n :=
        List.mem_append_right _ (List.mem_flatMap.mpr ⟨x,List.mem_finRange _,List.mem_map.mpr
          ⟨y,List.mem_filter.mpr ⟨List.mem_finRange _,decide_eq_true lt⟩,rfl⟩⟩)
      exact (lt_or_gt_of_ne (fun h => ne (congrArg Fin.succ h))).elim
        (fun h => Or.inl (later i j h)) (fun h => Or.inr (later j i h))

theorem upper (n j : ℕ) :
    (vertices ((edges n).take j) ∩ vertices ((edges n).drop j)).card ≤ n := by
  suffices missing : ∃ v : Fin (n+1),
      v ∉ vertices ((edges n).take j) ∩ vertices ((edges n).drop j) by
    obtain ⟨v,hv⟩ := missing
    have sub : vertices ((edges n).take j) ∩ vertices ((edges n).drop j) ⊆ Finset.univ.erase v :=
      fun x hx => Finset.mem_erase.mpr ⟨fun eq => hv (eq ▸ hx),Finset.mem_univ _⟩
    simpa using Finset.card_le_card sub
  have len : (star n).length=n := by simp [star]
  by_cases lt : j<n
  · let q : Fin n := ⟨j,lt⟩
    refine ⟨q.succ,fun h => ?_⟩
    have mem := (Finset.mem_inter.mp h).1
    rw [edges,List.take_append_of_le_length (by omega)] at mem
    obtain ⟨a,ha,ha'⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp mem)
    obtain ⟨i,hi,eq⟩ := List.mem_take_iff_getElem.mp ha
    have prev : i<j := lt_of_lt_of_le hi (min_le_left ..)
    subst a
    simp [star,List.getElem_finRange,q] at ha'
    omega
  · refine ⟨0,fun h => ?_⟩
    have mem := (Finset.mem_inter.mp h).2
    rw [edges,List.drop_append,List.drop_eq_nil_of_le (by omega),List.nil_append] at mem
    obtain ⟨a,ha,hz⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp mem)
    obtain ⟨i,_,hj⟩ := List.mem_flatMap.mp (List.mem_of_mem_drop ha : a ∈ rest n)
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp hj
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    exact hz.elim (fun h => Fin.succ_ne_zero i h.symm) (fun h => Fin.succ_ne_zero z h.symm)

/-- The lower bound applies to every covering order, and this explicit order attains it. -/
theorem attained (n : ℕ) (large : 2≤n) :
    (∀ j, (vertices ((edges n).take j) ∩ vertices ((edges n).drop j)).card ≤ n) ∧
    ∃ l r, edges n=l++r ∧ (vertices l ∩ vertices r).card=n := by
  refine ⟨upper n,?_⟩
  obtain ⟨l,r,h,le⟩ := lower (edges n) (by omega) (covers n)
  have bound := upper n l.length
  rw [h] at bound
  simp only [List.take_left,List.drop_left] at bound
  exact ⟨l,r,h,by omega⟩

theorem compiled_lower (es : List (Fin n × Fin n)) (large : 3≤n) (h : Covers es) :
    ∃ l r, es=l++r ∧ r≠[] ∧ n-1 ≤
      (ComponentWindowSweep.roots (FixedSlotColoring.compile FixedSlotColoring.threeSlot es) (3*l.length+1)).card := by
  obtain ⟨l,r,eq,bound⟩ := lower es large h
  have ne : r≠[] := by
    intro nil
    simp [nil,vertices] at bound
    omega
  exact ⟨l,r,eq,ne,by rw [eq,free_components]; exact bound⟩

theorem compiled_upper (n : ℕ) (t : Fin (3*(edges n).length)) :
    (ComponentWindowSweep.roots (FixedSlotColoring.compile FixedSlotColoring.threeSlot (edges n)) t.val).card ≤ n := by
  let j := t.val/3
  have hj : j≤(edges n).length := by dsimp [j]; omega
  have len : ((edges n).take j).length=j := by simp [Nat.min_eq_left hj]
  have low : 3*((edges n).take j).length ≤ t.val := by rw [len]; dsimp [j]; omega
  have high : t.val ≤ 3*((edges n).take j).length+2 := by rw [len]; dsimp [j]; omega
  simpa only [List.take_append_drop] using
    (nearby ((edges n).take j) ((edges n).drop j) t.val low high).trans (upper n j)

end D5.S3.Geometry.AngularReadouts.CliqueConnectorWidth
