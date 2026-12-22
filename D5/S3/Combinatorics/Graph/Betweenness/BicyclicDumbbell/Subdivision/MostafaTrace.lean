/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Subdivision/MostafaTrace
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/Orbits/MostafaOrbitUse
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Recover an isomorphism to a subdivision graph from a trail collection. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Subdivision.MostafaFiniteCertificate

open SimpleGraph Finset MostafaSubdivision
open scoped Sym2 BigOperators

namespace MostafaLeaf

private def links {V : Type*} (l : List V) : List (Sym2 V) :=
  l.zipWith (fun x y => s(x,y)) l.tail

private theorem links_cons {V : Type*} (a b : V) (l : List V) :
    links (a :: b :: l) = s(a,b) :: links (b :: l) := rfl

private theorem links_map {V W : Type*} (f : V → W) (l : List V) :
    (links l).map (Sym2.map f) = links (l.map f) := by
  simp [links, List.map_zipWith, List.zipWith_map_left, List.zipWith_map_right, ← List.map_tail]

private theorem links_append {V : Type*} (l : List V) (a b : V) :
    links (l ++ [a,b]) = links (l ++ [a]) ++ [s(a,b)] := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys =>
      simpa only [List.cons_append, links_cons, List.cons_append] using
        congrArg (fun t => s(x,y) :: t) ih

private theorem links_reverse {V : Type*} (l : List V) :
    links l.reverse = (links l).reverse := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    cases t with
    | nil => rfl
    | cons b t =>
      simp only [List.reverse_cons, links_cons]
      rw [List.append_assoc]
      change links (t.reverse ++ [b,a]) = _
      rw [links_append, ← List.reverse_cons, ih, Sym2.eq_swap]

private theorem links_count {V : Type*} [DecidableEq V] (v a b : V) (middle : List V)
    (hm : v ∉ middle) (hd : ∀ e ∈ links (a :: middle ++ [b]), ¬ e.IsDiag) :
    (links (a :: middle ++ [b])).countP (fun e => v ∈ e) =
      (if v = a then 1 else 0) + (if v = b then 1 else 0) := by
  induction middle generalizing a with
  | nil =>
    have hab : a ≠ b := by
      intro h
      subst b
      exact hd s(a,a) (by simp [links]) (by simp)
    change ([s(a,b)] : List (Sym2 V)).countP (fun e => v ∈ e) = _
    by_cases ha : v = a
    · subst v
      simp [Sym2.mem_iff, hab]
    · simp [Sym2.mem_iff, ha]
  | cons x xs ih =>
    have hx : v ≠ x := fun h => hm (h ▸ List.mem_cons_self)
    have ht : v ∉ xs := fun h => hm (List.mem_cons_of_mem _ h)
    have he : links (a :: (x :: xs) ++ [b]) = s(a,x) :: links (x :: xs ++ [b]) := rfl
    rw [he] at hd ⊢
    rw [List.countP_cons, ih x ht (fun e he => hd e (List.mem_cons_of_mem _ he))]
    simp [Sym2.mem_iff, hx, Nat.add_comm]

/-- Degree at a core label counts its incident ports, including both ends of
each loop. The candidate's edge partition makes these counts genuine degrees. -/
theorem core_degree_eq_ports {k m : ℕ} (c : Code k m) (v : Fin k)
    (hnd : ∀ i, (c.edgeList i).Nodup ∧ ∀ e ∈ c.edgeList i, ¬ e.IsDiag)
    (hdis : ∀ i j, i ≠ j → List.Disjoint (c.edgeList i) (c.edgeList j)) :
    c.graph.degree (Sum.inl v) =
      ∑ i, ((if v = c.left i then 1 else 0) + (if v = c.right i then 1 else 0)) := by
  let L : Multiset (Sym2 c.Vertex) :=
    (univ : Finset (Fin m)).val.bind (fun i => (c.edgeList i : Multiset _))
  have hnodup : L.Nodup := by
    apply Multiset.nodup_bind.mpr
    refine ⟨fun i _ => (hnd i).1, ?_⟩
    apply Multiset.Nodup.pairwise _ (univ : Finset (Fin m)).nodup
    intro i _ j _ hij
    apply Multiset.disjoint_left.mpr
    intro a ha hb
    exact List.disjoint_left.mp (hdis i j hij) (Multiset.mem_coe.mp ha) (Multiset.mem_coe.mp hb)
  have hL : L = c.graph.edgeFinset.val := by
    apply (Multiset.Nodup.ext hnodup c.graph.edgeFinset.nodup).mpr
    intro e
    induction e using Sym2.ind with
    | h x y =>
      simp only [L, Multiset.mem_bind, mem_val, mem_univ, true_and, Multiset.mem_coe,
        mem_edgeFinset]
      change (∃ i, s(x,y) ∈ c.edgeList i) ↔ x ≠ y ∧ ∃ i, s(x,y) ∈ c.edgeList i
      exact ⟨fun ⟨i,h⟩ => ⟨by simpa using (hnd i).2 _ h, i,h⟩, And.right⟩
  have hcount (i : Fin m) :
      (c.edgeList i).countP (fun e => Sum.inl v ∈ e) =
        (if v = c.left i then 1 else 0) + (if v = c.right i then 1 else 0) := by
    simpa only [Code.edgeList, Code.trace, links, Sum.inl.injEq] using links_count (V := c.Vertex) (Sum.inl v) (Sum.inl (c.left i))
      (Sum.inl (c.right i)) (List.ofFn fun j : Fin (c.extra i) => Sum.inr ⟨i,j⟩)
      (by simp [List.mem_ofFn]) (hnd i).2
  rw [← c.graph.card_incidenceFinset_eq_degree, c.graph.incidenceFinset_eq_filter]
  change (c.graph.edgeFinset.val.filter (fun e => Sum.inl v ∈ e)).card = _
  rw [← hL, show L = _ from rfl, Multiset.filter_bind, Multiset.card_bind]
  change (∑ i, ((↑(c.edgeList i) : Multiset (Sym2 c.Vertex)).filter (fun e => Sum.inl v ∈ e)).card) = _
  simp only [← Multiset.countP_eq_card_filter, Multiset.coe_countP, hcount]

/-- An unsubdivided trace is exactly its core edge. -/
theorem edgeList_zero {k m : ℕ} (c : Code k m) (i : Fin m) (hi : c.extra i = 0) :
    c.edgeList i = [s(Sum.inl (c.left i), Sum.inl (c.right i))] := by
  have hm : (List.ofFn (fun j : Fin (c.extra i) => (Sum.inr ⟨i,j⟩ : c.Vertex))) = [] :=
    List.length_eq_zero_iff.mp (by simpa using hi)
  change links (Sum.inl (c.left i) :: _ ++ [Sum.inl (c.right i)]) = _
  rw [hm]
  rfl

/-- A loop has at least two private vertices in a simple expansion. -/
theorem loop_extra {k m : ℕ} (c : Code k m) (i : Fin m) (hloop : c.left i = c.right i)
    (hn : (c.edgeList i).Nodup) (hd : ∀ e ∈ c.edgeList i, ¬ e.IsDiag) :
    2 ≤ c.extra i := by
  by_contra! h
  have hcases : c.extra i = 0 ∨ c.extra i = 1 := by omega
  rcases hcases with h0 | h1
  · rw [edgeList_zero c i h0, hloop] at hd
    exact hd s(Sum.inl (c.right i), Sum.inl (c.right i)) (by simp) (by simp)
  · let middle := List.ofFn (fun j : Fin (c.extra i) => (Sum.inr ⟨i,j⟩ : c.Vertex))
    have hm : middle.length = 1 := by simpa [middle] using h1
    obtain ⟨x,hx⟩ := List.length_eq_one_iff.mp hm
    change (links (Sum.inl (c.left i) :: middle ++ [Sum.inl (c.right i)])).Nodup at hn
    rw [hx, hloop] at hn
    change ([s(Sum.inl (c.right i),x), s(x,Sum.inl (c.right i))] : List (Sym2 c.Vertex)).Nodup at hn
    rw [Sym2.eq_swap (a := x)] at hn
    simp at hn

/-- At most one edge of an unordered pair can use zero private vertices. -/
theorem bare_unique {k m : ℕ} (c : Code k m) (i j : Fin m)
    (hi : c.extra i = 0) (hj : c.extra j = 0)
    (he : s(c.left i,c.right i) = s(c.left j,c.right j))
    (hdis : ∀ i j, i ≠ j → List.Disjoint (c.edgeList i) (c.edgeList j)) :
    i = j := by
  by_contra hij
  have hd := hdis i j hij
  rw [edgeList_zero c i hi, edgeList_zero c j hj] at hd
  have h := congrArg (Sym2.map (Sum.inl : Fin k → c.Vertex)) he
  have hx : s((Sum.inl (c.left i) : c.Vertex), Sum.inl (c.right i)) ∈
      [s(Sum.inl (c.left i), Sum.inl (c.right i))] := by simp
  exact List.disjoint_left.mp hd hx (by simpa using h)


/-- Relabel core vertices and edge slots and independently reverse traces.
Both permutations run from the new labels to the old labels. -/
def recode {k m : ℕ} (c : Code k m) (q : Equiv.Perm (Fin k))
    (p : Equiv.Perm (Fin m)) (flip : Fin m → Bool) : Code k m where
  left i := q.symm (if flip i then c.right (p i) else c.left (p i))
  right i := q.symm (if flip i then c.left (p i) else c.right (p i))
  extra i := c.extra (p i)

def recodeEquiv {k m : ℕ} (c : Code k m) (q : Equiv.Perm (Fin k))
    (p : Equiv.Perm (Fin m)) (flip : Fin m → Bool) :
    (recode c q p flip).Vertex ≃ c.Vertex :=
  Equiv.sumCongr q (Equiv.sigmaCongr p fun i =>
    if flip i then Fin.revPerm else Equiv.refl _)

private theorem reverse_ofFn {n : ℕ} {V : Type*} (f : Fin n → V) :
    (List.ofFn f).reverse = List.ofFn (fun j => f j.rev) := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp only [List.getElem_reverse, List.length_ofFn, List.getElem_ofFn]
    congr 1
    apply Fin.ext
    simp only [Fin.val_rev]
    omega

private theorem recode_trace {k m : ℕ} (c : Code k m) (q : Equiv.Perm (Fin k))
    (p : Equiv.Perm (Fin m)) (flip : Fin m → Bool) (i : Fin m) :
    ((recode c q p flip).trace i).map (recodeEquiv c q p flip) =
      if flip i then (c.trace (p i)).reverse else c.trace (p i) := by
  have hleft (a : Fin k) : recodeEquiv c q p flip (Sum.inl a) = Sum.inl (q a) := rfl
  have hright (j : Fin (c.extra (p i))) :
      recodeEquiv c q p flip (Sum.inr ⟨i,j⟩) =
        Sum.inr ⟨p i, (if flip i then Fin.revPerm else Equiv.refl _) j⟩ := rfl
  change (((Sum.inl ((recode c q p flip).left i) ::
      List.ofFn (fun j : Fin (c.extra (p i)) => (Sum.inr ⟨i,j⟩ : (recode c q p flip).Vertex))) ++
      [Sum.inl ((recode c q p flip).right i)]).map (recodeEquiv c q p flip)) = _
  rw [List.map_append, List.map_cons, List.map_ofFn, List.map_singleton]
  have hm :
      (recodeEquiv c q p flip : _ → _) ∘
        (fun j : Fin (c.extra (p i)) => (Sum.inr ⟨i,j⟩ : (recode c q p flip).Vertex)) =
      fun j => Sum.inr ⟨p i, (if flip i then Fin.revPerm else Equiv.refl _) j⟩ :=
    funext hright
  rw [hleft, hleft, hm]
  simp only [recode, Equiv.apply_symm_apply, Code.trace]
  cases flip i
  · rfl
  · simp [List.reverse_append, reverse_ofFn]

theorem recode_edges {k m : ℕ} (c : Code k m) (q : Equiv.Perm (Fin k))
    (p : Equiv.Perm (Fin m)) (flip : Fin m → Bool) (i : Fin m) :
    ((recode c q p flip).edgeList i).map (Sym2.map (recodeEquiv c q p flip)) =
      if flip i then (c.edgeList (p i)).reverse else c.edgeList (p i) := by
  change (links _).map _ = _
  rw [links_map, recode_trace]
  cases flip i
  · rfl
  · exact links_reverse _

/-- Graph isomorphism for any relabelling and trace reversal. -/
def recodeIso {k m : ℕ} (c : Code k m) (q : Equiv.Perm (Fin k))
    (p : Equiv.Perm (Fin m)) (flip : Fin m → Bool) :
    (recode c q p flip).graph ≃g c.graph where
  toEquiv := recodeEquiv c q p flip
  map_rel_iff' := by
    intro x y
    let e := recodeEquiv c q p flip
    have hm (i : Fin m) : s(e x,e y) ∈ c.edgeList (p i) ↔
        s(x,y) ∈ (recode c q p flip).edgeList i := by
      have hh := recode_edges c q p flip i
      have hh' (w : Sym2 c.Vertex) :
          w ∈ ((recode c q p flip).edgeList i).map (Sym2.map e) ↔
          w ∈ c.edgeList (p i) := by
        rw [hh]
        cases flip i <;> simp
      rw [← hh']
      constructor
      · intro h
        obtain ⟨z,hz,he⟩ := List.mem_map.mp h
        exact (Sym2.map.injective e.injective (show Sym2.map e z = Sym2.map e s(x,y) from he)) ▸ hz
      · intro h
        exact List.mem_map.mpr ⟨_,h,rfl⟩
    change (e x ≠ e y ∧ ∃ i, s(e x,e y) ∈ c.edgeList i) ↔
      (x ≠ y ∧ ∃ i, s(x,y) ∈ (recode c q p flip).edgeList i)
    rw [e.injective.ne_iff]
    constructor
    · rintro ⟨hne,i,hi⟩
      obtain ⟨j,rfl⟩ := p.surjective i
      exact ⟨hne,j,(hm j).mp hi⟩
    · rintro ⟨hne,i,hi⟩
      exact ⟨hne,p i,(hm i).mpr hi⟩

theorem recode_nodup_disjoint {k m : ℕ} (c : Code k m) (q : Equiv.Perm (Fin k))
    (p : Equiv.Perm (Fin m)) (flip : Fin m → Bool)
    (hnd : ∀ i, (c.edgeList i).Nodup ∧ ∀ e ∈ c.edgeList i, ¬ e.IsDiag)
    (hdis : ∀ i j, i ≠ j → List.Disjoint (c.edgeList i) (c.edgeList j)) :
    (∀ i, ((recode c q p flip).edgeList i).Nodup ∧
      ∀ e ∈ (recode c q p flip).edgeList i, ¬ e.IsDiag) ∧
    (∀ i j, i ≠ j → List.Disjoint ((recode c q p flip).edgeList i)
      ((recode c q p flip).edgeList j)) := by
  let f := Sym2.map (recodeEquiv c q p flip)
  have hm (i : Fin m) {e : Sym2 (recode c q p flip).Vertex}
      (he : e ∈ (recode c q p flip).edgeList i) : f e ∈ c.edgeList (p i) := by
    have h : f e ∈ ((recode c q p flip).edgeList i).map f :=
      List.mem_map.mpr ⟨e,he,rfl⟩
    change _ ∈ ((recode c q p flip).edgeList i).map (Sym2.map (recodeEquiv c q p flip)) at h
    rw [recode_edges] at h
    cases hf : flip i <;> simpa [hf] using h
  constructor
  · intro i
    constructor
    · apply List.Nodup.of_map f
      change (((recode c q p flip).edgeList i).map (Sym2.map (recodeEquiv c q p flip))).Nodup
      rw [recode_edges]
      cases flip i <;> simpa using (hnd (p i)).1
    · intro e he hd
      apply (hnd (p i)).2 (f e) (hm i he)
      induction e using Sym2.ind with
      | h x y =>
        have h : x = y := by simpa using hd
        subst y
        simp [f]
  · intro i j hij
    apply List.disjoint_left.mpr
    intro e hi hj
    exact List.disjoint_left.mp (hdis (p i) (p j) (p.injective.ne hij)) (hm i hi) (hm j hj)

end MostafaLeaf
