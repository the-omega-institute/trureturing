/- GID: D5/S3/Combinatorics/Graph/OneBendUniversal/Universal
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/OneBendUniversal/Universal
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Componentwise assembly proves the universal one-bend vertex-set theorem. -/

/- Source: Hazel Everett, Sylvain Lazard, Giuseppe Liotta and Stephen Wismath,
Small Universal Point Sets for Planar Graphs, DOI 10.1007/s00454-009-9149-3,
and the Lean4Human 84F0 target, frozen at 222c809fa7c5dc3337995337edeaf426aa7655e5.
The independently checked construction is credited to the authors and the public
Lean4Human issue 2 discussion; original Lean contributions also remain available
under CC BY 4.0 in the pinned 84F0 research checkpoint. -/

import D5.S3.Combinatorics.Graph.OneBendUniversal.Connected

open OneBendTarget

namespace MonotoneBook

open OneBendLines Finset Set

/-- Local marked layouts on the fibres of a finite partition. The functions
are defined on the original vertex set; their conditions only concern
vertices and edges in the designated fibre. -/
structure BlockLayout {n k : ℕ} (G : SimpleGraph (Fin n)) (block : Fin n → Fin k) where
  vertex : Fin k → Fin n → ℕ
  mark : Fin k → Sym2 (Fin n) → ℕ
  sameBlock : ∀ i j, G.Adj i j → block i = block j
  inj : ∀ c, Set.InjOn (vertex c) {i | block i = c}
  between : ∀ i j, G.Adj i j →
    min (vertex (block i) i) (vertex (block i) j) < mark (block i) s(i,j) ∧
    mark (block i) s(i,j) < max (vertex (block i) i) (vertex (block i) j)
  vertex_ne_mark : ∀ i j, G.Adj i j → ∀ v, block v = block i →
    vertex (block i) v ≠ mark (block i) s(i,j)
  marks_ne : ∀ i j u v, G.Adj i j → G.Adj u v → block i = block u →
    s(i,j) ≠ s(u,v) → mark (block i) s(i,j) ≠ mark (block i) s(u,v)
  pages : ∀ i j u v, G.Adj i j → G.Adj u v → block i = block u →
    s(i,j) ≠ s(u,v) → mark (block i) s(i,j) < mark (block i) s(u,v) →
    (min (vertex (block i) u) (vertex (block i) v) ≤ min (vertex (block i) i) (vertex (block i) j) ∨
      mark (block i) s(i,j) < min (vertex (block i) u) (vertex (block i) v)) ∧
    (max (vertex (block i) u) (vertex (block i) v) ≤ max (vertex (block i) i) (vertex (block i) j) ∨
      max (vertex (block i) i) (vertex (block i) j) < mark (block i) s(u,v))

/-- Concatenate finite marked layouts in disjoint, ordered rank intervals
with a common width strictly larger than every local vertex and mark rank. -/
theorem marked_of_blocks {n k : ℕ} (G : SimpleGraph (Fin n)) (block : Fin n → Fin k)
    (L : BlockLayout G block) : ∃ p m, MarkedLayout G p m := by
  classical
  let B := (Finset.univ : Finset (Fin k × Fin n)).sup (fun a => L.vertex a.1 a.2) +
    (Finset.univ : Finset (Fin k × Sym2 (Fin n))).sup (fun a => L.mark a.1 a.2) + 1
  have hv (c : Fin k) (i : Fin n) : L.vertex c i < B := by
    have h : L.vertex c i ≤
        (Finset.univ : Finset (Fin k × Fin n)).sup (fun a => L.vertex a.1 a.2) :=
      le_sup (f := fun a => L.vertex a.1 a.2) (mem_univ (c,i))
    dsimp [B]
    omega
  have hm (c : Fin k) (e : Sym2 (Fin n)) : L.mark c e < B := by
    have h : L.mark c e ≤
        (Finset.univ : Finset (Fin k × Sym2 (Fin n))).sup (fun a => L.mark a.1 a.2) :=
      le_sup (f := fun a => L.mark a.1 a.2) (mem_univ (c,e))
    dsimp [B]
    omega
  let base (c : Fin k) := B * c.val
  have hband {a b : Fin k} (h : a < b) : base a + B ≤ base b := by
    dsimp [base]
    rw [← Nat.mul_succ]
    exact Nat.mul_le_mul_left _ (show a.val + 1 ≤ b.val from h)
  let p (i : Fin n) := base (block i) + L.vertex (block i) i
  let f (i j : Fin n) := if block i = block j then
      base (block i) + L.mark (block i) s(i,j) else 0
  have hf : ∀ i j, f i j = f j i := by
    intro i j
    by_cases h : block i = block j
    · simp only [f,ite_eq_left h,ite_eq_left h.symm]
      rw [h,Sym2.eq_swap]
    · simp [f,h,Ne.symm h]
  let m := Sym2.lift ⟨f,hf⟩
  have m_edge {i j : Fin n} (h : G.Adj i j) :
      m s(i,j) = base (block i) + L.mark (block i) s(i,j) := by
    simp [m,f,L.sameBlock i j h]
  have pv (i : Fin n) : base (block i) ≤ p i ∧ p i < base (block i) + B := by
    dsimp [p]; have h := hv (block i) i; omega
  have mv {i j : Fin n} (h : G.Adj i j) :
      base (block i) ≤ m s(i,j) ∧ m s(i,j) < base (block i) + B := by
    rw [m_edge h]; have he := hm (block i) s(i,j); omega
  have pp {i j : Fin n} (h : block i < block j) : p i < p j := by
    have h1 := pv i; have h2 := pv j; have h3 := hband h; omega
  have pm {i u v : Fin n} (h : G.Adj u v) (h' : block i < block u) : p i < m s(u,v) := by
    have h1 := pv i; have h2 := mv h; have h3 := hband h'; omega
  have mp {i j u : Fin n} (h : G.Adj i j) (h' : block i < block u) : m s(i,j) < p u := by
    have h1 := mv h; have h2 := pv u; have h3 := hband h'; omega
  have mm {i j u v : Fin n} (h : G.Adj i j) (h' : G.Adj u v) (hb : block i < block u) :
      m s(i,j) < m s(u,v) := by
    have h1 := mv h; have h2 := mv h'; have h3 := hband hb; omega
  refine ⟨p,m,?_,?_,?_,?_,?_⟩
  · intro i j h
    rcases lt_trichotomy (block i) (block j) with hlt|heq|hgt
    · exact ((pp hlt).ne h).elim
    · have hi : i ∈ {a | block a = block i} := rfl
      have hj : j ∈ {a | block a = block i} := heq.symm
      apply L.inj (block i) hi hj
      dsimp [p] at h
      rw [← heq] at h
      omega
    · exact ((pp hgt).ne h.symm).elim
  · intro i j h
    have hb := L.sameBlock i j h
    have hloc := L.between i j h
    rw [m_edge h]
    dsimp [p]
    rw [← hb]
    omega
  · intro i j h v
    rcases lt_trichotomy (block v) (block i) with hlt|heq|hgt
    · exact (pm h hlt).ne
    · rw [m_edge h]
      dsimp [p]
      rw [heq]
      have hloc := L.vertex_ne_mark i j h v heq
      omega
    · exact (mp h hgt).ne.symm
  · intro i j u v hij huv hne
    rcases lt_trichotomy (block i) (block u) with hlt|heq|hgt
    · exact (mm hij huv hlt).ne
    · rw [m_edge hij,m_edge huv,← heq]
      have hloc := L.marks_ne i j u v hij huv heq hne
      omega
    · exact (mm huv hij hgt).ne.symm
  · intro i j u v hij huv hne horder
    have hbij := L.sameBlock i j hij
    have hbuv := L.sameBlock u v huv
    rcases lt_trichotomy (block i) (block u) with hlt|heq|hgt
    · refine ⟨Or.inr (lt_min (mp hij hlt) (mp hij (hlt.trans_le hbuv.le))), Or.inr ?_⟩
      exact max_lt (pm huv hlt) (pm huv (hbij.ge.trans_lt hlt))
    · rw [m_edge hij,m_edge huv,← heq] at horder
      have hloc := L.pages i j u v hij huv heq hne (Nat.lt_of_add_lt_add_left horder)
      rw [m_edge hij,m_edge huv]
      dsimp [p]
      rw [← hbij,← hbuv,← heq]
      omega
    · exact ((mm huv hij hgt).not_gt horder).elim

end MonotoneBook

namespace MonotoneBook

open SimpleGraph OneBendLines Set

/-- Restrict a strict straight-line drawing along an injective vertex map. -/
theorem planar_comap {n m : ℕ} {G : SimpleGraph (Fin n)} (h : planar45 G)
    (f : Fin m → Fin n) (hf : Function.Injective f) : planar45 (G.comap f) := by
  obtain ⟨p,hp⟩ := h
  refine ⟨p ∘ f,⟨hp.1.1.comp hf,?_⟩,?_⟩
  · intro i j u v hij huv hne z hz
    change G.Adj (f i) (f j) at hij
    change G.Adj (f u) (f v) at huv
    have hne' : s(f i,f j) ≠ s(f u,f v) := by
      intro he
      apply hne
      rcases Sym2.eq_iff.mp he with ⟨h1,h2⟩|⟨h1,h2⟩
      · exact Sym2.eq_iff.mpr (Or.inl ⟨hf h1,hf h2⟩)
      · exact Sym2.eq_iff.mpr (Or.inr ⟨hf h1,hf h2⟩)
    obtain ⟨w,hw,hwz⟩ := hp.1.2 (f i) (f j) (f u) (f v) hij huv hne' hz
    simp only [Set.mem_inter_iff,Set.mem_insert_iff,Set.mem_singleton_iff] at hw
    rcases hw.1 with he|he
    · refine ⟨i,⟨by simp,?_⟩,?_⟩
      · rcases hw.2 with h|h
        · simp [hf (he.symm.trans h)]
        · simp [hf (he.symm.trans h)]
      · exact congrArg p he.symm |>.trans hwz
    · refine ⟨j,⟨by simp,?_⟩,?_⟩
      · rcases hw.2 with h|h
        · simp [hf (he.symm.trans h)]
        · simp [hf (he.symm.trans h)]
      · exact congrArg p he.symm |>.trans hwz
  · intro i j hij v hv
    rcases hp.2 (f i) (f j) hij (f v) hv with h|h
    · exact Or.inl (hf h)
    · exact Or.inr (hf h)

/-- Label the components and their vertices by finite ordinals, obtain the
connected marked layouts, and extend their rank functions to the full graph
using an arbitrary coordinate for vertices outside the relevant component. -/
theorem marked_all_straight {n : ℕ} (G : SimpleGraph (Fin n)) (hG : planar45 G) :
    ∃ p m, MarkedLayout G p m := by
  classical
  let _ : Fintype G.ConnectedComponent := Fintype.ofFinite _
  let k := Fintype.card G.ConnectedComponent
  let E : G.ConnectedComponent ≃ Fin k := Fintype.equivFin _
  let block (v : Fin n) := E (G.connectedComponentMk v)
  let C (c : Fin k) : G.ConnectedComponent := E.symm c
  let size (c : Fin k) := Fintype.card (C c)
  let e (c : Fin k) : Fin (size c) ≃ C c := (Fintype.equivFin (C c)).symm
  let embed (c : Fin k) (i : Fin (size c)) : Fin n := (e c i).val
  have hemb (c : Fin k) : Function.Injective (embed c) :=
    Subtype.val_injective.comp (e c).injective
  let H (c : Fin k) := G.comap (embed c)
  have hconn (c : Fin k) : (H c).Connected := by
    let I : H c ≃g (C c).toSimpleGraph :=
      { toEquiv := e c, map_rel_iff' := Iff.rfl }
    exact I.connected_iff.mpr (C c).connected_toSimpleGraph
  have hplanar (c : Fin k) : planar45 (H c) := planar_comap hG (embed c) (hemb c)
  have hlocal (c : Fin k) := marked_connected_straight (hconn c) (hplanar c)
  let P (c : Fin k) := Classical.choose (hlocal c)
  let M (c : Fin k) := Classical.choose (Classical.choose_spec (hlocal c))
  have good (c : Fin k) : MarkedLayout (H c) (P c) (M c) :=
    Classical.choose_spec (Classical.choose_spec (hlocal c))
  have mem_iff (c : Fin k) (v : Fin n) : v ∈ (C c).supp ↔ block v = c := by
    rw [ConnectedComponent.mem_supp_iff]
    change G.connectedComponentMk v = E.symm c ↔ E (G.connectedComponentMk v) = c
    exact Equiv.eq_symm_apply E
  let coord (c : Fin k) (v : Fin n) : Fin (size c) :=
    if hv : v ∈ (C c).supp then (e c).symm ⟨v,hv⟩ else (e c).symm ⟨(C c).out,(C c).out_eq⟩
  have back (c : Fin k) (v : Fin n) (hv : block v = c) : embed c (coord c v) = v := by
    simp only [embed,coord,dite_eq_left ((mem_iff c v).mpr hv),Equiv.apply_symm_apply]
  have hsame (i j : Fin n) (h : G.Adj i j) : block i = block j :=
    congrArg E (ConnectedComponent.sound h.reachable)
  have hAdj (c : Fin k) {i j : Fin n} (hi : block i = c) (hj : block j = c)
      (h : G.Adj i j) : (H c).Adj (coord c i) (coord c j) := by
    change G.Adj (embed c (coord c i)) (embed c (coord c j))
    rwa [back c i hi,back c j hj]
  have hSym (c : Fin k) {i j u v : Fin n} (hi : block i = c) (hj : block j = c)
      (hu : block u = c) (hv : block v = c) (h : s(i,j) ≠ s(u,v)) :
      s(coord c i,coord c j) ≠ s(coord c u,coord c v) := by
    intro he
    apply h
    have he' := congrArg (Sym2.map (embed c)) he
    simpa only [Sym2.map_mk,back c i hi,back c j hj,back c u hu,back c v hv] using he'
  let p (c : Fin k) (v : Fin n) := P c (coord c v)
  let m (c : Fin k) (a : Sym2 (Fin n)) := M c (Sym2.map (coord c) a)
  let L : BlockLayout G block := {
    vertex := p
    mark := m
    sameBlock := hsame
    inj := by
      intro c i hi j hj he
      have he' := (good c).1 he
      have h := congrArg (embed c) he'
      rwa [back c i hi,back c j hj] at h
    between := by
      intro i j h
      have ha := hAdj (block i) rfl (hsame i j h).symm h
      exact (good (block i)).2.1 _ _ ha
    vertex_ne_mark := by
      intro i j h v hv
      have ha := hAdj (block i) rfl (hsame i j h).symm h
      exact (good (block i)).2.2.1 _ _ ha _
    marks_ne := by
      intro i j u v hij huv heq hne
      have hi : block i = block i := rfl
      have hj := (hsame i j hij).symm
      have hu := heq.symm
      have hv := (hsame u v huv).symm.trans hu
      exact (good (block i)).2.2.2.1 _ _ _ _ (hAdj _ hi hj hij) (hAdj _ hu hv huv)
        (hSym _ hi hj hu hv hne)
    pages := by
      intro i j u v hij huv heq hne ho
      have hi : block i = block i := rfl
      have hj := (hsame i j hij).symm
      have hu := heq.symm
      have hv := (hsame u v huv).symm.trans hu
      exact (good (block i)).2.2.2.2 _ _ _ _ (hAdj _ hi hj hij) (hAdj _ hu hv huv)
        (hSym _ hi hj hu hv hne) ho }
  exact marked_of_blocks G block L

theorem exact_universal : OneBendTarget.UniversalStatement := universal_of_integer_layouts
  (fun _ G h => marked_all_straight G h)

end MonotoneBook
