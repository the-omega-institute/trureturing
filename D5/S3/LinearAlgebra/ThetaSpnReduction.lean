/- GID: D5/S3/LinearAlgebra/ThetaSpnReduction
   generality: G
   mirror-B: D5/B/S3/LinearAlgebra/ThetaSpnReduction
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Reduce every finite ordinary subdivision of T5 to the normalized three-branch COP-to-SPN theorem. -/

import D5.S3.LinearAlgebra.ThetaPathReduction

/-!
# Four-path SPN reduction

UNCOMPILED source draft. The project imports use the proposed integration
locations of the existing copositive and graph-reduction draft dependencies.
The matrix reductions follow r16 §4, including the positive-edge lift, and
Shaked-Monderer, arXiv:1604.02172v3, Lemmas 3.3–3.7 and 8.1–8.3.
The full T5-subdivision question is Shaked-Monderer, COT 2025, Article 3,
p. 9. The body of DOI 10.1016/j.laa.2026.09.011 remains unread.
-/

open Matrix
open scoped BigOperators

namespace D5.S3.LinearAlgebra.Copositive

noncomputable section

universe u w

section PaddingMatrixBridge

variable {V : Type u} [Fintype V]

/-- The non-SPN split lift in the native once-subdivided vertex indexing.
The only changed old off-diagonal entries are the two copies of the subdivided
edge. The new vertex has exactly the two specified nonzero incident entries. -/
theorem pad_positive_edge {A : Matrix V V ℝ} (hA : COP A) (hn : ¬ SPN A)
    {u v : V} (huv : u ≠ v) (hpos : 0 < A u v) :
    ∃ B : Matrix (Option V) (Option V) ℝ, COP B ∧ ¬ SPN B ∧
      (∀ i j, i ≠ j → B (some i) (some j) = if s(i,j)=s(u,v) then 0 else A i j) ∧
      B none (some u) < 0 ∧ B none (some v)=A u v ∧
      (∀ i, i ≠ u → i ≠ v → B none (some i)=0) := by
  classical
  let ρ := {i : V // i ≠ u}
  let e := Equiv.optionSubtypeNe u
  let v' : ρ := ⟨v,huv.symm⟩
  let C := A.submatrix e e
  have hC : COP C := hA.submatrix e.toEmbedding
  have hnC : ¬ SPN C := by
    intro hc
    apply hn
    have heq : C.submatrix e.symm e.symm = A := by
      ext i j
      simp only [C,Matrix.submatrix_apply,Equiv.apply_symm_apply]
    exact heq ▸ hc.submatrix e.symm
  have hCv : 0 < C (some v') none := by
    change 0 < A v u
    rw [hA.isHermitian.isSymm.apply u v]
    exact hpos
  obtain ⟨D,hD,hnD,hnegative,hmove,hremove,hremain,hresidual⟩ :=
    exists_positive_edge_padding hC hnC v' hCv
  let F : Option V ≃ Option (Option ρ) := (Equiv.optionCongr e.symm).trans (Equiv.swap none (some none))
  have hFnone : F none=some none := by
    change Equiv.swap none (some none) none=some none
    exact Equiv.swap_apply_left _ _
  have hFu : F (some u)=none := by
    change Equiv.swap none (some none) (some (e.symm u))=none
    rw [Equiv.optionSubtypeNe_symm_self,Equiv.swap_apply_right]
  have hFother (i : V) (hi : i ≠ u) : F (some i)=some (some ⟨i,hi⟩) := by
    change Equiv.swap none (some none) (some (e.symm i))=some (some ⟨i,hi⟩)
    rw [Equiv.optionSubtypeNe_symm_of_ne hi]
    exact Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)
  let B := D.submatrix F F
  have hB : COP B := hD.submatrix F.toEmbedding
  have hnB : ¬ SPN B := by
    intro hb
    apply hnD
    have heq : B.submatrix F.symm F.symm = D := by
      ext i j
      simp only [B,Matrix.submatrix_apply,Equiv.apply_symm_apply]
    exact heq ▸ hb.submatrix F.symm
  have hOldU (j : V) (hj : j ≠ u) :
      B (some u) (some j)=if j=v then 0 else A u j := by
    change D (F (some u)) (F (some j)) = _
    rw [hFu,hFother j hj]
    by_cases hjv : j=v
    · subst j
      simpa [v'] using hremove
    · have hh : (⟨j,hj⟩ : ρ) ≠ v' := fun h => hjv (congrArg Subtype.val h)
      rw [if_neg hjv,(hremain _ hh).1]
      change A j u = A u j
      exact hA.isHermitian.isSymm.apply u j
  have hOld (i j : V) (hij : i ≠ j) :
      B (some i) (some j)=if s(i,j)=s(u,v) then 0 else A i j := by
    by_cases hi : i=u
    · subst i
      rw [hOldU j hij.symm]
      have iff' : s(u,j)=s(u,v) ↔ j=v := by simp [Sym2.eq_iff,huv]
      rw [iff']
    · by_cases hj : j=u
      · subst j
        rw [hB.isHermitian.isSymm.apply (some u) (some i),hOldU i hi]
        have iff' : s(i,u)=s(u,v) ↔ i=v := by simp [Sym2.eq_iff,huv,hi]
        rw [iff',hA.isHermitian.isSymm.apply u i]
      · change D (F (some i)) (F (some j)) = _
        rw [hFother i hi,hFother j hj]
        have he : (⟨i,hi⟩ : ρ) ≠ ⟨j,hj⟩ := fun h => hij (congrArg Subtype.val h)
        have hne : s(i,j) ≠ s(u,v) := by
          intro hh
          rcases Sym2.eq_iff.mp hh with ⟨hh,_⟩ | ⟨_,hh⟩
          · exact hi hh
          · exact hj hh
        rw [if_neg hne,hresidual _ _ he]
        rfl
  have hNu : B none (some u)<0 := by
    change D (F none) (F (some u)) < 0
    rw [hFnone,hFu,hD.isHermitian.isSymm.apply none (some none)]
    exact hnegative
  have hNv : B none (some v)=A u v := by
    change D (F none) (F (some v)) = _
    rw [hFnone,hFother v huv.symm]
    change D (some none) (some (some v')) = A u v
    rw [hmove]
    exact hA.isHermitian.isSymm.apply u v
  have hNother (i : V) (hi : i ≠ u) (hiv : i ≠ v) : B none (some i)=0 := by
    change D (F none) (F (some i))=0
    rw [hFnone,hFother i hi]
    exact (hremain ⟨i,hi⟩ (fun h => hiv (congrArg Subtype.val h))).2
  exact ⟨B,hB,hnB,hOld,hNu,hNv,hNother⟩

/-- Padding a positive graph edge produces a supported COP non-SPN matrix on
the native subdivision graph. -/
theorem pad_supported_positive_edge {G : SimpleGraph V} {A : Matrix V V ℝ}
    (hA : COP A) (hSupp : SupportedOn G A) (hn : ¬ SPN A)
    {u v : V} (huv : u ≠ v) (hpos : 0 < A u v) :
    ∃ B : Matrix (Option V) (Option V) ℝ,
      COP B ∧ ¬ SPN B ∧ SupportedOn (subdivideEdge G u v) B ∧
      (∀ i j, i ≠ j → B (some i) (some j) = if s(i,j)=s(u,v) then 0 else A i j) ∧
      B none (some u) < 0 ∧ B none (some v)=A u v ∧
      (∀ i, i ≠ u → i ≠ v → B none (some i)=0) := by
  classical
  obtain ⟨B,hB,hnB,hOld,hNu,hNv,hNother⟩ := pad_positive_edge hA hn huv hpos
  refine ⟨B,hB,hnB,?_,hOld,hNu,hNv,hNother⟩
  intro i j hij hnot
  cases i with
  | none =>
    cases j with
    | none => exact (hij rfl).elim
    | some j =>
      have hh : ¬ (j=u ∨ j=v) := hnot
      exact hNother j (fun h => hh (Or.inl h)) (fun h => hh (Or.inr h))
  | some i =>
    cases j with
    | none =>
      have hh : ¬ (i=u ∨ i=v) := hnot
      rw [← hB.isHermitian.isSymm.apply (some i) none]
      exact hNother i (fun h => hh (Or.inl h)) (fun h => hh (Or.inr h))
    | some j =>
      have hne : i ≠ j := fun h => hij (congrArg some h)
      rw [hOld i j hne]
      split
      · rfl
      · rename_i hneEdge
        exact hSupp i j hne (fun h => hnot ⟨h,hneEdge⟩)

end PaddingMatrixBridge

section PaddingInduction

open D5.S3.QuadraticForms.OrderedContactPsdCompletion

variable {V : Type u} [Fintype V]

private def positiveNeighbors (A : Matrix V V ℝ) (u : V) : Finset V := by
  classical
  exact Finset.univ.filter fun x => x ≠ u ∧ 0 < A u x

private theorem mem_positiveNeighbors {A : Matrix V V ℝ} {u x : V} :
    x ∈ positiveNeighbors A u ↔ x ≠ u ∧ 0 < A u x := by
  classical
  simp [positiveNeighbors]

/-- Count positive off-diagonal hub incidences, counting a positive hub edge
once at each hub. Every positive-edge padding at a hub strictly decreases this
finite measure, including when the padded edge directly joins the hubs. -/
def hubPositiveCount (A : Matrix V V ℝ) (u w : V) : ℕ :=
  (positiveNeighbors A u).card + (positiveNeighbors A w).card

private theorem pad_decreases_hubPositiveCount {A : Matrix V V ℝ} {B : Matrix (Option V) (Option V) ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) {u v w : V}
    (huv : u ≠ v) (huw : u ≠ w) (hpos : 0 < A u v)
    (hOld : ∀ i j, i ≠ j → B (some i) (some j) = if s(i,j)=s(u,v) then 0 else A i j)
    (hNu : B none (some u)<0) (hNv : B none (some v)=A u v)
    (hNother : ∀ i, i ≠ u → i ≠ v → B none (some i)=0) :
    hubPositiveCount B (some u) (some w) < hubPositiveCount A u w := by
  classical
  have hmemv : v ∈ positiveNeighbors A u := mem_positiveNeighbors.mpr ⟨huv.symm,hpos⟩
  have hcountU : positiveNeighbors B (some u) =
      ((positiveNeighbors A u).erase v).map Function.Embedding.some := by
    ext x
    cases x with
    | none =>
      have hn : B (some u) none < 0 := by
        rw [← hB.isSymm.apply (some u) none]
        exact hNu
      simp [mem_positiveNeighbors,not_lt_of_ge hn.le,Finset.mem_map]
    | some x =>
      by_cases hxu : x=u
      · subst x
        simp [mem_positiveNeighbors,Finset.mem_map]
      · rw [mem_positiveNeighbors,hOld _ _ hxu.symm]
        have he : s(u,x)=s(u,v) ↔ x=v := by simp [Sym2.eq_iff,huv]
        rw [he]
        simp [hxu,Finset.mem_map,mem_positiveNeighbors,Finset.mem_erase,and_comm,and_left_comm]
  have hU : (positiveNeighbors B (some u)).card + 1 = (positiveNeighbors A u).card := by
    rw [hcountU,Finset.card_map]
    exact Finset.card_erase_add_one hmemv
  have hW : (positiveNeighbors B (some w)).card = (positiveNeighbors A w).card := by
    by_cases hwv : w=v
    · subst w
      have hmemU : u ∈ positiveNeighbors A v := by
        apply mem_positiveNeighbors.mpr
        refine ⟨huv,?_⟩
        rw [hA.isSymm.apply u v]
        exact hpos
      have hEq : positiveNeighbors B (some v) =
          insert none (((positiveNeighbors A v).erase u).map Function.Embedding.some) := by
        ext x
        cases x with
        | none =>
          have hpos' : 0 < B (some v) none := by
            rw [← hB.isSymm.apply (some v) none,hNv]
            exact hpos
          simp [mem_positiveNeighbors,hpos']
        | some x =>
          by_cases hxv : x=v
          · subst x
            simp [mem_positiveNeighbors,Finset.mem_map]
          · rw [mem_positiveNeighbors,hOld _ _ hxv.symm]
            have he : s(v,x)=s(u,v) ↔ x=u := by simp [Sym2.eq_iff,huv]
            rw [he]
            simp [hxv,Finset.mem_map,Finset.mem_erase,mem_positiveNeighbors,and_comm,and_left_comm]
      have hnone : none ∉ (((positiveNeighbors A v).erase u).map Function.Embedding.some) := by
        simp [Finset.mem_map]
      rw [hEq,Finset.card_insert_of_notMem hnone,Finset.card_map]
      exact Finset.card_erase_add_one hmemU
    · have hEq : positiveNeighbors B (some w) =
          (positiveNeighbors A w).map Function.Embedding.some := by
        ext x
        cases x with
        | none =>
          have hz : B (some w) none=0 := by
            rw [← hB.isSymm.apply (some w) none]
            exact hNother w huw.symm hwv
          simp [mem_positiveNeighbors,hz,Finset.mem_map]
        | some x =>
          by_cases hxw : x=w
          · subst x
            simp [mem_positiveNeighbors,Finset.mem_map]
          · rw [mem_positiveNeighbors,hOld _ _ hxw.symm]
            have he : s(w,x) ≠ s(u,v) := by
              intro he
              rcases Sym2.eq_iff.mp he with ⟨hw,_⟩ | ⟨hw,_⟩
              · exact huw.symm hw
              · exact hwv hw
            simp [he,hxw,Finset.mem_map,mem_positiveNeighbors]
      rw [hEq,Finset.card_map]
  unfold hubPositiveCount
  omega

namespace FourPaths

/-- Full reduction for arbitrary signed realizations. First use strong
induction on positive hub incidences to pad every incident positive edge.
Then invoke the already established finite negative-row shortening induction.
The only mathematical input concerning the core is the normalized H3 theorem. -/
private theorem spn_theta_padding_induction
    (hCore : ∀ (r : ℝ) (c d t : Fin 3 → ℝ),
      0 < r → (∀ i, 0 < c i) → (∀ i, 0 < d i) → (∀ i, 0 < t i) →
      COP (branchMatrix r c d t) → SPN (branchMatrix r c d t)) (n : ℕ) :
    ∀ (V : Type u) [Fintype V] (G : SimpleGraph V) (s t : V) (P : FourPaths G s t)
      (A : Matrix V V ℝ), hubPositiveCount A s t=n → COP A → SupportedOn G A → SPN A := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V _ G s t P A hcount hA hSupp
    classical
    by_contra hn
    by_cases hHub : HubNonpositive A s t
    · exact hn (P.spn_of_nonpositive_hubs hCore hA hSupp hHub)
    · have hbad : (∃ x, x ≠ s ∧ 0 < A s x) ∨ (∃ x, x ≠ t ∧ 0 < A t x) := by
        unfold HubNonpositive at hHub
        push_neg at hHub
        exact hHub
      rcases hbad with ⟨x,hxs,hpos⟩ | ⟨x,hxt,hpos⟩
      · have hadj : G.Adj s x := by
          by_contra hnot
          exact hpos.ne' (hSupp s x hxs.symm hnot)
        obtain ⟨B,hB,hnB,hBs,hOld,hNu,hNv,hNother⟩ :=
          pad_supported_positive_edge hA hSupp hn hxs.symm hpos
        let Q := P.subdivide hadj
        have hlt : hubPositiveCount B (some s) (some t) < n := by
          rw [← hcount]
          exact pad_decreases_hubPositiveCount hA.isHermitian hB.isHermitian hxs.symm P.hubs_ne
            hpos hOld hNu hNv hNother
        exact hnB (ih _ hlt (Option V) (subdivideEdge G s x) (some s) (some t) Q B rfl hB hBs)
      · have hadj : G.Adj t x := by
          by_contra hnot
          exact hpos.ne' (hSupp t x hxt.symm hnot)
        obtain ⟨B,hB,hnB,hBs,hOld,hNu,hNv,hNother⟩ :=
          pad_supported_positive_edge hA hSupp hn hxt.symm hpos
        let Q := P.subdivide hadj
        have hlt' := pad_decreases_hubPositiveCount hA.isHermitian hB.isHermitian hxt.symm
          P.hubs_ne.symm hpos hOld hNu hNv hNother
        have hlt : hubPositiveCount B (some s) (some t) < n := by
          rw [← hcount]
          simpa [hubPositiveCount,add_comm] using hlt'
        exact hnB (ih _ hlt (Option V) (subdivideEdge G t x) (some s) (some t) Q B rfl hB hBs)

/-- Every finite simple graph presented by four internally disjoint paths is
SPN, conditional only on the normalized three-branch COP-to-SPN core. The
statement permits all finite path lengths, zeros on graph edges, arbitrary
nonnegative or non-strict COP boundaries, and arbitrary real matrix entries. -/
theorem spn_of_normalized_h3
    (hCore : ∀ (r : ℝ) (c d t : Fin 3 → ℝ),
      0 < r → (∀ i, 0 < c i) → (∀ i, 0 < d i) → (∀ i, 0 < t i) →
      COP (branchMatrix r c d t) → SPN (branchMatrix r c d t))
    {G : SimpleGraph V} {s t : V} (P : FourPaths G s t) : SPNGraph G := by
  intro A hSupp hA
  exact spn_theta_padding_induction hCore (hubPositiveCount A s t) V G s t P A rfl hA hSupp

end FourPaths

end PaddingInduction

section T5Family

open D5.S3.QuadraticForms.OrderedContactPsdCompletion

/-- The original five-vertex T5 graph, with hub vertices 0 and 1 and three
leaves 2, 3 and 4. It consists of three triangles sharing the hub edge. -/
def T5Graph : SimpleGraph (Fin 5) where
  Adj i j := i ≠ j ∧ (i.val < 2 ∨ j.val < 2)
  symm.symm _ _ h := ⟨h.1.symm,h.2.symm⟩
  loopless.irrefl _ h := h.1 rfl

private def T5Leaf (i : Fin 3) : Fin 5 := ⟨i.val+2,by omega⟩

private def T5Walk : Fin 4 → T5Graph.Walk 0 1 :=
  Fin.cases (.cons (by norm_num [T5Graph]) .nil) (fun i =>
    .cons (by
      change (0 : Fin 5) ≠ T5Leaf i ∧ ((0 : Fin 5).val<2 ∨ (T5Leaf i).val<2)
      refine ⟨?_,Or.inl (by decide)⟩
      intro h
      have hh := congrArg Fin.val h
      simp [T5Leaf] at hh <;> omega)
      (.cons (by
        change T5Leaf i ≠ (1 : Fin 5) ∧ ((T5Leaf i).val<2 ∨ (1 : Fin 5).val<2)
        refine ⟨?_,Or.inr (by decide)⟩
        intro h
        have hh := congrArg Fin.val h
        change i.val+2=1 at hh
        omega) .nil))

private def T5Path (i : Fin 4) : T5Graph.Path 0 1 :=
  ⟨T5Walk i,by fin_cases i <;> apply (SimpleGraph.Walk.isPath_def _).mpr <;> decide⟩

/-- The base T5 has four simple hub-to-hub paths of lengths 1,2,2,2. -/
def T5FourPaths : FourPaths T5Graph 0 1 := by
  refine ⟨by decide,T5Path,?_,?_,?_,?_⟩
  · intro x
    fin_cases x <;> decide
  · intro e he
    obtain ⟨i,j⟩ := e
    have hadj := SimpleGraph.mem_edgeSet.mp he
    fin_cases i <;> fin_cases j <;> simp [T5Graph] at hadj <;> decide
  · intro i j hij x hi hj
    fin_cases i <;> fin_cases j <;> fin_cases x <;> simp_all [T5Path,T5Walk,T5Leaf]
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [T5Path,T5Walk,T5Leaf,List.disjoint_left,Sym2.eq_iff]

namespace FourPaths

/-- Relabel a four-path graph by a vertex equivalence. -/
def relabel {V : Type u} {W : Type w}
    {G : SimpleGraph V} {s t : V} (P : FourPaths G s t) (e : V ≃ W) :
    FourPaths (G.map e) (e s) (e t) := by
  apply map_fourPaths P e e.surjective (e.injective.ne P.hubs_ne)
  · intro k a b ha hb hab he
    exact (hab (e.injective he)).elim
  · intro i j hij a b ha hb he
    have hh := e.injective he
    subst b
    exact (P.internal_disjoint i j hij a ha hb).imp (congrArg e) (congrArg e)
  · intro a b ha hb hnd he
    obtain ⟨x,y⟩ := a
    obtain ⟨x',y'⟩ := b
    have hh : s(e x,e y)=s(e x',e y') := by simpa using he
    rcases Sym2.eq_iff.mp hh with ⟨hx,hy⟩ | ⟨hx,hy⟩
    · exact Sym2.eq_iff.mpr (Or.inl ⟨e.injective hx,e.injective hy⟩)
    · exact Sym2.eq_iff.mpr (Or.inr ⟨e.injective hx,e.injective hy⟩)

end FourPaths

/-- Finite T5 subdivisions are generated by the base five-vertex graph,
arbitrary single-edge subdivisions and vertex relabelings. This is the exact
usual subdivision operation with a new vertex and no duplicated edges. -/
inductive T5Subdivision : {V : Type u} → SimpleGraph V → Prop where
  | base {V : Type u} (e : Fin 5 ≃ V) : T5Subdivision (T5Graph.map e)
  | subdivide {V : Type u} {G : SimpleGraph V} (h : T5Subdivision G)
      {u v : V} (he : G.Adj u v) : T5Subdivision (subdivideEdge G u v)
  | relabel {V W : Type u} {G : SimpleGraph V}
      (h : T5Subdivision G) (e : V ≃ W) : T5Subdivision (G.map e)

/-- Every graph obtained by finitely subdividing arbitrary original or
previously subdivided T5 edges has the four-path representation. -/
theorem T5Subdivision.fourPaths {V : Type u} {G : SimpleGraph V}
    (h : T5Subdivision G) : ∃ s t : V, Nonempty (FourPaths G s t) := by
  induction h with
  | base e => exact ⟨e 0,e 1,⟨T5FourPaths.relabel e⟩⟩
  | subdivide h he ih =>
    obtain ⟨s,t,⟨P⟩⟩ := ih
    exact ⟨some s,some t,⟨P.subdivide he⟩⟩
  | relabel h e ih =>
    obtain ⟨s,t,⟨P⟩⟩ := ih
    exact ⟨e s,e t,⟨P.relabel e⟩⟩

/-- The full all-finite-subdivisions target. The sole new core premise is the
normalized H3 theorem; the proof makes no assumptions on graph-edge weights. -/
theorem T5Subdivision.spn_of_h3
    (hCore : ∀ (r : ℝ) (c d t : Fin 3 → ℝ),
      0 < r → (∀ i, 0 < c i) → (∀ i, 0 < d i) → (∀ i, 0 < t i) →
      COP (branchMatrix r c d t) → SPN (branchMatrix r c d t))
    {V : Type u} [Fintype V] {G : SimpleGraph V} (hG : T5Subdivision G) : SPNGraph G := by
  obtain ⟨s,t,⟨P⟩⟩ := hG.fourPaths
  exact P.spn_of_normalized_h3 hCore

end T5Family

end

end D5.S3.LinearAlgebra.Copositive
