/- GID: D5/S3/LinearAlgebra/ThetaPathReduction
   generality: G
   mirror-B: D5/B/S3/LinearAlgebra/ThetaPathReduction
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Eliminate negative interior vertices and reduce padded four-path matrices to the terminal three-branch matrix. -/

import D5.S3.LinearAlgebra.ThetaSignedSchur
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Four-path shortening

UNCOMPILED source draft. The negative interior-vertex elimination is applied
on the actual quotient graph, and finite vertex cardinality is the induction
measure for padded paths.
-/

open Matrix
open scoped BigOperators

namespace D5.S3.LinearAlgebra.Copositive

noncomputable section

universe u w

section PathEliminationSites

variable {V : Type u} [Fintype V] {G : SimpleGraph V} {s t : V}

namespace FourPaths

variable (P : FourPaths G s t)

/-- Every interior vertex has exactly its predecessor and successor as graph
neighbors, even when another path is a direct hub edge. -/
theorem interior_neighbor_iff (k : Fin 4) {a : ℕ}
    (ha0 : 0 < a) (ha : a < (P.walk k).length) (w : V) :
    G.Adj ((P.walk k).getVert a) w ↔
      w = (P.walk k).getVert (a-1) ∨ w = (P.walk k).getVert (a+1) := by
  let p := P.walk k
  have hps : p.getVert a ≠ s := by
    intro h
    have h' := ((P.walk_isPath k).getVert_eq_start_iff ha.le).mp h
    omega
  have hpt : p.getVert a ≠ t := by
    intro h
    have h' := ((P.walk_isPath k).getVert_eq_end_iff ha.le).mp h
    omega
  constructor
  · intro hw
    obtain ⟨i, hi⟩ := P.edge_cover _ (SimpleGraph.mem_edgeSet.mpr hw)
    have hv : p.getVert a ∈ (P.walk i).support := (P.walk i).fst_mem_support_of_mem_edges hi
    have hik : i = k := by
      by_contra hne
      exact (P.internal_disjoint i k hne _ hv (p.getVert_mem_support a)).elim hps hpt
    subst i
    obtain ⟨j, hj, he⟩ := p.mk_mem_edges_iff_exists.mp hi
    have hinj := (P.walk_isPath k).getVert_injOn
    rcases Sym2.eq_iff.mp he with ⟨hja, hjw⟩ | ⟨hjw, hja⟩
    · have hidx : j = a := hinj hj.le ha.le hja
      subst j
      exact Or.inr hjw.symm
    · have hidx : j+1 = a := hinj (by omega) ha.le hja
      have hja' : j = a-1 := by omega
      rw [hja'] at hjw
      exact Or.inl hjw.symm
  · rintro (rfl | rfl)
    · have h := (p.adj_getVert_succ (i := a-1) (by omega)).symm
      simpa only [show a-1+1 = a by omega] using h
    · exact p.adj_getVert_succ ha

/-- The two neighbors of an interior vertex are nonadjacent whenever the path
has length at least three. For a length-two path the same holds when there is
no direct hub edge, which is the condition obtained after padding any direct
positive hub edge. -/
theorem shortcut_nonedge (k : Fin 4) {a : ℕ}
    (ha0 : 0 < a) (ha : a < (P.walk k).length)
    (hlong : 2 < (P.walk k).length ∨ ¬ G.Adj s t) :
    ¬ G.Adj ((P.walk k).getVert (a-1)) ((P.walk k).getVert (a+1)) := by
  let p := P.walk k
  intro hn
  have hp := (P.walk_isPath k).getVert_injOn
  by_cases hleft : 1 < a
  · have hn' := (P.interior_neighbor_iff k (a := a-1) (by omega) (by omega)
      (p.getVert (a+1))).mp hn
    rcases hn' with he | he
    · have hh := hp (show a+1 ≤ p.length by omega) (show a-1-1 ≤ p.length by omega) he
      omega
    · have hh := hp (show a+1 ≤ p.length by omega) (show a-1+1 ≤ p.length by omega) he
      omega
  · by_cases hright : a+1 < p.length
    · have hn' := (P.interior_neighbor_iff k (a := a+1) (by omega) hright
        (p.getVert (a-1))).mp hn.symm
      rcases hn' with he | he
      · have hh := hp (show a-1 ≤ p.length by omega) (show a+1-1 ≤ p.length by omega) he
        omega
      · have hh := hp (show a-1 ≤ p.length by omega) (show a+1+1 ≤ p.length by omega) he
        omega
    · have ha1 : a=1 := by omega
      have hl2 : p.length=2 := by omega
      have huv : G.Adj s t := by
        rw [ha1, Nat.reduceSubDiff, SimpleGraph.Walk.getVert_zero] at hn
        have he : p.getVert 2 = t := by rw [← hl2, SimpleGraph.Walk.getVert_length]
        simpa only [Nat.reduceAdd, he] using hn
      exact hlong.elim (fun h => by omega) (fun h => h huv)

/-- A pair of consecutive negative entries permits the actual degree-two Schur
elimination on its interior coordinate, with unchanged other off-diagonal
entries. This uses the four-path neighbor theorem and the no-shortcut condition. -/
theorem eliminate_on_path {A : Matrix V V ℝ} (hA : COP A)
    (hSupp : SupportedOn G A) (k : Fin 4) {a : ℕ}
    (ha0 : 0 < a) (ha : a < (P.walk k).length)
    (hlong : 2 < (P.walk k).length ∨ ¬ G.Adj s t)
    (hleft : A ((P.walk k).getVert (a-1)) ((P.walk k).getVert a) < 0)
    (hright : A ((P.walk k).getVert a) ((P.walk k).getVert (a+1)) < 0) :
    let p := P.walk k
    let r := p.getVert a
    let l := p.getVert (a-1)
    let q := p.getVert (a+1)
    let S := eliminateVertex A r
    COP S ∧ (SPN S → SPN A) ∧
      (∀ (i j : {v // v ≠ r}), i.val = l → j.val = q → S i j < 0) ∧
      (∀ i j : {v // v ≠ r}, i ≠ j →
        ¬ ((i.val = l ∧ j.val = q) ∨ (i.val = q ∧ j.val = l)) → S i j = A i.val j.val) := by
  let p := P.walk k
  let r := p.getVert a
  let l := p.getVert (a-1)
  let q := p.getVert (a+1)
  have hp := (P.walk_isPath k).getVert_injOn
  have hlr : l ≠ r := by
    intro hh
    have he := hp (show a-1 ≤ p.length by omega) ha.le hh
    omega
  have hqr : q ≠ r := by
    intro hh
    have he := hp (show a+1 ≤ p.length by omega) ha.le hh
    omega
  have hlq : l ≠ q := by
    intro hh
    have he := hp (show a-1 ≤ p.length by omega) (show a+1 ≤ p.length by omega) hh
    omega
  have hzero : A l q = 0 := hSupp l q hlq (P.shortcut_nonedge k ha0 ha hlong)
  have hqr' : A q r < 0 := by
    rw [hA.isHermitian.isSymm.apply r q]
    exact hright
  have hrow (i : V) (hi : i ≠ r) (hil : i ≠ l) (hiq : i ≠ q) : A i r = 0 := by
    apply hSupp i r hi
    intro hadj
    exact ((P.interior_neighbor_iff k ha0 ha i).mp hadj.symm).elim hil hiq
  obtain ⟨hs, hrestore, hnew, hsame⟩ :=
    eliminate_negative_degree_two hA hlr hqr hlq hleft hqr' hzero hrow
  refine ⟨hs, hrestore, ?_, hsame⟩
  intro i j hi hj
  have heqi : i = ⟨l, hlr⟩ := Subtype.ext hi
  have heqj : j = ⟨q, hqr⟩ := Subtype.ext hj
  simpa only [heqi, heqj] using hnew

/-- A path with all negative edges and length greater than one supplies an
interior vertex between two negative edges. -/
theorem negative_pair_on_long_negative_path {A : Matrix V V ℝ} (k : Fin 4)
    (hL : 1 < (P.walk k).length)
    (hneg : ∀ a < (P.walk k).length,
      A ((P.walk k).getVert a) ((P.walk k).getVert (a+1)) < 0) :
    ∃ a : ℕ, 0 < a ∧ a < (P.walk k).length ∧
      A ((P.walk k).getVert (a-1)) ((P.walk k).getVert a) < 0 ∧
      A ((P.walk k).getVert a) ((P.walk k).getVert (a+1)) < 0 := by
  refine ⟨1, by decide, hL, ?_, ?_⟩
  · simpa using hneg 0 (by omega)
  · exact hneg 1 hL

/-- Once the positive position is separated from both hubs, any length greater
than three leaves a pair of consecutive negative edges. -/
theorem negative_pair_on_long_positive_path {A : Matrix V V ℝ} (k : Fin 4) {q : ℕ}
    (hL : 3 < (P.walk k).length) (hq0 : 0 < q) (hq : q+1 < (P.walk k).length)
    (hneg : ∀ a < (P.walk k).length, a ≠ q →
      A ((P.walk k).getVert a) ((P.walk k).getVert (a+1)) < 0) :
    ∃ a : ℕ, 0 < a ∧ a < (P.walk k).length ∧
      A ((P.walk k).getVert (a-1)) ((P.walk k).getVert a) < 0 ∧
      A ((P.walk k).getVert a) ((P.walk k).getVert (a+1)) < 0 := by
  by_cases hq1 : 1 < q
  · refine ⟨1, by decide, by omega, ?_, ?_⟩
    · simpa using hneg 0 (by omega) (by omega)
    · exact hneg 1 (by omega) (by omega)
  · have hq1' : q=1 := by omega
    refine ⟨3, by decide, by omega, ?_, ?_⟩
    · simpa using hneg 2 (by omega) (by omega)
    · exact hneg 3 (by omega) (by omega)

end FourPaths

end PathEliminationSites

section TerminalTheta

open D5.S3.QuadraticForms.OrderedContactPsdCompletion
open BranchVertex

variable {V : Type u} [Fintype V] {G : SimpleGraph V} {s t : V}

namespace FourPaths

/-- In the terminal length configuration, the native four-path representation
has exactly the H3 vertices and signed support. This proves the terminal
matrix step conditional on the normalized H3 theorem, including the recovery
of the matrix on its original vertex type. -/
theorem spn_terminal_theta (P : FourPaths G s t) (k : Fin 4)
    (hbaseLen : (P.walk k).length = 1)
    (hbranchLen : ∀ l : Fin 4, l ≠ k → (P.walk l).length = 3)
    (hCore : ∀ (r : ℝ) (c d t' : Fin 3 → ℝ),
      0 < r → (∀ i, 0 < c i) → (∀ i, 0 < d i) → (∀ i, 0 < t' i) →
      COP (branchMatrix r c d t') → SPN (branchMatrix r c d t'))
    {A : Matrix V V ℝ} (hA : COP A) (hSupp : SupportedOn G A)
    (hbase : A ((P.walk k).getVert 0) ((P.walk k).getVert 1) < 0)
    (hleft : ∀ l : Fin 4, l ≠ k → A ((P.walk l).getVert 0) ((P.walk l).getVert 1) < 0)
    (hmiddle : ∀ l : Fin 4, l ≠ k → 0 < A ((P.walk l).getVert 1) ((P.walk l).getVert 2))
    (hright : ∀ l : Fin 4, l ≠ k → A ((P.walk l).getVert 2) ((P.walk l).getVert 3) < 0) :
    SPN A := by
  classical
  let q : Fin 3 ≃ {l : Fin 4 // l ≠ k} := finSuccAboveEquiv k
  let g : Fin 3 → Fin 4 := fun i => (q i).val
  have hg (i : Fin 3) : g i ≠ k := (q i).property
  have hgInj : Function.Injective g := fun i j h => q.injective (Subtype.ext h)
  have hL (i : Fin 3) : (P.walk (g i)).length = 3 := hbranchLen _ (hg i)
  let f : BranchVertex → V
    | u => s
    | v => t
    | x i => (P.walk (g i)).getVert 1
    | y i => (P.walk (g i)).getVert 2
  have hnotU (i : Fin 3) (a : ℕ) (ha : 0 < a) (hb : a < 3) :
      (P.walk (g i)).getVert a ≠ s := by
    intro he
    have hbound : a ≤ (P.walk (g i)).length := by rw [hL]; omega
    have hzero := ((P.walk_isPath (g i)).getVert_eq_start_iff hbound).mp he
    omega
  have hnotV (i : Fin 3) (a : ℕ) (ha : 0 < a) (hb : a < 3) :
      (P.walk (g i)).getVert a ≠ t := by
    intro he
    have hbound : a ≤ (P.walk (g i)).length := by rw [hL]; omega
    have hlast := ((P.walk_isPath (g i)).getVert_eq_end_iff hbound).mp he
    rw [hL] at hlast
    omega
  have hint (i j : Fin 3) (a b : ℕ) (ha : 0 < a) (hal : a < 3)
      (hb : 0 < b) (hbl : b < 3)
      (he : (P.walk (g i)).getVert a = (P.walk (g j)).getVert b) : i = j ∧ a = b := by
    have hij : i = j := by
      by_contra hne
      have hmem := (P.walk (g i)).getVert_mem_support a
      have hmem' : (P.walk (g i)).getVert a ∈ (P.walk (g j)).support :=
        he.symm ▸ (P.walk (g j)).getVert_mem_support b
      have hor := P.internal_disjoint _ _ (hgInj.ne hne) _ hmem hmem'
      exact hor.elim (hnotU i a ha hal) (hnotV i a ha hal)
    subst j
    have haa : a ≤ (P.walk (g i)).length := by rw [hL]; omega
    have hbb : b ≤ (P.walk (g i)).length := by rw [hL]; omega
    exact ⟨rfl, (P.walk_isPath (g i)).getVert_injOn haa hbb he⟩
  have hfInj : Function.Injective f := by
    intro a b hab
    cases a with
    | u =>
      cases b with
      | u => rfl
      | v => exact (P.hubs_ne hab).elim
      | x j => exact (hnotU j 1 (by decide) (by decide) hab.symm).elim
      | y j => exact (hnotU j 2 (by decide) (by decide) hab.symm).elim
    | v =>
      cases b with
      | u => exact (P.hubs_ne hab.symm).elim
      | v => rfl
      | x j => exact (hnotV j 1 (by decide) (by decide) hab.symm).elim
      | y j => exact (hnotV j 2 (by decide) (by decide) hab.symm).elim
    | x i =>
      cases b with
      | u => exact (hnotU i 1 (by decide) (by decide) hab).elim
      | v => exact (hnotV i 1 (by decide) (by decide) hab).elim
      | x j => exact congrArg x (hint i j 1 1 (by decide) (by decide) (by decide) (by decide) hab).1
      | y j => exact (by
          have h := (hint i j 1 2 (by decide) (by decide) (by decide) (by decide) hab).2
          omega)
    | y i =>
      cases b with
      | u => exact (hnotU i 2 (by decide) (by decide) hab).elim
      | v => exact (hnotV i 2 (by decide) (by decide) hab).elim
      | x j => exact (by
          have h := (hint i j 2 1 (by decide) (by decide) (by decide) (by decide) hab).2
          omega)
      | y j => exact congrArg y (hint i j 2 2 (by decide) (by decide) (by decide) (by decide) hab).1
  have hfSurj : Function.Surjective f := by
    intro w
    obtain ⟨l, hl⟩ := P.vertex_cover w
    obtain ⟨a, ha, hbound⟩ := (P.walk l).mem_support_iff_exists_getVert.mp hl
    by_cases hzero : a = 0
    · refine ⟨u, ?_⟩
      simpa [f, hzero] using ha.symm
    by_cases hlast : a = (P.walk l).length
    · refine ⟨v, ?_⟩
      simpa [f, hlast] using ha.symm
    have hlk : l ≠ k := by
      intro he
      subst l
      rw [hbaseLen] at hbound hlast
      omega
    let i := q.symm ⟨l, hlk⟩
    have hei : g i = l := congrArg Subtype.val (q.apply_symm_apply ⟨l, hlk⟩)
    have hl3 := hbranchLen l hlk
    have hor : a = 1 ∨ a = 2 := by omega
    rcases hor with h | h
    · refine ⟨x i, ?_⟩
      simpa [f, hei, h] using ha.symm
    · refine ⟨y i, ?_⟩
      simpa [f, hei, h] using ha.symm
  let e : BranchVertex ≃ V := Equiv.ofBijective f ⟨hfInj,hfSurj⟩
  let B : Matrix BranchVertex BranchVertex ℝ := A.submatrix e e
  have hB : COP B := hA.submatrix e.toEmbedding
  have hbaseEnd : (P.walk k).getVert 1 = t := by rw [← hbaseLen, SimpleGraph.Walk.getVert_length]
  have hbranchEnd (l : Fin 4) (hl : l ≠ k) : (P.walk l).getVert 3 = t := by
    rw [← hbranchLen l hl, SimpleGraph.Walk.getVert_length]
  let template := branchMatrix 1 (fun _ => 1) (fun _ => 1) (fun _ => 1)
  have htempSymm (a b : BranchVertex) : template a b = template b a := by
    cases a <;> cases b <;> simp [template, branchMatrix, eq_comm]
  have hcoverEdge (a b : V) (hab : G.Adj a b) :
      ∃ p q' : BranchVertex, template p q' ≠ 0 ∧ s(f p, f q') = s(a,b) := by
    obtain ⟨l, hl⟩ := P.edge_cover _ (SimpleGraph.mem_edgeSet.mpr hab)
    obtain ⟨j,hj,he⟩ := (P.walk l).mk_mem_edges_iff_exists.mp hl
    by_cases hlk : l=k
    · subst l
      have hj0 : j=0 := by omega
      subst j
      refine ⟨u,v,by norm_num [template,branchMatrix],?_⟩
      simpa [f,hbaseEnd] using he
    · let i := q.symm ⟨l,hlk⟩
      have hei : g i = l := congrArg Subtype.val (q.apply_symm_apply ⟨l,hlk⟩)
      have hl3 := hbranchLen l hlk
      have hor : j=0 ∨ j=1 ∨ j=2 := by omega
      rcases hor with rfl | rfl | rfl
      · refine ⟨u,x i,by norm_num [template,branchMatrix],?_⟩
        simpa [f,hei] using he
      · refine ⟨x i,y i,by norm_num [template,branchMatrix],?_⟩
        simpa [f,hei] using he
      · refine ⟨y i,v,by norm_num [template,branchMatrix],?_⟩
        simpa [f,hei,hbranchEnd l hlk] using he
  have hsigns : H3Signs B := by
    refine ⟨?_,?_,?_,?_,?_⟩
    · change A s t < 0
      simpa [hbaseEnd] using hbase
    · intro i
      change A s ((P.walk (g i)).getVert 1) < 0
      simpa using hleft (g i) (hg i)
    · intro i
      change A t ((P.walk (g i)).getVert 2) < 0
      rw [← hA.isHermitian.isSymm.apply ((P.walk (g i)).getVert 2) t]
      simpa [hbranchEnd (g i) (hg i)] using hright (g i) (hg i)
    · intro i
      exact hmiddle (g i) (hg i)
    · intro a b hab hz
      change A (f a) (f b) = 0
      apply hSupp _ _ (hfInj.ne hab)
      intro hadj
      obtain ⟨p,q',hpq,he⟩ := hcoverEdge _ _ hadj
      rcases Sym2.eq_iff.mp he with ⟨hpa,hqb⟩ | ⟨hpb,hqa⟩
      · exact hpq (by rw [hfInj hpa,hfInj hqb]; exact hz)
      · exact hpq (by rw [hfInj hpb,hfInj hqa,htempSymm]; exact hz)
  have hsp : SPN B := spn_of_h3_signs hCore hB hsigns
  have heq : B.submatrix e.symm e.symm = A := by
    ext i j
    simp only [B, Matrix.submatrix_apply, Equiv.apply_symm_apply]
  exact heq ▸ hsp.submatrix e.symm

end FourPaths

end TerminalTheta

section ShortenTheta

variable {V : Type u} [Fintype V] {G : SimpleGraph V} {s t : V}

/-- Contract a removed vertex to its retained neighbor on the complement type. -/
private def eraseTo [DecidableEq V] (r l : V) (hlr : l ≠ r) : V → {x // x ≠ r} :=
  fun x => if h : x=r then ⟨l,hlr⟩ else ⟨x,h⟩

private theorem eraseTo_eq_cases [DecidableEq V] {r l : V} (hlr : l ≠ r) {x y : V}
    (h : eraseTo r l hlr x = eraseTo r l hlr y) :
    x=y ∨ (x=r ∧ y=l) ∨ (x=l ∧ y=r) := by
  by_cases hx : x=r <;> by_cases hy : y=r
  · exact Or.inl (hx.trans hy.symm)
  · have he : l=y := congrArg Subtype.val (by simpa [eraseTo,hx,hy] using h)
    exact Or.inr (Or.inl ⟨hx,he.symm⟩)
  · have he : x=l := congrArg Subtype.val (by simpa [eraseTo,hx,hy] using h)
    exact Or.inr (Or.inr ⟨he,hy⟩)
  · exact Or.inl (congrArg Subtype.val (by simpa [eraseTo,hx,hy] using h))

namespace FourPaths

/-- The exact one-step shortening of a native four-path representation. The
quotient merges the interior vertex with its predecessor and introduces the
edge to its successor. The no-shortcut condition ensures that no other edge
is merged. -/
theorem contract_interior (P : FourPaths G s t) (k : Fin 4) {a : ℕ}
    (ha0 : 0 < a) (ha : a < (P.walk k).length)
    (hlong : 2 < (P.walk k).length ∨ ¬ G.Adj s t) :
    ∃ (r l : V) (hlr : l ≠ r), r = (P.walk k).getVert a ∧ l = (P.walk k).getVert (a-1) ∧
      ∃ f : V → {x // x ≠ r},
        (∀ x, x ≠ r → (f x).val=x) ∧ f r=f l ∧
        Nonempty (FourPaths (G.map f) (f s) (f t)) := by
  classical
  let p := P.walk k
  let r := p.getVert a
  let l := p.getVert (a-1)
  let q := p.getVert (a+1)
  have hp := (P.walk_isPath k).getVert_injOn
  have hlr : l ≠ r := by
    intro he
    have hh := hp (show a-1 ≤ p.length by omega) ha.le he
    omega
  have hqr : q ≠ r := by
    intro he
    have hh := hp (show a+1 ≤ p.length by omega) ha.le he
    omega
  have hrs : r ≠ s := by
    intro he
    have hh := ((P.walk_isPath k).getVert_eq_start_iff ha.le).mp he
    omega
  have hrt : r ≠ t := by
    intro he
    have hh := ((P.walk_isPath k).getVert_eq_end_iff ha.le).mp he
    omega
  have hlqNonedge : ¬ G.Adj l q := P.shortcut_nonedge k ha0 ha hlong
  have hnoCommon (x : V) (hrx : G.Adj r x) (hlx : G.Adj l x) : False := by
    rcases (P.interior_neighbor_iff k ha0 ha x).mp hrx with rfl | rfl
    · exact hlx.ne rfl
    · exact hlqNonedge hlx
  let f := eraseTo r l hlr
  have hfval (x : V) (hx : x ≠ r) : (f x).val=x := by simp [f,eraseTo,hx]
  have hfr : f r=f l := by simp [f,eraseTo,hlr]
  have hfSurj : Function.Surjective f := by
    intro x
    exact ⟨x.val,Subtype.ext (hfval _ x.property)⟩
  have hhubs : f s ≠ f t := by
    intro he
    apply P.hubs_ne
    have hh := congrArg Subtype.val he
    rwa [hfval _ hrs.symm,hfval _ hrt.symm] at hh
  have hcollision {x y : V} (h : f x=f y) := eraseTo_eq_cases hlr h
  have hpathR (i : Fin 4) (hi : r ∈ (P.walk i).support) : i=k := by
    by_contra hik
    exact (P.internal_disjoint i k hik r hi (p.getVert_mem_support a)).elim hrs hrt
  have hlmem : l ∈ p.support := p.getVert_mem_support (a-1)
  have hcollapsed : s(r,l) ∈ p.edges := by
    apply p.mk_mem_edges_iff_exists.mpr
    refine ⟨a-1,by omega,?_⟩
    rw [show a-1+1=a by omega]
    exact Sym2.eq_swap
  have hpath (i : Fin 4) (x y : V) (hx : x ∈ (P.walk i).support)
      (hy : y ∈ (P.walk i).support) (hne : x ≠ y) (he : f x=f y) : s(x,y) ∈ (P.walk i).edges := by
    rcases hcollision he with h | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact (hne h).elim
    · rw [hpathR i hx]
      exact hcollapsed
    · rw [hpathR i hy,Sym2.eq_swap]
      exact hcollapsed
  have hint (i j : Fin 4) (hij : i ≠ j) (x y : V)
      (hx : x ∈ (P.walk i).support) (hy : y ∈ (P.walk j).support) (he : f x=f y) :
      f x=f s ∨ f x=f t := by
    rcases hcollision he with rfl | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact (P.internal_disjoint i j hij x hx hy).imp (congrArg f) (congrArg f)
    · have hi := hpathR i hx
      have hjk : k ≠ j := hi ▸ hij
      rw [hfr]
      exact (P.internal_disjoint k j hjk l hlmem hy).imp (congrArg f) (congrArg f)
    · have hj := hpathR j hy
      have hik : i ≠ k := hj ▸ hij
      exact (P.internal_disjoint i k hik l hx hlmem).imp (congrArg f) (congrArg f)
  have hordered (x y x' y' : V) (hxy : G.Adj x y) (hx'y' : G.Adj x' y')
      (hnd : f x ≠ f y) (hx : f x=f x') (hy : f y=f y') : s(x,y)=s(x',y') := by
    rcases hcollision hx with rfl | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · rcases hcollision hy with rfl | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · rfl
      · exact (hnoCommon x hxy.symm hx'y'.symm).elim
      · exact (hnoCommon x hx'y'.symm hxy.symm).elim
    · rcases hcollision hy with rfl | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact (hnoCommon y hxy hx'y').elim
      · exact (hnd rfl).elim
      · exact (hnd hfr).elim
    · rcases hcollision hy with rfl | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact (hnoCommon y hx'y' hxy).elim
      · exact (hnd hfr.symm).elim
      · exact (hnd rfl).elim
  have hedge (e e' : Sym2 V) (he : e ∈ G.edgeSet) (he' : e' ∈ G.edgeSet)
      (hnd : ¬ (e.map f).IsDiag) (heq : e.map f=e'.map f) : e=e' := by
    obtain ⟨x,y⟩ := e
    obtain ⟨x',y'⟩ := e'
    have hxy := SimpleGraph.mem_edgeSet.mp he
    have hxy' := SimpleGraph.mem_edgeSet.mp he'
    have hnon : f x ≠ f y := by simpa using hnd
    have hh : s(f x,f y)=s(f x',f y') := by simpa using heq
    rcases Sym2.eq_iff.mp hh with ⟨hx,hy⟩ | ⟨hx,hy⟩
    · exact hordered x y x' y' hxy hxy' hnon hx hy
    · exact (hordered x y y' x' hxy hxy'.symm hnon hx hy).trans Sym2.eq_swap
  exact ⟨r,l,hlr,rfl,rfl,f,hfval,hfr,⟨map_fourPaths P f hfSurj hhubs hpath hint hedge⟩⟩

end FourPaths

end ShortenTheta

section ShorteningInduction

open D5.S3.QuadraticForms.OrderedContactPsdCompletion

variable {V : Type u} [Fintype V]

/-- Both hub rows lack strictly positive off-diagonal entries. Padding incident
positive edges establishes this sign condition before reducing negative paths. -/
def HubNonpositive (A : Matrix V V ℝ) (s t : V) : Prop :=
  (∀ x, x ≠ s → A s x ≤ 0) ∧ (∀ x, x ≠ t → A t x ≤ 0)

namespace FourPaths

variable {G : SimpleGraph V} {s t : V}

/-- Realize the Schur-complement matrix on the contracted four-path graph,
including the unchanged supported entries and the new strictly negative edge. -/
theorem shorten_counterexample (P : FourPaths G s t) {A : Matrix V V ℝ}
    (hA : COP A) (hSupp : SupportedOn G A) (hn : ¬ SPN A)
    (hHub : HubNonpositive A s t) (k : Fin 4) {a : ℕ}
    (ha0 : 0 < a) (ha : a < (P.walk k).length)
    (hlong : 2 < (P.walk k).length ∨ ¬ G.Adj s t)
    (hleft : A ((P.walk k).getVert (a-1)) ((P.walk k).getVert a) < 0)
    (hright : A ((P.walk k).getVert a) ((P.walk k).getVert (a+1)) < 0) :
    ∃ (r : V) (f : V → {x // x ≠ r}),
      Nonempty (FourPaths (G.map f) (f s) (f t)) ∧
      COP (eliminateVertex A r) ∧ ¬ SPN (eliminateVertex A r) ∧
      SupportedOn (G.map f) (eliminateVertex A r) ∧
      HubNonpositive (eliminateVertex A r) (f s) (f t) := by
  classical
  obtain ⟨r,l,hlr,hr,hl,f,hf,hfr,⟨Q⟩⟩ := P.contract_interior k ha0 ha hlong
  subst r
  subst l
  let p := P.walk k
  let q := p.getVert (a+1)
  let r := p.getVert a
  let l := p.getVert (a-1)
  let S := eliminateVertex A r
  have hqr : q ≠ r := by
    intro he
    have hh := (P.walk_isPath k).getVert_injOn (show a+1 ≤ p.length by omega) ha.le he
    omega
  have hrs : r ≠ s := by
    intro he
    have hh := ((P.walk_isPath k).getVert_eq_start_iff ha.le).mp he
    omega
  have hrt : r ≠ t := by
    intro he
    have hh := ((P.walk_isPath k).getVert_eq_end_iff ha.le).mp he
    omega
  obtain ⟨hS,hrestore,hnew,hsame⟩ := P.eliminate_on_path hA hSupp k ha0 ha hlong hleft hright
  have hnewrev (i j : {x // x ≠ r}) (hi : i.val=q) (hj : j.val=l) : S i j < 0 := by
    rw [← hS.isHermitian.isSymm.apply i j]
    exact hnew j i hj hi
  have hold (i : {x // x ≠ r}) : f i.val=i := Subtype.ext (hf _ i.property)
  have hnewadj : (G.map f).Adj ⟨l,hlr⟩ ⟨q,hqr⟩ := by
    have hrq : G.Adj r q := p.adj_getVert_succ ha
    have hlq : l ≠ q := by
      intro he
      have hh := (P.walk_isPath k).getVert_injOn (show a-1 ≤ p.length by omega)
        (show a+1 ≤ p.length by omega) he
      omega
    have hfl : f r=⟨l,hlr⟩ := hfr.trans (hold ⟨l,hlr⟩)
    have hfq : f q=⟨q,hqr⟩ := hold ⟨q,hqr⟩
    apply (SimpleGraph.map_adj' f G _ _).mpr
    exact ⟨fun he => hlq (congrArg Subtype.val he),r,q,hrq,hfl,hfq⟩
  have hSuppS : SupportedOn (G.map f) S := by
    intro i j hij hnG
    have hnotPairs : ¬ ((i.val=l ∧ j.val=q) ∨ (i.val=q ∧ j.val=l)) := by
      rintro (⟨hi,hj⟩ | ⟨hi,hj⟩)
      · have hi' : i = ⟨l,hlr⟩ := Subtype.ext hi
        have hj' : j = ⟨q,hqr⟩ := Subtype.ext hj
        exact hnG (by rw [hi',hj']; exact hnewadj)
      · have hi' : i = ⟨q,hqr⟩ := Subtype.ext hi
        have hj' : j = ⟨l,hlr⟩ := Subtype.ext hj
        exact hnG (by rw [hi',hj']; exact hnewadj.symm)
    rw [hsame i j hij hnotPairs]
    apply hSupp _ _ (fun he => hij (Subtype.ext he))
    intro hadj
    apply hnG
    rw [← hold i,← hold j]
    exact SimpleGraph.map_adj_apply' hadj (by rw [hold i,hold j]; exact hij)
  have hHubS : HubNonpositive S (f s) (f t) := by
    constructor
    · intro x hx
      by_cases hpair : (f s).val=l ∧ x.val=q ∨ (f s).val=q ∧ x.val=l
      · rcases hpair with ⟨hi,hj⟩ | ⟨hi,hj⟩
        · exact (hnew _ _ hi hj).le
        · exact (hnewrev _ _ hi hj).le
      · rw [hsame _ _ hx.symm hpair,hf s hrs.symm]
        apply hHub.1
        intro he
        exact hx (Subtype.ext (he.trans (hf s hrs.symm).symm))
    · intro x hx
      by_cases hpair : (f t).val=l ∧ x.val=q ∨ (f t).val=q ∧ x.val=l
      · rcases hpair with ⟨hi,hj⟩ | ⟨hi,hj⟩
        · exact (hnew _ _ hi hj).le
        · exact (hnewrev _ _ hi hj).le
      · rw [hsame _ _ hx.symm hpair,hf t hrt.symm]
        apply hHub.2
        intro he
        exact hx (Subtype.ext (he.trans (hf t hrt.symm).symm))
  exact ⟨r,f,⟨Q⟩,hS,fun hsp => hn (hrestore hsp),hSuppS,hHubS⟩

/-- A normalized H3 theorem gives SPN for every finite four-path realization
with no positive incident hub edge. The strong induction eliminates a
strictly interior negative degree-two vertex whenever the lengths exceed
one negative base edge and three length-three signed branches. -/
private theorem spn_padded_theta_induction
    (hCore : ∀ (r : ℝ) (c d t : Fin 3 → ℝ),
      0 < r → (∀ i, 0 < c i) → (∀ i, 0 < d i) → (∀ i, 0 < t i) →
      COP (branchMatrix r c d t) → SPN (branchMatrix r c d t)) (n : ℕ) :
    ∀ (V : Type u) [Fintype V] (G : SimpleGraph V) (s t : V) (P : FourPaths G s t)
      (A : Matrix V V ℝ), Fintype.card V=n → COP A → SupportedOn G A →
      HubNonpositive A s t → SPN A := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V _ G s t P A hcard hA hSupp hHub
    classical
    by_contra hn
    obtain ⟨k,hneg,hbranches⟩ := P.signed_path_distribution_of_not_spn hA hSupp hn
    have hMiddle (i : Fin 4) (hi : i ≠ k) : ∃ q < (P.walk i).length,
        0 < q ∧ q+1 < (P.walk i).length ∧
        0 < A ((P.walk i).getVert q) ((P.walk i).getVert (q+1)) ∧
        ∀ b < (P.walk i).length, b ≠ q →
          A ((P.walk i).getVert b) ((P.walk i).getVert (b+1)) < 0 := by
      obtain ⟨q,hq,hpos,hother⟩ := hbranches i hi
      have hq0 : 0 < q := by
        by_contra h
        have hqz : q=0 := by omega
        subst q
        have he : (P.walk i).getVert (0+1) ≠ s := by
          simpa using ((P.walk i).adj_getVert_succ hq).ne.symm
        exact (not_lt_of_ge (hHub.1 _ he)) (by simpa using hpos)
      have hq' : q+1 < (P.walk i).length := by
        by_contra hh
        have hqEnd : q+1=(P.walk i).length := by omega
        have ht : (P.walk i).getVert (q+1)=t := by rw [hqEnd,SimpleGraph.Walk.getVert_length]
        have he : (P.walk i).getVert q ≠ t := by
          have hadj := (P.walk i).adj_getVert_succ hq
          rw [ht] at hadj
          exact hadj.ne
        rw [ht,← hA.isHermitian.isSymm.apply ((P.walk i).getVert q) t] at hpos
        exact (not_lt_of_ge (hHub.2 _ he)) hpos
      exact ⟨q,hq,hq0,hq',hpos,hother⟩
    have hlen3 (i : Fin 4) (hi : i ≠ k) : 3 ≤ (P.walk i).length := by
      obtain ⟨q,hq,hq0,hq',_,_⟩ := hMiddle i hi
      omega
    have hshort (i : Fin 4) (a : ℕ) (ha0 : 0 < a) (ha : a < (P.walk i).length)
        (hlong : 2 < (P.walk i).length ∨ ¬ G.Adj s t)
        (hl : A ((P.walk i).getVert (a-1)) ((P.walk i).getVert a) < 0)
        (hr : A ((P.walk i).getVert a) ((P.walk i).getVert (a+1)) < 0) : False := by
      obtain ⟨r,f,⟨Q⟩,hS,hnS,hSuppS,hHubS⟩ :=
        P.shorten_counterexample hA hSupp hn hHub i ha0 ha hlong hl hr
      let ρ := {x : V // x ≠ r}
      have hsCard : Fintype.card ρ < n := by
        rw [← hcard]
        exact Fintype.card_subtype_lt (p := fun x : V => x ≠ r) (x := r) (by simp)
      exact hnS (ih (Fintype.card ρ) hsCard ρ (G.map f) (f s) (f t) Q
        (eliminateVertex A r) rfl hS hSuppS hHubS)
    by_cases hbase : (P.walk k).length=1
    · by_cases hall : ∀ i : Fin 4, i ≠ k → (P.walk i).length=3
      · have hbaseNeg : A ((P.walk k).getVert 0) ((P.walk k).getVert 1) < 0 := hneg 0 (by omega)
        have hleft (i : Fin 4) (hi : i ≠ k) : A ((P.walk i).getVert 0) ((P.walk i).getVert 1) < 0 := by
          obtain ⟨q,hq,hq0,hq',hp,ho⟩ := hMiddle i hi
          exact ho 0 (by omega) (by omega)
        have hmiddle (i : Fin 4) (hi : i ≠ k) : 0 < A ((P.walk i).getVert 1) ((P.walk i).getVert 2) := by
          obtain ⟨q,hq,hq0,hq',hp,ho⟩ := hMiddle i hi
          have hlen := hall i hi
          have hq1 : q=1 := by omega
          simpa [hq1] using hp
        have hright (i : Fin 4) (hi : i ≠ k) : A ((P.walk i).getVert 2) ((P.walk i).getVert 3) < 0 := by
          obtain ⟨q,hq,hq0,hq',hp,ho⟩ := hMiddle i hi
          have hlen := hall i hi
          exact ho 2 (by omega) (by omega)
        exact hn (P.spn_terminal_theta k hbase hall hCore hA hSupp hbaseNeg hleft hmiddle hright)
      · push_neg at hall
        obtain ⟨i,hi,hine⟩ := hall
        have hl3 := hlen3 i hi
        have hlong : 3 < (P.walk i).length := by omega
        obtain ⟨q,hq,hq0,hq',hp,ho⟩ := hMiddle i hi
        obtain ⟨a,ha0,ha,hl,hr⟩ := P.negative_pair_on_long_positive_path i hlong hq0 hq' ho
        exact hshort i a ha0 ha (Or.inl (by omega)) hl hr
    · have hlen1 := P.walk_length_pos k
      have hlen2 : 1 < (P.walk k).length := by omega
      have hNoHub : ¬ G.Adj s t := by
        intro hadj
        obtain ⟨i,hi⟩ := P.edge_cover _ (SimpleGraph.mem_edgeSet.mpr hadj)
        have hlength := (P.walk_isPath i).length_eq_one_of_mem_edges hi
        by_cases hk : i=k
        · exact hbase (hk ▸ hlength)
        · have h3 := hlen3 i hk
          omega
      obtain ⟨a,ha0,ha,hl,hr⟩ := P.negative_pair_on_long_negative_path k hlen2 hneg
      exact hshort k a ha0 ha (Or.inr hNoHub) hl hr

/-- All finite padded four-path realizations follow from the named normalized
H3 theorem. No path lengths are bounded in the statement. -/
theorem spn_of_nonpositive_hubs
    (hCore : ∀ (r : ℝ) (c d t : Fin 3 → ℝ),
      0 < r → (∀ i, 0 < c i) → (∀ i, 0 < d i) → (∀ i, 0 < t i) →
      COP (branchMatrix r c d t) → SPN (branchMatrix r c d t))
    (P : FourPaths G s t) {A : Matrix V V ℝ} (hA : COP A)
    (hSupp : SupportedOn G A) (hHub : HubNonpositive A s t) : SPN A :=
  spn_padded_theta_induction hCore (Fintype.card V) V G s t P A rfl hA hSupp hHub

end FourPaths

end ShorteningInduction

end

end D5.S3.LinearAlgebra.Copositive
