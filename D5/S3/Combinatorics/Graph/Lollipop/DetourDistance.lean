/- GID: D5/S3/Combinatorics/Graph/Lollipop/DetourDistance
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Lollipop/DetourDistance
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: The lower detour different-distance number of a lollipop. -/

module

public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Order.Lattice.Nat
import OmegaBuild.Commands

/-! Longest simple walks and inclusion-maximal detour different-distance sets of lollipops. -/

compile_only_with_mathlib

@[expose] public section

namespace AlsinaiAhmed.Lollipop

open SimpleGraph SimpleGraph.Walk

/-- Vertex labels from zero through `d + n`. The attachment has label `d`. -/
abbrev Vertex (d n : ℕ) := Fin (d + n + 1)

/-- A clique of order `d + 1` with a path of length `n` attached at `d`. -/
def lollipop (d n : ℕ) : SimpleGraph (Vertex d n) where
  Adj x y :=
    x ≠ y ∧ ((x.val ≤ d ∧ y.val ≤ d) ∨
      (d ≤ x.val ∧ d ≤ y.val ∧ (x.val + 1 = y.val ∨ y.val + 1 = x.val)))
  symm.symm := by
    rintro x y ⟨hne, hc | ht⟩
    · exact ⟨hne.symm, Or.inl ⟨hc.2, hc.1⟩⟩
    · exact ⟨hne.symm, Or.inr ⟨ht.2.1, ht.1, ht.2.2.symm⟩⟩
  loopless.irrefl := by
    intro x h
    exact h.1 rfl

/-- Edge lengths of Mathlib simple walks between the given endpoints. -/
def pathLengths {d n : ℕ} (x y : Vertex d n) : Set ℕ :=
  {L | ∃ p : (lollipop d n).Walk x y, p.IsPath ∧ p.length = L}

/-- Greatest simple-walk length, with the nil walk giving zero on the diagonal. -/
noncomputable def detourDistance {d n : ℕ} (x y : Vertex d n) : ℕ :=
  sSup (pathLengths x y)

/-- The candidate longest-walk length in vertex labels. -/
def detourFormula {d n : ℕ} (x y : Vertex d n) : ℕ :=
  if x = y then 0
  else if x.val < d ∨ y.val < d then max d (max x.val y.val)
  else (x.val - y.val) + (y.val - x.val)

/-- Definition 1.1 of Alsinai and Ahmed specialized to the lollipop. -/
def IsDDD {d n : ℕ} (S : Finset (Vertex d n)) : Prop :=
  S.Nonempty ∧ S ≠ Finset.univ ∧
    ∀ w ∉ S, ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
      detourDistance w x ≠ detourDistance w y

/-- Orders of the sets maximal by inclusion among all detour different-distance sets. -/
def maximalOrders (d n : ℕ) : Set ℕ :=
  {r | ∃ S : Finset (Vertex d n), Maximal IsDDD S ∧ S.card = r}

/-- The lower number in the four parameter regimes. -/
def lowerFormula (d n : ℕ) : ℕ :=
  if d = 2 then 2 else if n < d then n + 1 else if n = d then d else 3

private theorem leaf_not_mem_support {V : Type*} {G : SimpleGraph V}
    {leaf near x y : V}
    (hnear : ∀ {w}, G.Adj leaf w → w = near)
    (p : G.Walk x y) (hp : p.IsPath) (hx : x ≠ leaf) (hy : y ≠ leaf) :
    leaf ∉ p.support := by
  intro hmem
  obtain ⟨i, hi, hibound⟩ := Walk.mem_support_iff_exists_getVert.mp hmem
  have hi0 : i ≠ 0 := by
    intro h
    apply hx
    simpa [h] using hi
  have hiend : i ≠ p.length := by
    intro h
    apply hy
    simpa [h] using hi
  have hprev : G.Adj (p.getVert (i - 1)) leaf := by
    have hstep := p.adj_getVert_succ (i := i - 1) (by omega)
    rwa [show i - 1 + 1 = i by omega, hi] at hstep
  have hnext : G.Adj leaf (p.getVert (i + 1)) := by
    have hstep := p.adj_getVert_succ (i := i) (by omega)
    rwa [hi] at hstep
  have hindex : i - 1 = i + 1 :=
    hp.getVert_injOn (by change i - 1 ≤ p.length; omega)
      (by change i + 1 ≤ p.length; omega)
      ((hnear hprev.symm).trans (hnear hnext).symm)
  omega

private theorem castSucc_ne_leaf {d n : ℕ} (x : Vertex d n) :
    x.castSucc ≠ (Fin.last (d + n + 1) : Vertex d (n + 1)) := by
  intro he
  have he' := congrArg Fin.val he
  have hx := x.isLt
  simp at he'
  omega

private theorem leaf_adj_iff {d n : ℕ} {x : Vertex d (n + 1)} :
    (lollipop d (n + 1)).Adj (Fin.last (d + n + 1)) x ↔
      x = (Fin.last (d + n)).castSucc := by
  constructor
  · rintro ⟨_, hc | ht⟩
    · have hc' : d + n + 1 ≤ d := hc.1
      omega
    · apply Fin.ext
      change x.val = d + n
      have hx := x.isLt
      rcases ht.2.2 with he | he
      · change d + n + 1 + 1 = x.val at he
        omega
      · change x.val + 1 = d + n + 1 at he
        omega
  · rintro rfl
    exact ⟨(castSucc_ne_leaf _).symm, Or.inr ⟨by change d ≤ d + n + 1; omega, by change d ≤ d + n; omega, Or.inr rfl⟩⟩

private def extend (d n : ℕ) : lollipop d n →g lollipop d (n + 1) where
  toFun := Fin.castSucc
  map_rel' := by
    intro x y h
    exact ⟨fun he => h.1 (Fin.castSucc_injective _ he), h.2⟩

private def oldVertices (d n : ℕ) : Set (Vertex d (n + 1)) :=
  {x | x.val < d + n + 1}

private def restrict (d n : ℕ) :
    (lollipop d (n + 1)).induce (oldVertices d n) →g lollipop d n where
  toFun x := ⟨x.val.val, x.property⟩
  map_rel' := by
    intro x y h
    refine ⟨fun he => h.1 (Fin.ext ?_), h.2⟩
    exact congrArg (fun v : Vertex d n => v.val) he

private theorem pathLengths_old {d n : ℕ} {x y : Vertex d n} :
    pathLengths (d := d) (n := n + 1) x.castSucc y.castSucc = pathLengths x y := by
  ext L
  constructor
  · rintro ⟨p, hp, hlen⟩
    have havoid := leaf_not_mem_support (fun h => leaf_adj_iff.mp h) p hp
      (castSucc_ne_leaf x) (castSucc_ne_leaf y)
    have hcontained : ∀ v ∈ p.support, v ∈ oldVertices d n := by
      intro v hv
      have hne : v ≠ Fin.last (d + n + 1) := fun he => havoid (he ▸ hv)
      have hlt := v.isLt
      change v.val < d + n + 1
      by_contra! hge
      exact hne (Fin.ext (by change v.val = d + n + 1; omega))
    let q := p.induce (oldVertices d n) hcontained
    have hm : q.map (SimpleGraph.Embedding.induce (oldVertices d n)).toHom = p :=
      Walk.map_induce p hcontained
    have hq : q.IsPath :=
      (show (q.map (SimpleGraph.Embedding.induce (oldVertices d n)).toHom).IsPath from
        hm.symm ▸ hp).of_map
    have hqlen : q.length = p.length :=
      (Walk.length_map _ q).symm.trans (congrArg Walk.length hm)
    have hinj : Function.Injective (restrict d n) := by
      intro a b he
      exact Subtype.ext (Fin.ext (congrArg (fun v : Vertex d n => v.val) he))
    exact ⟨q.map (restrict d n), hq.map hinj, (Walk.length_map _ _).trans (hqlen.trans hlen)⟩
  · rintro ⟨p, hp, hlen⟩
    exact ⟨p.map (extend d n), hp.map (Fin.castSucc_injective _),
      (Walk.length_map _ _).trans hlen⟩

private theorem pathLengths_leaf {d n : ℕ} {y : Vertex d n} {L : ℕ} :
    L ∈ pathLengths (d := d) (n := n + 1) (Fin.last (d + n + 1)) y.castSucc ↔
      ∃ k ∈ pathLengths (Fin.last (d + n)) y, L = k + 1 := by
  constructor
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨v, hv, q, rfl⟩ := Walk.exists_eq_cons_of_ne (castSucc_ne_leaf y).symm p
    obtain rfl := leaf_adj_iff.mp hv
    refine ⟨q.length, ?_, rfl⟩
    rw [← pathLengths_old]
    exact ⟨q, hp.of_cons, rfl⟩
  · rintro ⟨k, ⟨p, hp, rfl⟩, rfl⟩
    let q := p.map (extend d n)
    have hq : q.IsPath := hp.map (Fin.castSucc_injective _)
    have havoid : Fin.last (d + n + 1) ∉ q.support := by
      simp only [q, Walk.support_map, List.mem_map]
      rintro ⟨v, _, he⟩
      exact castSucc_ne_leaf v he
    have he : (lollipop d (n + 1)).Adj (Fin.last (d + n + 1))
        (Fin.last (d + n)).castSucc := leaf_adj_iff.mpr rfl
    refine ⟨q.cons he, hq.cons havoid, ?_⟩
    change q.length + 1 = p.length + 1
    exact congrArg (· + 1) (Walk.length_map _ p)

private theorem pathLengths_comm {d n : ℕ} (x y : Vertex d n) :
    pathLengths x y = pathLengths y x := by
  ext L
  constructor <;> rintro ⟨p, hp, rfl⟩ <;> exact ⟨p.reverse, hp.reverse, p.length_reverse⟩

private theorem pathLengths_self {d n : ℕ} (x : Vertex d n) :
    IsGreatest (pathLengths x x) 0 := by
  refine ⟨⟨Walk.nil, IsPath.nil, rfl⟩, ?_⟩
  rintro L ⟨p, hp, rfl⟩
  have hnil := Walk.isPath_iff_nil.mp hp
  simp [hnil.eq_nil]

private theorem clique_path {d : ℕ} {x y : Vertex d 0} (hxy : x ≠ y) :
    d ∈ pathLengths x y := by
  let middle : Finset (Vertex d 0) := (Finset.univ.erase x).erase y
  let vertices := (x :: middle.toList) ++ [y]
  have hx : x ∉ middle := by simp [middle]
  have hy : y ∉ middle := by simp [middle]
  have hdistinct : vertices.Nodup := by
    rw [List.nodup_append']
    simp [hx, hy, Ne.symm hxy, Finset.nodup_toList]
  have hchain : vertices.IsChain (lollipop d 0).Adj := by
    apply List.Pairwise.isChain
    apply List.Pairwise.imp (l := vertices) (R := (· ≠ ·))
    · intro a b hab
      exact ⟨hab, Or.inl ⟨Nat.le_of_lt_succ a.isLt, Nat.le_of_lt_succ b.isLt⟩⟩
    · exact hdistinct
  have hne : vertices ≠ [] := by simp [vertices]
  have hhead : vertices.head hne = x := rfl
  have hlast : vertices.getLast hne = y := List.getLast_append_singleton _
  let p := (Walk.ofSupport vertices hne hchain).copy hhead hlast
  have hymem : y ∈ Finset.univ.erase x := by simp [Ne.symm hxy]
  have hcard : middle.card = d + 1 - 1 - 1 := by
    simp [middle, Finset.card_erase_of_mem hymem, Finset.card_erase_of_mem]
  have hd : 1 ≤ d := by
    by_contra! h
    have hd : d = 0 := by omega
    subst d
    have hx := x.isLt
    have hy := y.isLt
    exact hxy (Fin.ext (by omega))
  refine ⟨p, (Walk.isPath_def p).mpr ?_, ?_⟩
  · simpa only [p, Walk.support_copy, Walk.support_ofSupport] using hdistinct
  · rw [Walk.length_copy, Walk.length_ofSupport]
    simp only [vertices, List.length_append, List.length_cons, List.length_nil,
      Finset.length_toList, hcard]
    omega

private theorem detourFormula_comm {d n : ℕ} (x y : Vertex d n) :
    detourFormula x y = detourFormula y x := by
  simp [detourFormula, eq_comm, or_comm, max_comm, add_comm]

private theorem detourFormula_old {d n : ℕ} (x y : Vertex d n) :
    detourFormula (d := d) (n := n + 1) x.castSucc y.castSucc = detourFormula x y := by
  simp [detourFormula, Fin.castSucc_inj]

private theorem detourFormula_leaf {d n : ℕ} (y : Vertex d n) :
    detourFormula (d := d) (n := n + 1) (Fin.last (d + n + 1)) y.castSucc =
      detourFormula (Fin.last (d + n)) y + 1 := by
  have hy := y.isLt
  have hnew : (Fin.last (d + n + 1) : Vertex d (n + 1)) ≠ y.castSucc :=
    (castSucc_ne_leaf y).symm
  have hlast : ¬ d + n < d := by omega
  have hlast' : ¬ d + n + 1 < d := by omega
  simp only [detourFormula, hnew, ite_false, Fin.val_last, Fin.val_castSucc, hlast, hlast', false_or]
  by_cases he : Fin.last (d + n) = y
  · have hval : y.val = d + n := (congrArg (fun v : Vertex d n => v.val) he).symm
    have hnot : ¬ y.val < d := by omega
    simp [he, hnot]
    omega
  · simp only [he, ite_false]
    split <;> omega

private theorem isGreatest_pathLengths {d n : ℕ} (x y : Vertex d n) :
    IsGreatest (pathLengths x y) (detourFormula x y) := by
  induction n with
  | zero =>
    by_cases hxy : x = y
    · subst y
      simpa [detourFormula] using pathLengths_self x
    · have hx := x.isLt
      have hy := y.isLt
      have hlt : x.val < d ∨ y.val < d := by
        by_contra! h
        exact hxy (Fin.ext (by omega))
      have hformula : detourFormula x y = d := by
        simp only [detourFormula, hxy, ite_false, hlt, ite_true]
        omega
      rw [hformula]
      refine ⟨clique_path hxy, ?_⟩
      rintro L ⟨p, hp, rfl⟩
      have hbound : p.length < d + 0 + 1 := by simpa using hp.length_lt
      omega
  | succ n ih =>
    have hleaf (z : Vertex d n) :
        IsGreatest (pathLengths (d := d) (n := n + 1) (Fin.last (d + n + 1)) z.castSucc)
          (detourFormula (d := d) (n := n + 1) (Fin.last (d + n + 1)) z.castSucc) := by
      rw [detourFormula_leaf]
      have hnear := ih (Fin.last (d + n)) z
      refine ⟨pathLengths_leaf.mpr ⟨_, hnear.1, rfl⟩, ?_⟩
      intro L hL
      obtain ⟨k, hk, rfl⟩ := pathLengths_leaf.mp hL
      exact Nat.add_le_add_right (hnear.2 hk) 1
    refine Fin.lastCases ?_ (fun x => ?_) x
    · refine Fin.lastCases ?_ (fun y => hleaf y) y
      rw [show detourFormula (Fin.last (d + (n + 1))) (Fin.last (d + (n + 1))) = 0
          from ite_eq_left rfl]
      exact pathLengths_self (Fin.last (d + (n + 1)))
    · refine Fin.lastCases ?_ (fun y => ?_) y
      · rw [pathLengths_comm, detourFormula_comm]
        exact hleaf x
      · rw [pathLengths_old, detourFormula_old]
        exact ih x y

private theorem detourDistance_eq_formula {d n : ℕ} (x y : Vertex d n) :
    detourDistance x y = detourFormula x y :=
  (isGreatest_pathLengths x y).csSup_eq

end AlsinaiAhmed.Lollipop
