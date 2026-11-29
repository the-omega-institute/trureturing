/- GID: D5/S3/Combinatorics/Graph/Lollipop/DetourDistance
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Lollipop/DetourDistance
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: The lower detour different-distance number of a lollipop. -/

/- lower_detour_different_distance
   proof_shape: induction on native walk lengths, finite midpoint closure, and prime-gap construction
   escape_witness: inclusion-maximal lollipop sets from prime gaps or prime-indexed singletons
   admission_basis: open-problem-resolution, Alsinai and Ahmed, arXiv:2611.26653v1, Problem 4.3 (lollipops)
   Direct frozen dependencies: none -/

module

public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Order.Lattice.Nat
import Mathlib.Data.Finset.Sort
import Mathlib.NumberTheory.Bertrand
import Mathlib.Order.Interval.Finset.Nat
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

private def tailVertex (d n i : ℕ) (hi : i ≤ n) : Vertex d n :=
  ⟨d + i, by omega⟩

private theorem detour_clique {d n : ℕ} {w x : Vertex d n}
    (hw : w.val < d) (hne : w ≠ x) :
    detourDistance w x = max d x.val := by
  rw [detourDistance_eq_formula]
  simp only [detourFormula, hne, ite_false, hw, true_or, ite_true]
  omega

private theorem detour_tail {d n : ℕ} {w x : Vertex d n}
    (hw : d ≤ w.val) (hx : d ≤ x.val) :
    detourDistance w x =
      ((w.val - d) - (x.val - d)) + ((x.val - d) - (w.val - d)) := by
  rw [detourDistance_eq_formula]
  by_cases he : w = x
  · subst x
    simp [detourFormula]
  · have hw' : ¬ w.val < d := by omega
    have hx' : ¬ x.val < d := by omega
    simp only [detourFormula, he, hw', hx', false_or, ite_false]
    omega

private theorem detourDistance_comm {d n : ℕ} (w x : Vertex d n) :
    detourDistance w x = detourDistance x w := by
  unfold detourDistance
  rw [pathLengths_comm]

private theorem clique_unique {d n : ℕ} {S : Finset (Vertex d n)}
    (hS : IsDDD S) {x y : Vertex d n} (hx : x ∈ S) (hy : y ∈ S)
    (hx' : x.val < d) (hy' : y.val < d) : x = y := by
  by_contra hxy
  have hex : ∃ w, w ∉ S := by
    by_contra! h
    exact hS.2.1 (Finset.eq_univ_of_forall h)
  obtain ⟨w, hw⟩ := hex
  have hwx : w ≠ x := fun he => hw (he ▸ hx)
  have hwy : w ≠ y := fun he => hw (he ▸ hy)
  apply hS.2.2 w hw x hx y hy hxy
  rw [detourDistance_comm w x, detourDistance_comm w y,
    detour_clique hx' hwx.symm, detour_clique hy' hwy.symm]

private theorem clique_companion {d n : ℕ} (hd : 2 ≤ d) (q : Vertex d n) :
    ∃ w : Vertex d n, w.val < d ∧ w ≠ q := by
  have hn : 0 < d + n + 1 := by omega
  have hn' : 1 < d + n + 1 := by omega
  by_cases hq : q.val = 0
  · exact ⟨⟨1, hn'⟩, by change 1 < d; omega, fun he => by
      have h := congrArg (fun x : Vertex d n => x.val) he
      change 1 = q.val at h
      omega⟩
  · exact ⟨⟨0, hn⟩, by change 0 < d; omega, fun he => by
      apply hq
      exact (congrArg (fun x : Vertex d n => x.val) he).symm⟩

private theorem attachment_not_mem {d n : ℕ} {S : Finset (Vertex d n)}
    (hd : 2 ≤ d) (hS : IsDDD S) {q : Vertex d n} (hq : q ∈ S) (hqd : q.val < d) :
    tailVertex d n 0 (Nat.zero_le _) ∉ S := by
  intro hp
  obtain ⟨w, hwd, hwq⟩ := clique_companion hd q
  have hw : w ∉ S := fun hw => hwq (clique_unique hS hw hq hwd hqd)
  let p := tailVertex d n 0 (Nat.zero_le n)
  have hpval : p.val = d := Nat.add_zero _
  have hwp : w ≠ p := fun he => by
    have h := congrArg (fun x : Vertex d n => x.val) he
    omega
  have hqp : q ≠ p := fun he => by
    have h := congrArg (fun x : Vertex d n => x.val) he
    omega
  apply hS.2.2 w hw q hq p hp hqp
  rw [detour_clique hwd hwq, detour_clique hwd hwp, hpval]
  omega

private def pendant (d n : ℕ) : Finset (Vertex d n) :=
  Finset.univ.filter (fun x => d ≤ x.val)

private theorem pendant_isDDD (d n : ℕ) (hd : 2 ≤ d) : IsDDD (pendant d n) := by
  refine ⟨⟨tailVertex d n 0 (Nat.zero_le _), by simp [pendant, tailVertex]⟩, ?_, ?_⟩
  · intro he
    have h : (⟨0, by omega⟩ : Vertex d n) ∈ pendant d n := he.symm ▸ Finset.mem_univ _
    simp [pendant] at h
    omega
  · intro w hw x hx y hy hxy he
    have hwd : w.val < d := by simpa [pendant] using hw
    have hxd : d ≤ x.val := by simpa [pendant] using hx
    have hyd : d ≤ y.val := by simpa [pendant] using hy
    rw [detour_clique hwd (fun e => hw (e ▸ hx)),
      detour_clique hwd (fun e => hw (e ▸ hy))] at he
    exact hxy (Fin.ext (by omega))

private theorem pendant_maximal (d n : ℕ) (hd : 2 ≤ d) : Maximal IsDDD (pendant d n) := by
  refine ⟨pendant_isDDD d n hd, ?_⟩
  intro S hS hsub q hq
  by_contra hnot
  have hqd : q.val < d := by simpa [pendant] using hnot
  exact attachment_not_mem hd hS hq hqd
    (hsub (by simp [pendant, tailVertex]))

private def tailPart (d n : ℕ) (T : Finset ℕ) : Finset (Vertex d n) :=
  Finset.univ.filter (fun x => d < x.val ∧ x.val - d ∈ T)

private def mixedSet {d n : ℕ} (q : Vertex d n) (T : Finset ℕ) : Finset (Vertex d n) :=
  insert q (tailPart d n T)

private def Feasible (d n : ℕ) (T : Finset ℕ) : Prop :=
  (∀ i ∈ T, 1 ≤ i ∧ i ≤ n) ∧
    (∀ i ∈ T, ∀ j ∈ T, ∀ k : ℕ, 2 * k = i + j → k ∈ T) ∧
    (∀ i ∈ T, ∀ k : ℕ, i = d + 2 * k → k ∈ T)

private theorem mixed_collision_iff (d i k : ℕ) (hd : 0 < d) :
    (i - k) + (k - i) = d + k ↔ i = d + 2 * k := by
  omega

private theorem midpoint_collision_iff (i j k : ℕ) (hij : i ≠ j) :
    (i - k) + (k - i) = (j - k) + (k - j) ↔ 2 * k = i + j := by
  omega

private theorem mixed_mem {d n : ℕ} {q x : Vertex d n} {T : Finset ℕ} :
    x ∈ mixedSet q T ↔ x = q ∨ (d < x.val ∧ x.val - d ∈ T) := by
  simp [mixedSet, tailPart]

private theorem tail_mem_mixed {d n i : ℕ} {q : Vertex d n} {T : Finset ℕ}
    (hqd : q.val < d) (hi : i ≤ n) :
    tailVertex d n i hi ∈ mixedSet q T ↔ 0 < i ∧ i ∈ T := by
  rw [mixed_mem]
  have hval : (tailVertex d n i hi).val = d + i := rfl
  have hne : tailVertex d n i hi ≠ q := by
    intro he
    have h := congrArg (fun v : Vertex d n => v.val) he
    omega
  simp [hne, hval]

private theorem mixed_ddd_iff {d n : ℕ} (hd : 2 ≤ d) {q : Vertex d n}
    (hqd : q.val < d) {T : Finset ℕ}
    (hbound : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n) :
    IsDDD (mixedSet q T) ↔ Feasible d n T := by
  constructor
  · intro hS
    refine ⟨hbound, ?_, ?_⟩
    · intro i hi j hj k hk
      by_cases he : i = j
      · have h : k = i := by omega
        rwa [h]
      have hik := hbound i hi
      have hjk := hbound j hj
      let x := tailVertex d n i hik.2
      let y := tailVertex d n j hjk.2
      have hx := (tail_mem_mixed hqd hik.2).mpr ⟨hik.1, hi⟩
      have hy := (tail_mem_mixed hqd hjk.2).mpr ⟨hjk.1, hj⟩
      have hkn : k ≤ n := by omega
      let w := tailVertex d n k hkn
      have hxy : x ≠ y := fun h => by
        have h' : d + i = d + j := congrArg (fun v : Vertex d n => v.val) h
        omega
      by_contra hnot
      have hw : w ∉ mixedSet q T := fun h => hnot ((tail_mem_mixed hqd hkn).mp h).2
      apply hS.2.2 w hw x hx y hy hxy
      rw [detour_tail (by change d ≤ d + k; omega) (by change d ≤ d + i; omega),
        detour_tail (by change d ≤ d + k; omega) (by change d ≤ d + j; omega)]
      change (d + k - d - (d + i - d)) + (d + i - d - (d + k - d)) =
        (d + k - d - (d + j - d)) + (d + j - d - (d + k - d))
      omega
    · intro i hi k hk
      have hib := hbound i hi
      let x := tailVertex d n i hib.2
      have hx := (tail_mem_mixed hqd hib.2).mpr ⟨hib.1, hi⟩
      have hkn : k ≤ n := by omega
      let w := tailVertex d n k hkn
      have hwq : q ≠ w := fun he => by
        have h : q.val = d + k := congrArg (fun v : Vertex d n => v.val) he
        omega
      have hqx : q ≠ x := fun he => by
        have h : q.val = d + i := congrArg (fun v : Vertex d n => v.val) he
        omega
      by_contra hnot
      have hw : w ∉ mixedSet q T := fun h => hnot ((tail_mem_mixed hqd hkn).mp h).2
      apply hS.2.2 w hw q (mixed_mem.mpr (Or.inl rfl)) x hx hqx
      rw [detourDistance_comm w q, detour_clique hqd hwq,
        detour_tail (by change d ≤ d + k; omega) (by change d ≤ d + i; omega)]
      change max d (d + k) =
        (d + k - d - (d + i - d)) + (d + i - d - (d + k - d))
      omega
  · rintro ⟨_, hmid, hmix⟩
    refine ⟨⟨q, mixed_mem.mpr (Or.inl rfl)⟩, ?_, ?_⟩
    · obtain ⟨w, hwd, hwq⟩ := clique_companion hd q
      intro he
      have hw : w ∈ mixedSet q T := he.symm ▸ Finset.mem_univ _
      rcases mixed_mem.mp hw with he' | h
      · exact hwq he'
      · omega
    · intro w hw x hx y hy hxy he
      have hwx : w ≠ x := fun e => hw (e ▸ hx)
      have hwy : w ≠ y := fun e => hw (e ▸ hy)
      by_cases hwd : w.val < d
      · rw [detour_clique hwd hwx, detour_clique hwd hwy] at he
        rcases mixed_mem.mp hx with rfl | hx'
        · rcases mixed_mem.mp hy with he' | hy'
          · exact hxy he'.symm
          · omega
        · rcases mixed_mem.mp hy with rfl | hy'
          · omega
          · exact hxy (Fin.ext (by omega))
      · have hwge : d ≤ w.val := by omega
        have houtside : w.val - d ∉ T := by
          intro ht
          have hpos := (hbound _ ht).1
          exact hw (mixed_mem.mpr (Or.inr ⟨by omega, ht⟩))
        have hcollision (i : Vertex d n) (hi : d < i.val) (hit : i.val - d ∈ T)
            (e : detourDistance w i = detourDistance w q) : False := by
          rw [detourDistance_comm w q, detour_clique hqd (fun e => hw (e.symm ▸ mixed_mem.mpr (Or.inl rfl))),
            detour_tail hwge (by omega)] at e
          exact houtside (hmix _ hit _ ((mixed_collision_iff _ _ _ (by omega)).mp (by omega)))
        rcases mixed_mem.mp hx with rfl | hx'
        · rcases mixed_mem.mp hy with he' | hy'
          · exact hxy he'.symm
          · exact hcollision y hy'.1 hy'.2 he.symm
        · rcases mixed_mem.mp hy with rfl | hy'
          · exact hcollision x hx'.1 hx'.2 he
          · rw [detour_tail hwge (by omega), detour_tail hwge (by omega)] at he
            have hne : x.val - d ≠ y.val - d := fun e => hxy (Fin.ext (by omega))
            exact houtside (hmid _ hx'.2 _ hy'.2 _ ((midpoint_collision_iff _ _ _ hne).mp (by omega)))

private theorem mixedSet_subset {d n : ℕ} {q : Vertex d n} {T U : Finset ℕ} (h : T ⊆ U) :
    mixedSet q T ⊆ mixedSet q U := by
  intro x hx
  exact mixed_mem.mpr ((mixed_mem.mp hx).imp_right (fun hx => ⟨hx.1, h hx.2⟩))

private theorem subset_of_mixedSet_subset {d n : ℕ} {q : Vertex d n} {T U : Finset ℕ}
    (hqd : q.val < d) (hbound : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n)
    (h : mixedSet q T ⊆ mixedSet q U) : T ⊆ U := by
  intro i hi
  obtain ⟨hip, hin⟩ := hbound i hi
  exact ((tail_mem_mixed hqd hin).mp (h ((tail_mem_mixed hqd hin).mpr ⟨hip, hi⟩))).2

private theorem mixedSet_representation {d n : ℕ} {q : Vertex d n} {S : Finset (Vertex d n)}
    (hd : 2 ≤ d) (hS : IsDDD S) (hq : q ∈ S) (hqd : q.val < d) :
    ∃ T, Feasible d n T ∧ S = mixedSet q T := by
  let T := (S.filter (fun x => d < x.val)).image (fun x => x.val - d)
  have hbound : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n := by
    intro i hi
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hi
    have hx' := (Finset.mem_filter.mp hx).2
    have hlt := x.isLt
    omega
  have he : S = mixedSet q T := by
    ext x
    rw [mixed_mem]
    constructor
    · intro hx
      by_cases hxd : x.val < d
      · exact Or.inl (clique_unique hS hx hq hxd hqd)
      · have hgt : d < x.val := by
          by_contra! hle
          have h : x = tailVertex d n 0 (Nat.zero_le _) := Fin.ext (by
            change x.val = d + 0
            omega)
          exact attachment_not_mem hd hS hq hqd (h ▸ hx)
        exact Or.inr ⟨hgt, Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, hgt⟩, rfl⟩⟩
    · rintro (rfl | ⟨hgt, hx⟩)
      · exact hq
      · obtain ⟨y, hy, he⟩ := Finset.mem_image.mp hx
        obtain ⟨hy, hygt⟩ := Finset.mem_filter.mp hy
        exact (show y = x from Fin.ext (by omega)) ▸ hy
  exact ⟨T, (mixed_ddd_iff hd hqd hbound).mp (he ▸ hS), he⟩

private theorem mixedSet_maximal_iff {d n : ℕ} {q : Vertex d n} {T : Finset ℕ}
    (hd : 2 ≤ d) (hqd : q.val < d) (hbound : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n) :
    Maximal IsDDD (mixedSet q T) ↔ Maximal (Feasible d n) T := by
  constructor
  · rintro ⟨hT, hmax⟩
    refine ⟨(mixed_ddd_iff hd hqd hbound).mp hT, fun U hU hTU => ?_⟩
    exact subset_of_mixedSet_subset hqd hU.1
      (hmax ((mixed_ddd_iff hd hqd hU.1).mpr hU) (mixedSet_subset hTU))
  · rintro ⟨hT, hmax⟩
    refine ⟨(mixed_ddd_iff hd hqd hbound).mpr hT, fun S hS hTS => ?_⟩
    have hqS := hTS (mixed_mem.mpr (Or.inl rfl))
    obtain ⟨U, hU, rfl⟩ := mixedSet_representation hd hS hqS hqd
    exact mixedSet_subset (hmax hU (subset_of_mixedSet_subset hqd hbound hTS))

private theorem mixedSet_card {d n : ℕ} {q : Vertex d n} {T : Finset ℕ}
    (hqd : q.val < d) (hbound : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n) :
    (mixedSet q T).card = T.card + 1 := by
  have hq : q ∉ tailPart d n T := by simp [tailPart]; omega
  have hcard : (tailPart d n T).card = T.card := by
    apply Finset.card_bij (fun x _ => x.val - d)
    · intro x hx
      exact (Finset.mem_filter.mp hx).2.2
    · intro x hx y hy he
      have hx' := (Finset.mem_filter.mp hx).2.1
      have hy' := (Finset.mem_filter.mp hy).2.1
      exact Fin.ext (by omega)
    · intro i hi
      obtain ⟨hip, hin⟩ := hbound i hi
      refine ⟨tailVertex d n i hin, ?_, ?_⟩
      · simpa [tailPart, tailVertex, hi] using (show 0 < i by omega)
      · simp [tailVertex]
  simp [mixedSet, Finset.card_insert_of_notMem hq, hcard]

private theorem pendant_card (d n : ℕ) : (pendant d n).card = n + 1 := by
  have hcard : (pendant d n).card = (Finset.range (n + 1)).card := by
    apply Finset.card_bij (fun x _ => x.val - d)
    · intro x hx
      have hlt := x.isLt
      exact Finset.mem_range.mpr (by omega)
    · intro x hx y hy he
      have hx' := (Finset.mem_filter.mp hx).2
      have hy' := (Finset.mem_filter.mp hy).2
      exact Fin.ext (by omega)
    · intro i hi
      have hin := Finset.mem_range.mp hi
      refine ⟨tailVertex d n i (by omega), ?_, by simp [tailVertex]⟩
      simp [pendant, tailVertex]
  simpa using hcard

private theorem maximalOrders_iff {d n r : ℕ} (hd : 2 ≤ d) :
    r ∈ maximalOrders d n ↔ r = n + 1 ∨
      ∃ T, Maximal (Feasible d n) T ∧ r = T.card + 1 := by
  constructor
  · rintro ⟨S, hS, rfl⟩
    by_cases hex : ∃ q ∈ S, (q : Vertex d n).val < d
    · obtain ⟨q, hq, hqd⟩ := hex
      obtain ⟨T, hT, rfl⟩ := mixedSet_representation hd hS.1 hq hqd
      exact Or.inr ⟨T, (mixedSet_maximal_iff hd hqd hT.1).mp hS, mixedSet_card hqd hT.1⟩
    · have hsub : S ⊆ pendant d n := by
        intro x hx
        simp only [pendant, Finset.mem_filter, Finset.mem_univ, true_and]
        exact Nat.le_of_not_gt (fun h => hex ⟨x, hx, h⟩)
      have he : S = pendant d n := Finset.Subset.antisymm hsub (hS.2 (pendant_isDDD d n hd) hsub)
      exact Or.inl ((congrArg Finset.card he).trans (pendant_card d n))
  · rintro (rfl | ⟨T, hT, rfl⟩)
    · exact ⟨pendant d n, pendant_maximal d n hd, pendant_card d n⟩
    · let q : Vertex d n := ⟨0, by omega⟩
      have hqd : q.val < d := by change 0 < d; omega
      exact ⟨mixedSet q T, (mixedSet_maximal_iff hd hqd hT.1.1).mpr hT,
        mixedSet_card hqd hT.1.1⟩

private theorem consecutive_sum_odd {d n : ℕ} {T : Finset ℕ} (hT : Feasible d n T)
    {a b : ℕ} (ha : a ∈ T) (hb : b ∈ T) (hab : a < b)
    (hgap : ∀ c ∈ T, a < c → c < b → False) : (a + b) % 2 = 1 := by
  by_contra h
  have heq : 2 * ((a + b) / 2) = a + b := by omega
  exact hgap _ (hT.2.1 a ha b hb _ heq) (by omega) (by omega)

private theorem consecutive_gaps_eq {d n : ℕ} {T : Finset ℕ} (hT : Feasible d n T)
    {a b c : ℕ} (ha : a ∈ T) (hb : b ∈ T) (hc : c ∈ T) (hab : a < b) (hbc : b < c)
    (hgap₁ : ∀ v ∈ T, a < v → v < b → False)
    (hgap₂ : ∀ v ∈ T, b < v → v < c → False) : b - a = c - b := by
  have h₁ := consecutive_sum_odd hT ha hb hab hgap₁
  have h₂ := consecutive_sum_odd hT hb hc hbc hgap₂
  let v := (a + c) / 2
  have hsum : 2 * v = a + c := by dsimp [v]; omega
  have hv : v ∈ T := hT.2.1 a ha c hc v hsum
  rcases lt_trichotomy v b with hlt | heq | hgt
  · exact (hgap₁ v hv (by omega) hlt).elim
  · omega
  · exact (hgap₂ v hv hgt (by omega)).elim

private theorem feasible_progression {d n : ℕ} {T : Finset ℕ}
    (hT : Feasible d n T) (hsize : 2 ≤ T.card) :
    ∃ a c : ℕ, c % 2 = 1 ∧
      ∀ j : ℕ, j ∈ T ↔ ∃ r < T.card, j = a + r * c := by
  let e := T.orderIsoOfFin rfl
  let f (r : ℕ) (hr : r < T.card) : ℕ := (e ⟨r, hr⟩).val
  have hfmem (r : ℕ) (hr : r < T.card) : f r hr ∈ T := (e ⟨r, hr⟩).property
  have hlt {r s : ℕ} (hr : r < T.card) (hs : s < T.card) :
      f r hr < f s hs ↔ r < s :=
    e.lt_iff_lt
  have hgap (r : ℕ) (hr : r + 1 < T.card) :
      ∀ v ∈ T, f r (by omega) < v → v < f (r + 1) hr → False := by
    intro v hv hav hvb
    let k := e.symm ⟨v, hv⟩
    have he : f k.val k.isLt = v := congrArg Subtype.val (e.apply_symm_apply ⟨v, hv⟩)
    have h1 := (hlt (by omega : r < T.card) k.isLt).mp (he.symm ▸ hav)
    have h2 := (hlt k.isLt hr).mp (he.symm ▸ hvb)
    omega
  let a := f 0 (by omega)
  let c := f 1 (by omega) - a
  have hab : a < f 1 (by omega) := (hlt (by omega) (by omega)).mpr (by decide)
  have hodd : c % 2 = 1 := by
    have h := consecutive_sum_odd hT (hfmem 0 (by omega)) (hfmem 1 (by omega)) hab (hgap 0 (by omega))
    dsimp [c, a] at *
    omega
  have hstep (r : ℕ) (hr : r + 1 < T.card) :
      f (r + 1) hr = f r (by omega) + c := by
    induction r with
    | zero => dsimp [c, a] at *; omega
    | succ r ih =>
      have hprev := ih (by omega)
      have hg := consecutive_gaps_eq hT (hfmem r (by omega)) (hfmem (r + 1) (by omega))
        (hfmem (r + 2) (by omega)) ((hlt (by omega) (by omega)).mpr (by omega))
        ((hlt (by omega) (by omega)).mpr (by omega)) (hgap r (by omega)) (hgap (r + 1) hr)
      have hl := (hlt (by omega : r + 1 < T.card) hr).mpr (by omega)
      change f (r + 2) hr = f (r + 1) (by omega) + c
      omega
  have hformula (r : ℕ) (hr : r < T.card) : f r hr = a + r * c := by
    induction r with
    | zero => simp [a]
    | succ r ih => rw [hstep r hr, ih (by omega), Nat.succ_mul, Nat.add_assoc]
  refine ⟨a, c, hodd, fun j => ⟨?_, ?_⟩⟩
  · intro hj
    let k := e.symm ⟨j, hj⟩
    have he : f k.val k.isLt = j := congrArg Subtype.val (e.apply_symm_apply ⟨j, hj⟩)
    exact ⟨k.val, k.isLt, he.symm.trans (hformula _ _)⟩
  · rintro ⟨r, hr, rfl⟩
    exact hformula r hr ▸ hfmem r hr

private theorem feasible_avoid_clique_size {d n : ℕ} {T : Finset ℕ} (hT : Feasible d n T) :
    d ∉ T := by
  intro hd
  have h0 := hT.1 0 (hT.2.2 d hd 0 (by simp))
  omega

private theorem feasible_initial {d n k : ℕ} (hkd : k < d) (hkn : k ≤ n) :
    Feasible d n (Finset.Icc 1 k) := by
  simp only [Feasible, Finset.mem_Icc]
  refine ⟨?_, ?_, ?_⟩ <;> intros <;> omega

private theorem maximal_feasible_short {d n : ℕ} (hd : 0 < d) (hn : n ≤ d) :
    ∀ T, Maximal (Feasible d n) T ↔ T = Finset.Icc 1 (min n (d - 1)) := by
  have hsub {T : Finset ℕ} (hT : Feasible d n T) : T ⊆ Finset.Icc 1 (min n (d - 1)) := by
    intro i hi
    have hib := hT.1 i hi
    have hine : i ≠ d := fun he => feasible_avoid_clique_size hT (he ▸ hi)
    exact Finset.mem_Icc.mpr ⟨hib.1, by omega⟩
  have hwhole : Feasible d n (Finset.Icc 1 (min n (d - 1))) :=
    feasible_initial (by omega) (by omega)
  intro T
  constructor
  · intro hT
    exact Finset.Subset.antisymm (hsub hT.1) (hT.2 hwhole (hsub hT.1))
  · rintro rfl
    exact ⟨hwhole, fun _ hU _ => hsub hU⟩

private theorem feasible_pair {d n a b : ℕ}
    (ha : 1 ≤ a ∧ a ≤ n) (hb : 1 ≤ b ∧ b ≤ n)
    (hodd : (a + b) % 2 = 1)
    (ha' : ∀ k, a ≠ d + 2 * k) (hb' : ∀ k, b ≠ d + 2 * k) :
    Feasible d n {a, b} := by
  simp only [Feasible, Finset.mem_insert, Finset.mem_singleton]
  refine ⟨?_, ?_, ?_⟩
  · rintro i (rfl | rfl)
    · exact ha
    · exact hb
  · rintro i (rfl | rfl) j (rfl | rfl) k hk <;> omega
  · rintro i (rfl | rfl) k hk
    · exact (ha' k hk).elim
    · exact (hb' k hk).elim

private theorem singleton_no_mixed {d n j : ℕ} (hd : 0 < d)
    (hT : Feasible d n {j}) (k : ℕ) : j ≠ d + 2 * k := by
  intro h
  have hk : k = j := Finset.mem_singleton.mp (hT.2.2 _ (Finset.mem_singleton_self j) _ h)
  omega

private theorem maximal_feasible_nonempty {d n : ℕ} (hd : 2 ≤ d) (hn : 1 ≤ n)
    {T : Finset ℕ} (hT : Maximal (Feasible d n) T) : 1 ≤ T.card := by
  by_contra! h
  have he : T = ∅ := Finset.card_eq_zero.mp (by omega)
  subst T
  have he := hT.2 (feasible_initial (d := d) (k := 1) (by omega) hn) (Finset.empty_subset _)
  have hmem : 1 ∈ Finset.Icc 1 1 := by simp
  simpa using he hmem

private theorem maximal_feasible_large {d n : ℕ} (hd : 3 ≤ d) (hn : d < n)
    {T : Finset ℕ} (hT : Maximal (Feasible d n) T) : 2 ≤ T.card := by
  have hne := maximal_feasible_nonempty (by omega) (by omega) hT
  by_contra! h
  obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp (by omega : T.card = 1)
  let k := if j % 2 = 0 then 1 else 2
  have hk : 1 ≤ k ∧ k < d ∧ (j + k) % 2 = 1 := by dsimp [k]; split <;> omega
  have hj := hT.1.1 j (Finset.mem_singleton_self _)
  have hpair := feasible_pair hj ⟨hk.1, by omega⟩ hk.2.2
    (singleton_no_mixed (by omega) hT.1) (fun l => by omega)
  have hsub : ({j} : Finset ℕ) ⊆ {j, k} := by simp
  have hke : k = j := Finset.mem_singleton.mp (hT.2 hpair hsub (by simp))
  omega

private theorem exists_odd_prime_strict (t : ℕ) (ht : 2 ≤ t) :
    ∃ p, p.Prime ∧ p % 2 = 1 ∧ t < p ∧ p < 2 * t := by
  obtain ⟨p, hp, hlt, hle⟩ := Nat.bertrand t (by omega)
  obtain ⟨a, ha⟩ := hp.odd_of_ne_two (by omega)
  exact ⟨p, hp, by omega, hlt, by omega⟩

private theorem exists_prime_gap (d n : ℕ) (hd : 3 ≤ d) (hn : d < n) :
    ∃ a p, p.Prime ∧ p % 2 = 1 ∧ a % 2 = d % 2 ∧
      1 ≤ a ∧ a < d ∧ d < a + p ∧ a + p ≤ n ∧ a ≤ p ∧ n < a + p + p := by
  let base := if d % 2 = 0 then 2 else 1
  have hex : ∃ p, p.Prime ∧ p % 2 = 1 ∧ n ≤ 2 * p ∧ p + base ≤ n := by
    by_cases h : d % 2 = 0
    · have h4 : 4 ≤ d := by omega
      by_cases he : n % 2 = 0
      · obtain ⟨p, hp, ho, hl, hu⟩ := exists_odd_prime_strict (n / 2 - 1) (by omega)
        refine ⟨p, hp, ho, by omega, ?_⟩
        simp only [base, h, ite_true]
        omega
      · obtain ⟨p, hp, ho, hl, hu⟩ := exists_odd_prime_strict (n / 2) (by omega)
        refine ⟨p, hp, ho, by omega, ?_⟩
        simp only [base, h, ite_true]
        omega
    · obtain ⟨p, hp, ho, hl, hu⟩ := exists_odd_prime_strict (n / 2) (by omega)
      exact ⟨p, hp, ho, by omega, by simpa [base, h] using (show p + 1 ≤ n by omega)⟩
  obtain ⟨p, hp, ho, hl, hu⟩ := hex
  have hp2 := hp.two_le
  have hbase : (1 ≤ base ∧ base ≤ 2) ∧ base % 2 = d % 2 := by dsimp [base]; split <;> omega
  refine ⟨max base (d + 1 - p), p, hp, ho, ?_, ?_⟩
  · by_cases h : d + 1 - p ≤ base
    · rw [max_eq_left h]
      exact hbase.2
    · rw [max_eq_right (by omega)]
      omega
  · omega

private theorem feasible_prime_pair {d n : ℕ} (hd : 3 ≤ d) (hn : d < n) :
    ∃ T, Maximal (Feasible d n) T ∧ T.card = 2 := by
  obtain ⟨a, p, hp, hpodd, hapar, ha, had, hdb, hbn, hap, hlast⟩ := exists_prime_gap d n hd hn
  let b := a + p
  have hab : a < b := by dsimp [b]; have := hp.two_le; omega
  have hpair : Feasible d n {a, b} := by
    refine feasible_pair ⟨ha, by omega⟩ ⟨by omega, hbn⟩ ?_ ?_ ?_ <;> dsimp [b] <;> omega
  refine ⟨{a, b}, ⟨hpair, ?_⟩, by simp [show a ≠ b by omega]⟩
  intro U hU hsub
  have hcard : ({a, b} : Finset ℕ).card = 2 := by simp [show a ≠ b by omega]
  have hu2 := Finset.card_le_card hsub
  rw [hcard] at hu2
  obtain ⟨s, c, hc, hprog⟩ := feasible_progression hU hu2
  obtain ⟨i, hi, hei⟩ := (hprog a).mp (hsub (by simp))
  obtain ⟨j, hj, hej⟩ := (hprog b).mp (hsub (by simp))
  have hij : i < j := by
    by_contra! h
    have hmul := Nat.mul_le_mul_right c h
    omega
  have hcdvd : c ∣ p := by
    refine ⟨j - i, ?_⟩
    rw [Nat.mul_sub_left_distrib]
    rw [Nat.mul_comm c j, Nat.mul_comm c i]
    dsimp [b] at hej
    omega
  rcases (Nat.dvd_prime hp).mp hcdvd with rfl | rfl
  · have hdm : d ∈ U := (hprog d).mpr ⟨d - s, by simp at hei hej; omega, by simp at hei; omega⟩
    exact (feasible_avoid_clique_size hU hdm).elim
  · have hs : 1 ≤ s := (hU.1 s ((hprog s).mpr ⟨0, by omega, by simp⟩)).1
    have hi0 : i = 0 := by
      by_contra! h
      have hm := Nat.mul_le_mul_right c (show 1 ≤ i by omega)
      simp at hm
      omega
    have he : a = s := by simpa [hi0] using hei
    have hj1 : j = 1 := by
      have hm : j * c = 1 * c := by dsimp [b] at hej; simp; omega
      exact Nat.eq_of_mul_eq_mul_right (by omega) hm
    have hu : U.card ≤ 2 := by
      by_contra! hu
      have htop := (hU.1 (s + 2 * c) ((hprog _).mpr ⟨2, hu, rfl⟩)).2
      omega
    exact (Finset.eq_of_subset_of_card_le hsub (by omega)).superset

private theorem feasible_two_clique {n : ℕ} (hn : 1 ≤ n) :
    ∃ T, Maximal (Feasible 2 n) T ∧ T.card = 1 := by
  have hex : ∃ p, p.Prime ∧ p % 2 = 1 ∧ n + 2 < 2 * p ∧ p ≤ n + 2 := by
    by_cases h : n ≤ 2
    · exact ⟨3, by decide, by decide, by omega, by omega⟩
    · obtain ⟨p, hp, hodd, hlo, hhi⟩ := exists_odd_prime_strict ((n + 2) / 2) (by omega)
      exact ⟨p, hp, hodd, by omega, by omega⟩
  obtain ⟨p, hp, hpodd, hpbig, hpmax⟩ := hex
  have hp2 := hp.two_le
  let j := p - 2
  have hj : 1 ≤ j ∧ j ≤ n ∧ j % 2 = 1 := by dsimp [j]; omega
  have hsingleton : Feasible 2 n {j} := by
    simp only [Feasible, Finset.mem_singleton]
    refine ⟨?_, ?_, ?_⟩ <;> intros <;> omega
  refine ⟨{j}, ⟨hsingleton, ?_⟩, by simp⟩
  intro U hU hsub
  by_contra h
  have hu2 : 2 ≤ U.card := by
    have hlt := Finset.card_lt_card (lt_of_le_of_ne hsub (by intro h'; exact h h'.superset))
    rw [Finset.card_singleton] at hlt
    omega
  obtain ⟨a, c, hc, hprog⟩ := feasible_progression hU hu2
  have ha := (hprog a).mpr ⟨0, by omega, by simp⟩
  have ha1 := (hU.1 _ ha).1
  have haodd : a % 2 = 1 := by
    by_contra h
    have hk := hU.2.2 a ha ((a - 2) / 2) (by omega)
    obtain ⟨r, _, he⟩ := (hprog _).mp hk
    omega
  have hab := (hprog (a + c)).mpr ⟨1, by omega, by simp⟩
  have hk := hU.2.2 _ hab ((a + c - 2) / 2) (by omega)
  obtain ⟨r, _, hr⟩ := (hprog _).mp hk
  have hr0 : r = 0 := by
    by_contra hr0
    have hm := Nat.mul_le_mul_right c (show 1 ≤ r by omega)
    simp at hm
    omega
  have hca : c = a + 2 := by simp [hr0] at hr; omega
  obtain ⟨i, _, hi⟩ := (hprog j).mp (hsub (Finset.mem_singleton_self _))
  have hdiv : c ∣ p := by
    refine ⟨i + 1, ?_⟩
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm c i]
    dsimp [j] at hi
    omega
  have hc' : c = p := ((Nat.dvd_prime hp).mp hdiv).resolve_left (by omega)
  have hbound := (hU.1 _ hab).2
  omega

/-- Problem 4.3 of Alsinai and Ahmed for the lower number of lollipops. -/
theorem lower_detour_different_distance (d n : ℕ) (hd : 2 ≤ d) (hn : 1 ≤ n) :
    IsLeast (maximalOrders d n) (lowerFormula d n) := by
  by_cases hd2 : d = 2
  · subst d
    have hvalue : lowerFormula 2 n = 2 := by simp [lowerFormula]
    rw [hvalue]
    obtain ⟨T, hT, hcard⟩ := feasible_two_clique hn
    refine ⟨(maximalOrders_iff hd).mpr (Or.inr ⟨T, hT, by omega⟩), ?_⟩
    intro r hr
    rcases (maximalOrders_iff hd).mp hr with hr | ⟨U, hU, hr⟩
    · omega
    · have := maximal_feasible_nonempty hd hn hU
      omega
  · by_cases hnshort : n ≤ d
    · let k := min n (d - 1)
      have hcard : (Finset.Icc 1 k).card = k := by simp
      have hvalue : lowerFormula d n = k + 1 := by
        simp only [lowerFormula, hd2, ite_false, k]
        split <;> (try split) <;> omega
      rw [hvalue]
      have hmax := maximal_feasible_short (by omega : 0 < d) hnshort
      refine ⟨(maximalOrders_iff hd).mpr (Or.inr ⟨Finset.Icc 1 k, (hmax _).mpr rfl, by omega⟩), ?_⟩
      intro r hr
      rcases (maximalOrders_iff hd).mp hr with hr | ⟨U, hU, hr⟩
      · dsimp [k]
        omega
      · have he : U = Finset.Icc 1 k := (hmax _).mp hU
        rw [he, hcard] at hr
        omega
    · have hd3 : 3 ≤ d := by omega
      have hnlong : d < n := by omega
      have hvalue : lowerFormula d n = 3 := by
        simp [lowerFormula, hd2, show ¬ n < d by omega, show n ≠ d by omega]
      rw [hvalue]
      obtain ⟨T, hT, hcard⟩ := feasible_prime_pair hd3 hnlong
      refine ⟨(maximalOrders_iff hd).mpr (Or.inr ⟨T, hT, by omega⟩), ?_⟩
      intro r hr
      rcases (maximalOrders_iff hd).mp hr with hr | ⟨U, hU, hr⟩
      · omega
      · have := maximal_feasible_large hd3 hnlong hU
        omega

end AlsinaiAhmed.Lollipop
