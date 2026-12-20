/- GID: D5/S3/Combinatorics/Graph/BalancedDoubleStars/FiveLeafClauses
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/BalancedDoubleStars/FiveLeafClauses
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Tactic.Sat.FromLRAT]
   utility: none
   digest: Soundness of the degree and root-row clauses for five-leaf certificates. -/

import D5.S3.Combinatorics.Graph.BalancedDoubleStars.FiveLeafNormalization

/-! Clause semantics for the degree-restricted formulas.
The shared coloring clauses use the same edge, threshold and common-neighbor semantics
as the smaller cases. The prefix variables here start after the root. -/

set_option autoImplicit false
set_option maxRecDepth 10000

namespace D5.S3.Combinatorics.Graph.BalancedDoubleStars.FiveLeaf

open Finset ColoringConstraints ColoringCertificates
open Lean Meta

private def RootPrior (χ : Coloring 5) (x y w : V) : Prop :=
  ∀ z : V, z < w → z ≠ 0 → z ≠ x → z ≠ y → color χ x z = color χ y z

private theorem not_orList_member {U : Type*} {P : U → Prop} {l : List U}
    (h : ¬ OrList (l.map P)) : ∀ x ∈ l, ¬ P x :=
  fun x hx hp => h (OrList.of_list ⟨x,hx,hp⟩)

private theorem degree_floor (χ : Coloring 5) (r s : Nat) (h : LowerBound χ r s)
    (x : V) (c : C) :
    OrList [Threshold χ x c (incident x) r] :=
  Or.inl ((threshold_final ..).2 (h.1 x c))

private theorem degree_ceiling (χ : Coloring 5) (s : Nat) (h : LowerBound χ 3 s) (x : V) (c : C) :
    OrList [¬Threshold χ x c (incident x) 6] := by
  simp only [OrList,or_false,threshold_final]
  have hm := max_of_min_three h.1 x c
  omega

private theorem degree_second (χ : Coloring 5) (r s : Nat) (h : LowerBound χ r s)
    (x : V) (c d : C) (hne : c ≠ d) :
    OrList [Threshold χ x c (incident x) (r + 1),
      Threshold χ x d (incident x) s] := by
  simp only [OrList,or_false,threshold_final]
  exact h.2 x c d hne

private theorem root_unit (χ : Coloring 5) (r s : Nat) (h : RootRow χ r s) (y : V) (c : C)
    (hne : y ≠ 0) (hc : (if y.val ≤ r then (0 : C) else if y.val ≤ r + s then 1 else 2) = c) :
    OrList [Edge χ 0 y c] :=
  Or.inl ((edge_color ..).2 ⟨hne.symm,(h y hne).trans hc⟩)

private theorem root_swap_clause (χ : Coloring 5) (r s : Nat) (hroot : RootRow χ r s)
    (hswap : SwapOrder χ) (x y w : V) (c d : C)
    (hx : x ≠ 0) (hxy : x < y) (hw : w ≠ 0) (hwx : w ≠ x) (hwy : w ≠ y)
    (hcd : c < d)
    (hrootcolors : (if x.val ≤ r then (0 : C) else if x.val ≤ r + s then 1 else 2) =
      (if y.val ≤ r then (0 : C) else if y.val ≤ r + s then 1 else 2)) :
    OrList [¬RootPrior χ x y w, ¬Edge χ x w d, ¬ Edge χ y w c] := by
  simp only [OrList,or_false]
  by_contra! hh
  have hy : y ≠ 0 := fun he => (Fin.not_lt_zero x) (he ▸ hxy)
  have hsame := (hroot x hx).trans (hrootcolors.trans (hroot y hy).symm)
  have hle := hswap x y w hxy hx hw hwx hwy hsame hh.1
  rw [((edge_color ..).mp hh.2.1).2,((edge_color ..).mp hh.2.2).2] at hle
  exact hcd.not_ge hle

private theorem root_prior_first (χ : Coloring 5) (x y w : V)
    (h : ∀ z : V, z < w → z ≠ 0 → z ≠ x → z ≠ y → False) :
    RootPrior χ x y w := fun z hz h0 hx hy => (h z hz h0 hx hy).elim

private theorem root_prior_extend (χ : Coloring 5) (x y w n : V) (c : C)
    (h : ∀ z : V, z < n → z ≠ 0 → z ≠ x → z ≠ y → z < w ∨ z = w) :
    OrList [¬RootPrior χ x y w, ¬Edge χ x w c, ¬ Edge χ y w c, RootPrior χ x y n] := by
  simp only [OrList,or_false]
  by_contra! hh
  apply hh.2.2.2
  intro z hzn h0 hx hy
  rcases h z hzn h0 hx hy with hz | rfl
  · exact hh.1 z hz h0 hx hy
  · exact ((edge_color ..).mp hh.2.1).2.trans ((edge_color ..).mp hh.2.2.1).2.symm

private theorem High.clauses_of_three {χ : Coloring 5} (h : Bad χ) (x : V) (c : C)
    (ys : List V) (hcnt : #((x :: ys).toFinset) = 10) :
    OrList (Threshold χ x c (incident x) 2 ::
      ys.map (fun y => Threshold χ y c (incident y) 6)) := by
  change Threshold χ x c (incident x) 2 ∨ OrList _
  rw [threshold_final]
  by_contra! hh
  have hxx : degree χ x c ≤ 1 := by omega
  have hhigh := Bad.three_high_of_one h x c hxx
  have hsum := high_light_sum χ c
  have hsub : (x :: ys).toFinset ⊆ Light χ c := by
    intro y hy
    refine mem_filter.mpr ⟨mem_univ y,?_⟩
    rcases List.mem_cons.mp (List.mem_toFinset.mp hy) with rfl | hm
    · omega
    · have hy' := not_orList_member hh.2 y hm
      rw [threshold_final] at hy'
      omega
  have h := card_le_card hsub
  omega

private theorem High.clauses_of_one {χ : Coloring 5} (h : Bad χ) (x : V) (c : C)
    (ys : List V) (hall : ∀ y : V, y ≠ x → y ∈ ys) :
    OrList (Threshold χ x c (incident x) 3 ::
      ys.map (fun y => Threshold χ y c (incident y) 6)) := by
  change Threshold χ x c (incident x) 3 ∨ OrList _
  rw [threshold_final]
  by_contra! hh
  obtain ⟨y,hy,hh'⟩ := Bad.one_high_of_two h x c (by omega)
  exact not_orList_member hh.2 y (hall y hy) ((threshold_final ..).mpr hh')

private theorem leaf_clause {χ : Coloring 5} (h : Bad χ) (x w y : V) (c : C)
    (hxy : x ≠ y) (hwy : w ≠ y) :
    OrList [Threshold χ x c (incident x) 2, ¬ Edge χ x w c,
      Threshold χ y c (incident y) 6, Edge χ w y c] := by
  simp only [OrList,or_false,threshold_final]
  by_contra! hh
  exact hh.2.2.2 ((edge_mem ..).mpr (Bad.degree_one_close h hxy hwy
    (by omega) (by omega) ((edge_mem ..).mp hh.2.1)))

private def rootPrior (χ : Expr) (x y w : Nat) : Expr :=
  mkApp4 (mkConst ``RootPrior) χ (v 5 x) (v 5 y) (v 5 w)

def decodeAtom (χ : Expr) : String × List Nat → MetaM Expr
  | ("p", [x, y, w]) => pure (rootPrior χ x y w)
  | row => decodedAtom 5 χ row

/-- Prove the exact disjunction described by a clause tag for this partition. -/
def deriveClause (χ bad lower root swapOrder : Expr) (r s : Nat)
    (tag : String × List Nat) : MetaM Expr := do
  let tag ← match tag with
    | ("step", i :: x :: k :: n :: j :: y :: []) =>
        if j == 1 then pure tag else do
          let some i := (#[0, 1, 2, 2, 3] : Array Nat)[i]?
            | throwError "invalid threshold clause index {i}"
          pure ("step", [i, x, k, n, j, y])
    | _ => pure tag
  deriveColoringClause 5 χ bad tag fun row => do
    let vertex := v 5
    let neg (e : Expr) := mkApp (mkConst ``Not) e
    let instantiate (name : Name) (args : Array Expr) (conditions : Nat) :=
      closedArguments (mkAppN (mkConst name) (#[χ] ++ args)) conditions
    let withoutInitialPrior (x y w : Nat) (q : Expr) (qs : List Expr)
        (proof : Expr) (withPrior : Nat) : MetaM Expr := do
      if withPrior != 0 then return proof
      let h ← instantiate ``root_prior_first #[vertex x, vertex y, vertex w] 1
      let qs ← mkListLit (mkSort .zero) qs
      return mkApp5 (mkConst ``discard_prior) (rootPrior χ x y w) q qs h proof
    match row with
    | ("lower", [x, k, _]) =>
        instantiate ``degree_floor #[toExpr r, toExpr s, lower, vertex x, c k] 0
    | ("maxFive", [x, k]) =>
        instantiate ``degree_ceiling #[toExpr s, lower, vertex x, c k] 0
    | ("second", [x, k, m, _, _]) =>
        instantiate ``degree_second #[toExpr r, toExpr s, lower, vertex x, c k, c m] 1
    | ("root", [y, k]) =>
        instantiate ``root_unit #[toExpr r, toExpr s, root, vertex y, c k] 2
    | ("swap", [x, y, w, k, m, b]) =>
        let proof ← instantiate ``root_swap_clause
          #[toExpr r, toExpr s, root, swapOrder, vertex x, vertex y, vertex w, c k, c m] 7
        withoutInitialPrior x y w (neg (edge 5 χ x w m)) [neg (edge 5 χ y w k)] proof b
    | ("prefix", [x, y, w, n, k, b]) =>
        let proof ← instantiate ``root_prior_extend #[vertex x, vertex y, vertex w, vertex n, c k] 1
        withoutInitialPrior x y w (neg (edge 5 χ x w k))
          [neg (edge 5 χ y w k), rootPrior χ x y n] proof b
    | ("threeHigh", x :: k :: ys) =>
        instantiate ``High.clauses_of_three #[bad, vertex x, c k, toExpr (ys.map vertexValue)] 1
    | ("oneHigh", x :: k :: ys) =>
        instantiate ``High.clauses_of_one #[bad, vertex x, c k, toExpr (ys.map vertexValue)] 1
    | ("leaf", [x, w, y, k]) =>
        instantiate ``leaf_clause #[bad, vertex x, vertex w, vertex y, c k] 2
    | _ => throwError "unrecognized five-leaf clause {row}"
where
  vertexValue := Fin.ofNat 12

end D5.S3.Combinatorics.Graph.BalancedDoubleStars.FiveLeaf
