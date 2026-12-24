/- GID: D5/S3/Combinatorics/Graph/WordRepresentability/ChoiKimKimQ61Refutation
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/WordRepresentability/ChoiKimKimQ61Refutation
   mirror-E: none(waiver:kernel-checked-refutation)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Combinatorics/Graph/WordRepresentability/ChoiKimKimQ61Refutation.claim; result=D5/S3/Combinatorics/Graph/WordRepresentability/ChoiKimKimQ61Refutation.result; claim=D5/S3/Combinatorics/Graph/WordRepresentability/ChoiKimKimQ61Refutation.claim
   digest: A 27-vertex categorical product of triangles refutes safe edge contraction. -/

import D5.S3.Combinatorics.Graph.ErdosGyarfasBridgeContraction
import D5.S3.Combinatorics.Graph.StarDecompositions.Orientations
import D5.S3.Combinatorics.Graph.Walks.GallaiRoy

/-! A counterexample to Question 6.1 of Choi, Kim and Kim, arXiv:1810.11620v1. -/

namespace ChoiKimKimQ61

open D5.S3.Combinatorics.Graph.ErdosGyarfasBridgeContraction (ContractVertex contraction)
open D5.S3.Combinatorics.Graph.StarDecompositions (Orientation)
open GallaiRoy (IsDirectedPath)
open Relation (TransGen)

private def Acyclic {V : Type} (arc : V → V → Prop) : Prop :=
  ∀ v, ¬ TransGen arc v v

private def CompletesPath {V : Type} (arc : V → V → Prop) : Prop :=
  ∀ (n : ℕ) (hn : 4 ≤ n) (p : Fin n → V), IsDirectedPath arc p →
    arc (p ⟨0, by omega⟩) (p ⟨n - 1, by omega⟩) →
    ∀ i j : Fin n, i < j → arc (p i) (p j)

private def SemiTransitivelyOrientable {V : Type} (G : SimpleGraph V) : Prop :=
  ∃ o : Orientation G, Acyclic o.Arc ∧ CompletesPath o.Arc

/-- Every finite semi-transitively orientable simple graph with an edge has an edge
whose simple contraction admits a semi-transitive orientation. -/
def claim : Prop :=
  ∀ (V : Type) [Finite V] (G : SimpleGraph V), (∃ u v, G.Adj u v) →
    SemiTransitivelyOrientable G →
    ∃ u v, G.Adj u v ∧ SemiTransitivelyOrientable (contraction G u v)

private abbrev CubeVertex := Fin 3 × Fin 3 × Fin 3

private def cube : SimpleGraph CubeVertex where
  Adj x y := x.1 ≠ y.1 ∧ x.2.1 ≠ y.2.1 ∧ x.2.2 ≠ y.2.2
  symm := ⟨fun _ _ h => ⟨Ne.symm h.1, Ne.symm h.2.1, Ne.symm h.2.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private def cubeArc (x y : CubeVertex) : Prop :=
  cube.Adj x y ∧ x.1 < y.1

private theorem cube_orientable : SemiTransitivelyOrientable cube := by
  have hXor (x y : CubeVertex) (h : cube.Adj x y) :
      cubeArc x y ↔ ¬ cubeArc y x := by
    simp only [cubeArc, h, h.symm, true_and, not_lt]
    exact ⟨le_of_lt, fun hle => lt_of_le_of_ne hle h.1⟩
  obtain ⟨o, ho⟩ := Orientation.exists_of_arcs cubeArc (fun _ _ h => h.1) hXor
  have increasing {x y} (h : o.Arc x y) : x.1 < y.1 := ((ho x y).mp h).2
  refine ⟨o, ?_, ?_⟩
  · intro x cycle
    have reaches {y} (h : TransGen o.Arc x y) : x.1 < y.1 := by
      induction h with
      | single h => exact increasing h
      | tail _ h ih => exact lt_trans ih (increasing h)
    exact (lt_irrefl x.1) (reaches cycle)
  · intro n hn p hp _ _ _ _
    have h0 := increasing (hp.2 0 (by omega))
    have h1 := increasing (hp.2 1 (by omega))
    have h2 := increasing (hp.2 2 (by omega))
    change (p ⟨0, by omega⟩).1.val < (p ⟨1, by omega⟩).1.val at h0
    change (p ⟨1, by omega⟩).1.val < (p ⟨2, by omega⟩).1.val at h1
    change (p ⟨2, by omega⟩).1.val < (p ⟨3, by omega⟩).1.val at h2
    have h3 := (p ⟨3, by omega⟩).1.isLt
    omega

/-! The wheel has hub 0 and rim 1,2,3,4,5 in cyclic order. Its ten canonical
edge directions are from hub to rim and clockwise around the rim. -/

private def rim (i : Fin 5) : Fin 6 := i.succ

private def wheelEdge (k : Fin 10) : Fin 6 × Fin 6 :=
  if h : k.val < 5 then (0, rim ⟨k.val, h⟩)
  else
    let i : Fin 5 := ⟨k.val - 5, by omega⟩
    (rim i, rim (i + 1))

/-- Index of an edge and whether the ordered pair is in its canonical direction. -/
private def wheelCode (u v : Fin 6) : Option (Fin 10 × Bool) :=
  if u = v then none
  else if u = 0 then some (⟨v.val - 1, by omega⟩, true)
  else if v = 0 then some (⟨u.val - 1, by omega⟩, false)
  else if v.val = u.val % 5 + 1 then some (⟨u.val + 4, by omega⟩, true)
  else if u.val = v.val % 5 + 1 then some (⟨v.val + 4, by omega⟩, false)
  else none

private def wheelAdj (u v : Fin 6) : Prop := (wheelCode u v).isSome = true

private local instance : DecidableRel wheelAdj := fun u v =>
  inferInstanceAs (Decidable ((wheelCode u v).isSome = true))

private def HasCodeEndpoints (u v : Fin 6) : Prop :=
  match wheelCode u v with
  | none => True
  | some (k, forward) => wheelEdge k = if forward then (u, v) else (v, u)

private local instance (u v : Fin 6) : Decidable (HasCodeEndpoints u v) := by
  unfold HasCodeEndpoints
  split <;> infer_instance

private theorem wheelCode_endpoints : ∀ u v, HasCodeEndpoints u v := by
  decide

private def wheelArc (bits : BitVec 10) (u v : Fin 6) : Prop :=
  match wheelCode u v with
  | none => False
  | some (k, forward) => bits.getLsbD k.val = forward

private local instance (bits : BitVec 10) : DecidableRel (wheelArc bits) := fun u v => by
  unfold wheelArc
  split <;> infer_instance

private theorem wheelArc_sound (arc : Fin 6 → Fin 6 → Prop)
    (xor : ∀ u v, wheelAdj u v → (arc u v ↔ ¬ arc v u)) :
    ∃ bits : BitVec 10, ∀ u v, wheelArc bits u v → arc u v := by
  classical
  let directions (k : Fin 10) := decide (arc (wheelEdge k).1 (wheelEdge k).2)
  let bits : BitVec 10 := (BitVec.ofBoolListLE (List.ofFn directions)).cast (by simp)
  have bit_spec (k : Fin 10) : bits.getLsbD k.val = directions k := by
    dsimp only [bits]
    rw [BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by simp)]
    simp only [Option.getD_some, List.getElem_ofFn]
  refine ⟨bits, fun u v huv => ?_⟩
  have endpoints := wheelCode_endpoints u v
  cases hcode : wheelCode u v with
  | none => simp [wheelArc, hcode] at huv
  | some code =>
    obtain ⟨k, forward⟩ := code
    simp only [wheelArc, hcode, bit_spec, directions] at huv
    unfold HasCodeEndpoints at endpoints
    rw [hcode] at endpoints
    have hadj : wheelAdj u v := by simp [wheelAdj, hcode]
    cases forward
    · change wheelEdge k = (v, u) at endpoints
      rw [endpoints] at huv
      exact (xor u v hadj).mpr (of_decide_eq_false huv)
    · change wheelEdge k = (u, v) at endpoints
      rw [endpoints] at huv
      exact of_decide_eq_true huv

private def triangles : List (Fin 6 × Fin 6 × Fin 6) :=
  (List.finRange 5).flatMap fun i => [(0, rim i, rim (i + 1)), (0, rim (i + 1), rim i)]

private def rimCycles : List (Fin 6 × Fin 6 × Fin 6 × Fin 6 × Fin 6) :=
  [(1, 2, 3, 4, 5), (5, 4, 3, 2, 1)]

/-- The four rotations of each traversal direction of each hub square. -/
private def squarePaths : List (Fin 6 × Fin 6 × Fin 6 × Fin 6) :=
  (List.finRange 5).flatMap fun i =>
    let a : Fin 6 := 0
    let b := rim i
    let c := rim (i + 1)
    let d := rim (i + 2)
    [(a, b, c, d), (b, c, d, a), (c, d, a, b), (d, a, b, c),
     (d, c, b, a), (c, b, a, d), (b, a, d, c), (a, d, c, b)]

private theorem squarePaths_incomplete :
    ∀ q ∈ squarePaths,
      Function.Injective (![q.1, q.2.1, q.2.2.1, q.2.2.2] : Fin 4 → Fin 6) ∧
        (¬ wheelAdj q.1 q.2.2.1 ∨ ¬ wheelAdj q.2.1 q.2.2.2) := by
  change ∀ q ∈ squarePaths,
    (∀ i j, (![q.1, q.2.1, q.2.2.1, q.2.2.2] : Fin 4 → Fin 6) i =
      ![q.1, q.2.1, q.2.2.1, q.2.2.2] j → i = j) ∧ _
  decide

private def HasObstruction (arc : Fin 6 → Fin 6 → Prop) : Prop :=
  (∃ t ∈ triangles, arc t.1 t.2.1 ∧ arc t.2.1 t.2.2 ∧ arc t.2.2 t.1) ∨
  (∃ c ∈ rimCycles, arc c.1 c.2.1 ∧ arc c.2.1 c.2.2.1 ∧ arc c.2.2.1 c.2.2.2.1 ∧
    arc c.2.2.2.1 c.2.2.2.2 ∧ arc c.2.2.2.2 c.1) ∨
  (∃ q ∈ squarePaths,
    arc q.1 q.2.1 ∧ arc q.2.1 q.2.2.1 ∧ arc q.2.2.1 q.2.2.2 ∧ arc q.1 q.2.2.2)

private local instance (arc : Fin 6 → Fin 6 → Prop) [DecidableRel arc] :
    Decidable (HasObstruction arc) := by
  unfold HasObstruction
  infer_instance

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem wheel_finite_check :
    ∀ bits : Fin 1024, HasObstruction (wheelArc (BitVec.ofFin bits)) := by
  decide +kernel

private theorem no_wheel_orientation (arc : Fin 6 → Fin 6 → Prop)
    (adj : ∀ u v, arc u v → wheelAdj u v)
    (xor : ∀ u v, wheelAdj u v → (arc u v ↔ ¬ arc v u))
    (acyclic : Acyclic arc) (complete : CompletesPath arc) : False := by
  obtain ⟨bits, liftArc⟩ := wheelArc_sound arc xor
  have obs := wheel_finite_check bits.toFin
  change HasObstruction (wheelArc bits) at obs
  rcases obs with ⟨t, _, ab, bc, ca⟩ | ⟨c, _, ab, bc, cd, de, ea⟩ | ⟨q, hq, ab, bc, cd, ad⟩
  · exact acyclic t.1 (((TransGen.single (liftArc _ _ ab)).tail (liftArc _ _ bc)).tail
      (liftArc _ _ ca))
  · exact acyclic c.1 (((((TransGen.single (liftArc _ _ ab)).tail (liftArc _ _ bc)).tail
      (liftArc _ _ cd)).tail (liftArc _ _ de)).tail (liftArc _ _ ea))
  · obtain ⟨hp, missing⟩ := squarePaths_incomplete q hq
    let p : Fin 4 → Fin 6 := ![q.1, q.2.1, q.2.2.1, q.2.2.2]
    have path : IsDirectedPath arc p := by
      refine ⟨hp, fun i hi => ?_⟩
      obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      · exact liftArc _ _ ab
      · exact liftArc _ _ bc
      · exact liftArc _ _ cd
    have closing : arc (p ⟨0, by decide⟩) (p ⟨4 - 1, by decide⟩) :=
      liftArc q.1 q.2.2.2 ad
    have full := complete 4 (by decide) p path closing
    rcases missing with hac | hbd
    · exact hac (adj _ _ (full 0 2 (by decide)))
    · exact hbd (adj _ _ (full 1 3 (by decide)))

/-! The stated W₅ in the contraction of 000 and 111, and its transport. -/

private def a : CubeVertex := (0, 0, 0)
private def b : CubeVertex := (1, 1, 1)

private theorem canonical_edge : cube.Adj a b := by
  change (0 : Fin 3) ≠ 1 ∧ (0 : Fin 3) ≠ 1 ∧ (0 : Fin 3) ≠ 1
  decide

private def wheelPoint : Fin 6 → CubeVertex :=
  ![a, (2, 0, 0), (0, 2, 2), (2, 1, 1), (0, 0, 2), (1, 2, 1)]

private theorem wheelPoint_injective : Function.Injective wheelPoint := by
  change ∀ i j, wheelPoint i = wheelPoint j → i = j
  decide

private theorem wheelPoint_ne : ∀ i, wheelPoint i ≠ b := by
  decide

private def canonicalWheel (i : Fin 6) : ContractVertex b :=
  ⟨wheelPoint i, wheelPoint_ne i⟩

private theorem contraction_adj {V : Type} {G : SimpleGraph V} {u v : V}
    {x y : ContractVertex v} :
    (contraction G u v).Adj x y ↔ x.val ≠ y.val ∧
      (G.Adj x.val y.val ∨ (x.val = u ∧ G.Adj v y.val) ∨ (y.val = u ∧ G.Adj x.val v)) := by
  change (_ ∧ _) ↔ (_ ∧ _)
  rw [Subtype.coe_injective.ne_iff]

private local instance : DecidableRel cube.Adj := fun x y =>
  inferInstanceAs (Decidable (x.1 ≠ y.1 ∧ x.2.1 ≠ y.2.1 ∧ x.2.2 ≠ y.2.2))

private theorem canonical_adj :
    ∀ i j, (contraction cube a b).Adj (canonicalWheel i) (canonicalWheel j) ↔ wheelAdj i j := by
  simp only [contraction_adj]
  decide

/-- Swap 0 into position x, then swap the resulting position of 1 into y.
The second swap fixes x because the endpoints differ. -/
private def symbolPerm (x y : Fin 3) : Equiv.Perm (Fin 3) :=
  (Equiv.swap 0 x).trans (Equiv.swap (Equiv.swap 0 x 1) y)

private theorem symbolPerm_zero {x y : Fin 3} (h : x ≠ y) : symbolPerm x y 0 = x := by
  have h' : x ≠ Equiv.swap 0 x 1 := by
    simpa only [Equiv.swap_apply_left] using
      (Equiv.swap 0 x).injective.ne (show (0 : Fin 3) ≠ 1 by decide)
  simp [symbolPerm, Equiv.swap_apply_of_ne_of_ne h' h]

private theorem symbolPerm_one (x y : Fin 3) : symbolPerm x y 1 = y := by
  simp [symbolPerm]

private def cubePerm (u v : CubeVertex) : Equiv.Perm CubeVertex :=
  (symbolPerm u.1 v.1).prodCongr
    ((symbolPerm u.2.1 v.2.1).prodCongr (symbolPerm u.2.2 v.2.2))

private theorem cubePerm_a {u v : CubeVertex} (h : cube.Adj u v) : cubePerm u v a = u := by
  rcases u with ⟨x, y, z⟩
  simp [cubePerm, a, symbolPerm_zero h.1, symbolPerm_zero h.2.1, symbolPerm_zero h.2.2]

private theorem cubePerm_b (u v : CubeVertex) : cubePerm u v b = v := by
  rcases v with ⟨x, y, z⟩
  simp [cubePerm, b, symbolPerm_one]

private theorem cubePerm_adj (u v x y : CubeVertex) :
    cube.Adj (cubePerm u v x) (cubePerm u v y) ↔ cube.Adj x y := by
  simp [cube, cubePerm]

private def transportedWheel {u v : CubeVertex} (i : Fin 6) : ContractVertex v :=
  ⟨cubePerm u v (wheelPoint i), fun h =>
    wheelPoint_ne i ((cubePerm u v).injective (h.trans (cubePerm_b u v).symm))⟩

private theorem transportedWheel_injective (u v : CubeVertex) :
    Function.Injective (transportedWheel (u := u) (v := v)) := by
  intro i j h
  exact wheelPoint_injective ((cubePerm u v).injective (congrArg Subtype.val h))

private theorem transportedWheel_adj {u v : CubeVertex} (h : cube.Adj u v) (i j : Fin 6) :
    (contraction cube u v).Adj (transportedWheel (u := u) i) (transportedWheel (u := u) j) ↔
      wheelAdj i j := by
  rw [← canonical_adj i j, contraction_adj, contraction_adj]
  have ha := cubePerm_a h
  have hb := cubePerm_b u v
  have hadj := cubePerm_adj u v
  simp only [transportedWheel, canonicalWheel]
  generalize cubePerm u v = e at ha hb hadj ⊢
  rw [← ha, ← hb]
  simp only [Equiv.apply_eq_iff_eq, e.injective.ne_iff, hadj]

private theorem contraction_not_orientable {u v : CubeVertex} (h : cube.Adj u v) :
    ¬ SemiTransitivelyOrientable (contraction cube u v) := by
  rintro ⟨orientation, acyclic, complete⟩
  let f := transportedWheel (u := u) (v := v)
  let arc : Fin 6 → Fin 6 → Prop := fun i j => orientation.Arc (f i) (f j)
  have adj (i j) (hij : arc i j) : wheelAdj i j := by
    obtain ⟨hadj, _⟩ := hij
    exact (transportedWheel_adj h i j).mp hadj
  have xor (i j) (hij : wheelAdj i j) : arc i j ↔ ¬ arc j i :=
    orientation.arc_xor ((transportedWheel_adj h i j).mpr hij)
  apply no_wheel_orientation arc adj xor
  · intro i cycle
    exact acyclic (f i) (cycle.lift f fun _ _ h => h)
  · intro n hn p hp closing i j hij
    have lifted : IsDirectedPath orientation.Arc (f ∘ p) :=
      ⟨(transportedWheel_injective u v).comp hp.1, hp.2⟩
    exact complete n hn (f ∘ p) lifted closing i j hij

/-- The categorical cube of three triangles refutes Question 6.1. -/
theorem result : ¬ claim := by
  intro safe
  obtain ⟨u, v, h, orientation⟩ :=
    safe CubeVertex cube ⟨a, b, canonical_edge⟩ cube_orientable
  exact contraction_not_orientable h orientation

end ChoiKimKimQ61
