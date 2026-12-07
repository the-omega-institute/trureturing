/- GID: D5/S3/Geometry/AngularReadouts/LaminarSlotGates
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/LaminarSlotGates
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Explicit sparse binary gate lists compute the noncrossing visible polynomial with linear arithmetic size and formal degree at most the number of frames. -/
import D5.S3.Geometry.AngularReadouts.LaminarSlotCircuit

namespace D5.S3.Geometry.AngularReadouts.LaminarSlotGates
open IntervalTape FreeSlotPolynomial LaminarSlotWindows LaminarSlotPolynomial LaminarSlotCircuit MvPolynomial
set_option autoImplicit false

/-- A leaf entry adds an input to its destination wire. A fork entry multiplies
two child wires and adds the product to its destination. Accumulators start at zero. -/
inductive Network (G : Type) : ℕ → Type
  | empty : Network G 0
  | leaf (entries : Finset (Name × Finset G)) : Network G 1
  | fork {k l : ℕ} (left : Network G k) (right : Network G l) (entries : Finset ((Finset G × Finset G) × Finset G)) : Network G (k+l)

abbrev Net := Network (Fin 9)

variable {G : Type} [Zero G] [DecidableEq G] [Fintype G]

def outputs {n : ℕ} : Network G n → Finset (Finset G)
  | .empty => {{0}}
  | .leaf es => es.image Prod.snd
  | .fork _ _ es => es.image Prod.snd

def emit {n : ℕ} : Routed G n → Network G n
  | .empty => .empty
  | .leaf f => .leaf (Finset.univ.image (fun s => (s,f s)))
  | .fork l r f =>
    let x := emit l
    let y := emit r
    .fork x y ((outputs x ×ˢ outputs y).image (fun p => (p,f p.1 p.2)))

variable {R : Type*} [CommSemiring R]

def read {n : ℕ} (c : Network G n) (v : Fin n → Name → R) : Finset G → R :=
  match c with
  | .empty => fun t => if t={0} then 1 else 0
  | .leaf es => fun t => ∑ e ∈ es, if e.2=t then v 0 e.1 else 0
  | @Network.fork _ k m l r es =>
    let x := read l (fun i => v (i.castAdd m))
    let y := read r (fun j => v (j.natAdd k))
    fun t => ∑ e ∈ es, if e.2=t then x e.1.1*y e.1.2 else 0

omit [Fintype G] in
theorem absent {n : ℕ} (c : Network G n) (v : Fin n → Name → R) (t : Finset G)
    (out : t ∉ outputs c) : read c v t=0 := by
  cases c with
  | empty => exact ite_eq_right (by simpa [outputs] using out)
  | leaf es =>
    exact Finset.sum_eq_zero (fun e he => ite_eq_right (fun eq => out (Finset.mem_image.mpr ⟨e,he,eq⟩)))
  | fork l r es =>
    exact Finset.sum_eq_zero (fun e he => ite_eq_right (fun eq => out (Finset.mem_image.mpr ⟨e,he,eq⟩)))

omit [Zero G] in
private theorem extend (A B : Finset (Finset G)) (x y : Finset G → R) (f : Finset G → Finset G → Finset G) (t : Finset G)
    (hx : ∀ i ∉ A, x i=0) (hy : ∀ j ∉ B, y j=0) :
    (∑ p ∈ A ×ˢ B, if f p.1 p.2=t then x p.1*y p.2 else 0) =
    ∑ i : Finset G, ∑ j : Finset G, if f i j=t then x i*y j else 0 := by
  rw [← Fintype.sum_prod_type (fun p : Finset G × Finset G => if f p.1 p.2=t then x p.1*y p.2 else 0)]
  apply Finset.sum_subset (Finset.subset_univ _)
  intro p _ out
  by_cases h : p.1 ∈ A
  · have bad : p.2 ∉ B := fun h' => out (Finset.mem_product.mpr ⟨h,h'⟩)
    simp [hy _ bad]
  · simp [hx _ h]

theorem read_emit {n : ℕ} (t : Routed G n) (v : Fin n → Name → R) (z : Finset G) :
    read (emit t) v z = wires t v z := by
  induction t generalizing z with
  | empty => rfl
  | leaf f =>
    simp only [emit,read,wires,weight]
    rw [Finset.sum_image (fun _ _ _ _ eq => congrArg Prod.fst eq)]
  | @fork k m l r route ih jh =>
    simp only [emit,read,wires]
    rw [Finset.sum_image (fun _ _ _ _ eq => congrArg Prod.fst eq)]
    rw [extend _ _ _ _ route z (absent (emit l) _) (absent (emit r) _)]
    simp_rw [ih,jh]

/-- Only the nonempty root wires contribute to the one designated output. -/
def live {n : ℕ} (c : Net n) := (outputs c).filter (fun z => z.Nonempty)

def evaluate {n : ℕ} (c : Net n) (v : Fin n → Name → R) := ∑ t ∈ live c, read c v t

theorem evaluate_emit {n : ℕ} (t : Layer n) (v : Fin n → Name → R) :
    evaluate (emit t) v = ∑ z : State, if z.Nonempty then wires t v z else 0 := by
  simp only [evaluate,live,Finset.sum_filter]
  rw [← funext (read_emit t v)]
  apply Finset.sum_subset (Finset.subset_univ _)
  intro z _ out; simp [absent _ v z out]

/-- An inconsistent empty window can return the constant zero without allocating the circuit. -/
def build (n : ℕ) (ws : List Window) : Option (Net n) :=
  if inputs n ws then some (emit (segment ws 0 n)) else none

def run {n : ℕ} (c : Option (Net n)) (v : Fin n → Name → R) : R :=
  c.elim 0 (fun t => evaluate t v)

theorem polynomial (n : ℕ) (ws : List Window) (lam : Laminar ws) (fit : ∀ w ∈ ws, Fits n w) :
    run (build n ws) (fun i s => X (i,s)) = unrestricted n ws := by
  rw [← LaminarSlotCircuit.polynomial n ws lam fit]
  unfold build output
  split <;> simp [run,evaluate_emit]

def innerGates {n : ℕ} : Network G n → ℕ
  | .empty => 0
  | .leaf es => es.card
  | .fork l r es => innerGates l+innerGates r+2*es.card

def gateCount {n : ℕ} (c : Option (Net n)) := c.elim 0 (fun t => innerGates t+(live t).card)

private theorem out_bound {n : ℕ} (c : Net n) : (outputs c).card ≤ 512 :=
  state_count ▸ Finset.card_le_univ (outputs c)

private theorem join_bound {k l : ℕ} (x : Net k) (y : Net l) (f : State → State → State) :
    ((outputs x ×ˢ outputs y).image (fun p => (p,f p.1 p.2))).card ≤ 512^2 := by
  apply Finset.card_image_le.trans
  rw [Finset.card_product,pow_two]
  exact Nat.mul_le_mul (out_bound x) (out_bound y)

private theorem inner_bound (ws : List Window) (a n : ℕ) :
    innerGates (emit (segment ws a n)) ≤ 36*n + 524288*(n-1) := by
  induction n using Nat.strong_induction_on generalizing a with
  | h n ih =>
    cases n with
    | zero => simp [LaminarSlotCircuit.segment,emit,innerGates]
    | succ n =>
      cases n with
      | zero =>
        rw [LaminarSlotCircuit.segment,emit,innerGates]
        exact (Finset.card_image_le).trans (by simp [names])
      | succ k =>
        let b := a+(k+2)
        let m := divider ws a b
        have hm : a < m ∧ m < b := bounds ws (by dsimp [b]; omega)
        have len : m-a+(b-m)=k+2 := by dsimp [b] at hm ⊢; omega
        have transport {j n : ℕ} (eq : j=n) (t : Layer j) :
            innerGates (emit (eq ▸ t : Layer n))=innerGates (emit t) := by subst n; rfl
        rw [LaminarSlotCircuit.segment,transport,emit,innerGates]
        have L := ih (m-a) (by dsimp [b] at hm; omega) a
        have R := ih (b-m) (by dsimp [b] at hm; omega) m
        let left := emit (LaminarSlotCircuit.segment ws a (m-a))
        let right := emit (LaminarSlotCircuit.segment ws m (b-m))
        let route (x y : State) := (Finset.image₂ (·+·) x y).filter (fun r => whole ws a b r=true)
        apply Nat.le_trans (Nat.add_le_add (Nat.add_le_add L R) (Nat.mul_le_mul_left 2 (join_bound left right route)))
        dsimp [b] at hm len ⊢
        omega

theorem size (n : ℕ) (ws : List Window) :
    gateCount (build n ws) ≤ 36*n+524288*(n-1)+512 := by
  unfold build
  split
  · apply Nat.add_le_add (inner_bound ws 0 n)
    exact (Finset.card_filter_le ..).trans (out_bound _)
  · exact Nat.zero_le _

/-- Formal degrees follow each actual product wire, using maximum for additions. -/
def wireDegree {n : ℕ} : Network G n → Finset G → ℕ
  | .empty, _ => 0
  | .leaf es, t => es.sup (fun e => if e.2=t then 1 else 0)
  | .fork l r es, t => es.sup (fun e =>
      if e.2=t then wireDegree l e.1.1 + wireDegree r e.1.2 else 0)

omit [Zero G] [Fintype G] in
theorem wire_bound {n : ℕ} (t : Network G n) (z : Finset G) : wireDegree t z ≤ n := by
  induction t generalizing z with
  | empty => rfl
  | leaf es =>
    apply Finset.sup_le; intro e _
    split <;> omega
  | @fork k m l r es ih jh =>
    apply Finset.sup_le; intro e _
    split
    · exact Nat.add_le_add (ih _) (jh _)
    · exact Nat.zero_le _

def formalDegree {n : ℕ} (c : Option (Net n)) := c.elim 0 (fun t => (live t).sup (wireDegree t))

theorem degree {n : ℕ} (c : Option (Net n)) : formalDegree c ≤ n := by
  cases c with
  | none => exact Nat.zero_le _
  | some t => exact Finset.sup_le (fun z _ => wire_bound t z)

end D5.S3.Geometry.AngularReadouts.LaminarSlotGates
