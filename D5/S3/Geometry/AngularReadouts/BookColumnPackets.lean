/- GID: D5/S3/Geometry/AngularReadouts/BookColumnPackets
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/BookColumnPackets
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A deterministic subset of 729 residue triples recognizes exactly the original star-first book-graph masks; accepted complete words yield the original rational polynomial. -/
import D5.S3.Geometry.AngularReadouts.BookGraphColumns

namespace D5.S3.Geometry.AngularReadouts.BookColumnPackets
open EdgeBlockPaths BookGraphOrders BookGraphColumns PartialSlotFeasibility FixedSlotColoring FreeSlotPolynomial MvPolynomial
set_option autoImplicit false

abbrev Code := Fin 9 × Fin 9 × Fin 9
abbrev Packet := Finset Code

private instance (s : Option Name) (x : Fin 9) : Decidable (step s x) := by
  cases s <;> unfold step <;> infer_instance
private instance (m : Mask) (t : ℕ) (x a z : Fin 9) : Decidable (block m t x a z) := by
  unfold block; infer_instance

def seed (s : Option Name) : Packet :=
  Finset.univ.filter fun q => step s q.1 ∧ q.2.2=q.1

def advance (m : Mask) (l r : ℕ) (first : Bool) (u : Packet) : Packet :=
  u.biUnion fun q => ((Finset.univ.filter fun z => block m l q.2.2 0 z ∧
    block m r (if first then q.2.1 else q.2.2) q.1 z).image (fun z => (q.1,q.2.1,z)))

def run (m : Mask) : ℕ → ℕ → ℕ → Bool → Packet → Bool
  | 0, _, _, _, u => decide (∃ q ∈ u, q.2.2=q.2.1)
  | k+1, l, r, first, u => run m k (l+3) (r+3) false (advance m l r first u)

private theorem exact_run (m : Mask) (k l r : ℕ) (first : Bool) (u : Packet) :
    run m k l r first u=true ↔ ∃ q ∈ u,
      columns m 0 q.1 q.2.1 k l r q.2.2 (if first then q.2.1 else q.2.2) := by
  induction k generalizing l r first u with
  | zero => simp [run,columns]
  | succ k ih =>
    rw [run,ih]
    simp only [advance,Finset.mem_biUnion,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,
      true_and,Bool.false_eq_true,ite_false]
    constructor
    · rintro ⟨_,⟨q,hq,z,⟨left,right⟩,rfl⟩,tail⟩
      exact ⟨q,hq,z,left,right,tail⟩
    · rintro ⟨q,hq,z,left,right,tail⟩
      exact ⟨(q.1,q.2.1,z),⟨q,hq,z,⟨left,right⟩,rfl⟩,tail⟩

def accepts (m : Mask) (k : ℕ) := run m k 3 (3+3*k) true (seed (m 2))

theorem correct (m : Mask) (k : ℕ) : accepts m k=true ↔
    feasible (n:=3*(grouped k).length) (fun j => m j.val) (compile threeSlot (grouped k)) := by
  rw [BookGraphColumns.native,accepts,exact_run]
  simp only [seed,Finset.mem_filter,Finset.mem_univ,true_and,ite_true]
  constructor
  · rintro ⟨⟨d,h,z⟩,⟨ok,eq⟩,col⟩
    change z=d at eq
    subst z
    exact ⟨d,h,ok,col⟩
  · rintro ⟨d,h,ok,col⟩
    exact ⟨(d,h,d),⟨ok,rfl⟩,col⟩

theorem count : Fintype.card Packet=2^729 := by
  simp only [Packet,Code,Fintype.card_finset,Fintype.card_prod,Fintype.card_fin]

def complete {n : ℕ} (s : Fin n → Name) : Mask := fun j => if h : j<n then some (s ⟨j,h⟩) else none

theorem polynomial (k : ℕ) :
    let n := 3*(grouped k).length
    unrestricted n (compile threeSlot (grouped k)) = ∑ s : Fin n → Name,
      if accepts (complete s) k then ∏ i, X (i,s i) else 0 := by
  apply LaminarSlotPolynomial.visible_of_test
  intro s
  simpa only [complete,dite_eq_left (Fin.isLt _)] using correct (complete s) k

end D5.S3.Geometry.AngularReadouts.BookColumnPackets
