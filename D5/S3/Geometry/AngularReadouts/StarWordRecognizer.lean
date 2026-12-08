/- GID: D5/S3/Geometry/AngularReadouts/StarWordRecognizer
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/StarWordRecognizer
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A polynomial-size standard-library Boolean circuit recognizes canonical complete slot words for any finite mixed star. -/
import D5.S3.Geometry.AngularReadouts.CompleteStarTable
import D5.S3.Geometry.AngularReadouts.BinaryTableCircuit
import D5.S3.Geometry.AngularReadouts.SlotCircuitWitness

namespace D5.S3.Geometry.AngularReadouts.StarWordRecognizer
open Std.Sat SharedAIGLayers SlotCircuitWitness CompleteStarTable BinaryTableElimination
open FreeSlotPolynomial MixedStarGaps PartialSlotFeasibility FixedSlotColoring
set_option autoImplicit false
variable {I J V : Type} [DecidableEq I] [Hashable I] [DecidableEq V] {n d : ℕ}

private def lookupCost : ℕ → ℕ
  | 0 => 0
  | k+1 => 2*lookupCost k+5

private theorem lookup {p : J → Signal I} {k : ℕ} (f : (Fin k → Bool) → Bool)
    (z : Fin k → Signal I) (hz : ∀ i, builds p (z i) 1) :
    builds p (fun x => f (fun i => z i x)) (lookupCost k) := by
  induction k with
  | zero =>
    have eq (x : I → Bool) : (fun i => z i x) = Fin.elim0 := Subsingleton.elim _ _
    simpa only [eq,lookupCost] using (constant (p:=p) (f Fin.elim0))
  | succ k ih =>
    have sub (b : Bool) := ih (fun v => f (Fin.cons b v)) (fun j => z j.succ) (fun j => hz j.succ)
    have h := (((hz 0).neg.conj (sub false)).disj ((hz 0).conj (sub true)))
    have same (x : I → Bool) : Fin.cons (z 0 x) (fun j => z j.succ x) = (fun i => z i x) := by
      funext i
      exact Fin.cases rfl (fun _ => rfl) i
    convert h using 1
    · funext x
      conv => lhs; rw [← same x]
      cases z 0 x <;> simp
    · simp [lookupCost]; omega

private theorem conjunction {p : J → Signal I} {U : Type} (l : List U) (pred : U → Signal I)
    (k : ℕ) (h : ∀ u ∈ l, builds p (pred u) k) :
    builds p (fun x => l.all (fun u => pred u x)) ((k+1)*l.length) := by
  induction l with
  | nil => simpa using (constant (p:=p) true)
  | cons u us ih =>
    have b := (h u (List.mem_cons_self ..)).conj (ih (fun v hv => h v (List.mem_cons_of_mem _ hv)))
    simpa [Nat.mul_add,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using b

private def zero : Name := ⟨(0,0),by decide⟩
private def frameBit (t : ℕ) (b : Fin 6) (x : InputBit n → Bool) :=
  if h : t<n then x (⟨t,h⟩,b) else false
private def readWord (x : InputBit n → Bool) (t : ℕ) : Name :=
  (decode (fun b => frameBit t b x)).getD zero

private theorem canonical (s : Fin n → Name) (i : Fin n) : readWord (encode s) i.val = s i := by
  simp only [readWord,frameBit,dite_eq_left i.isLt,encode,decode_bits,Option.getD_some]

private theorem row_circuit {p : J → Signal (InputBit n)} (ss : List (Spoke V)) (r : Row V) (a b : Bool) :
    builds p (fun x => localTest ss r a b (readWord x ∘ positions ss r)) (lookupCost 24) := by
  let e : Fin 4 × Fin 6 ≃ Fin 24 := finProdFinEquiv
  let z (j : Fin 24) : Signal (InputBit n) := frameBit (positions ss r (e.symm j).1) (e.symm j).2
  let f (w : Fin 24 → Bool) := localTest ss r a b (fun t => (decode (fun i => w (e (t,i)))).getD zero)
  have hz (j) : builds p (z j) 1 := by
    unfold z frameBit
    split
    · exact atom _
    · exact (constant false).mono (by decide)
  have h := lookup f z hz
  unfold f z at h
  change builds p (fun (x : InputBit n → Bool) => localTest ss r a b
    (fun t => (decode (fun i => frameBit (positions ss r t) i x)).getD zero)) _
  simpa only [Equiv.symm_apply_apply] using h

/-- A loose uniform bound: each row is one truth table on at most 24 input bits. -/
def budget (spokes leaves : ℕ) : ℕ :=
  4*(leaves+1)^2*(2*spokes*83886076)+48*leaves^3+2

private theorem cell_circuit {p : J → Signal (InputBit n)} (ss : List (Spoke V))
    (u v : Option V) (a b : Bool) :
    builds p (fun x => entry ss (readWord x) u v a b) (2*ss.length*83886076) := by
  let pred (r : Row V) (x : InputBit n → Bool) :=
    if r.src=u ∧ r.dst=v then localTest ss r a b (readWord x ∘ positions ss r) else true
  have cost (r : Row V) : builds p (pred r) (lookupCost 24) := by
    by_cases h : r.src=u ∧ r.dst=v
    · simpa [pred,h] using (row_circuit (p:=p) ss r a b)
    · simpa only [pred,ite_eq_right h] using (constant (p:=p) true).mono (Nat.zero_le (lookupCost 24))
  have assembled := conjunction (rows ss 0 none) pred _ (fun r _ => cost r)
  apply assembled.mono
  have := row_count ss 0 none
  rw [show lookupCost 24+1=83886076 by decide]
  omega

theorem recognizer (ss : List (Spoke V)) (q : Fin (d+1) ≃ Option V) :
    ∃ o : Recognizer (3*(ss.map ends).length), o.aig.decls.size ≤ budget ss.length d ∧
      ∀ s, AIG.denote (encode s) o = true ↔
        feasible (fun i => some (s i)) (compile threeSlot (ss.map ends)) := by
  let N := 3*(ss.map ends).length
  let cells (j : Cell (d+1)) (x : InputBit N → Bool) :=
    entry ss (readWord x) (q j.1.1) (q j.2.1) j.1.2 j.2.2
  let a : AIG (InputBit N) := AIG.empty
  let p : Empty → Signal (InputBit N) := Empty.elim
  obtain ⟨b,_,sb,hb⟩ := layer cells (2*ss.length*83886076)
    (fun j => cell_circuit (p:=p) ss (q j.1.1) (q j.2.1) j.1.2 j.2.2) a (fun j => j.elim)
  obtain ⟨c,_,sc,r,hr⟩ := BinaryTableCircuit.compile cells b hb
  refine ⟨⟨c,r⟩,?_,fun s => ?_⟩
  · have sz : a.decls.size=1 := rfl
    have card : Fintype.card (Cell (d+1)) = 4*(d+1)^2 := by simp [Cell]; ring
    rw [card,sz,Nat.mul_comm (2*ss.length*83886076)] at sb
    change c.decls.size ≤ budget ss.length d
    unfold budget
    omega
  · rw [hr,BinaryTableElimination.correct]
    have native := feasible_iff ss (readWord (encode s))
    simp only [canonical] at native
    rw [native]
    constructor
    · rintro ⟨f,h⟩
      exact ⟨f ∘ q.symm,fun u v => by simpa [cells] using h (q.symm u) (q.symm v)⟩
    · rintro ⟨f,h⟩
      exact ⟨f ∘ q,fun i j => h (q i) (q j)⟩

end D5.S3.Geometry.AngularReadouts.StarWordRecognizer
