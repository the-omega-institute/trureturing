/- GID: D5/S3/Geometry/AngularReadouts/SparseEndpointRay
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/SparseEndpointRay
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: One homogeneous corner run and a corrective frame realize each endpoint increment while keeping the initial cyclic offset and using logarithmically many coordinate bits per gap. -/
import D5.S3.Geometry.AngularReadouts.BinaryDepthWindows

namespace D5.S3.Geometry.AngularReadouts.SparseEndpointRay
open BlueprintRayAddress IntervalBlueprintSlots IntervalSlotReader PackedRayFrames
open PackedSlotQueries QuotientRayWalk
set_option autoImplicit false

/-- Number of filler frames before one correcting frame. -/
structure Gap where
  fillers : ℕ
  last : Block
  deriving Repr

private def fill : Block := (1,1,1)
private def fillGate (c : Fin 3) := (frameRead c fill).1
private def correction (c : Fin 3) (r : Fin 9) : Block :=
  let g := ((List.finRange 64).find? fun g =>
    modNine g=r ∧ (frameRead c (fromGate c g)).2=c).getD 0
  fromGate c g

private theorem correct_table : ∀ c r,
    modNine (frameRead c (correction c r)).1=r ∧ (frameRead c (correction c r)).2=c := by decide

def gap (c : Fin 3) (k : ℕ) (delta : Fin 9) : Gap :=
  ⟨k,correction c (delta-prefixSum k [(fillGate c,k)])⟩

def blocks : List Gap → List Block
  | [] => []
  | a::as => List.replicate a.fillers fill ++ a.last::blocks as

private def liftBlock (b : Block) (p : Ray) := lift b.1 (lift b.2.1 (lift b.2.2 p))

/-- With binary filler counts this constructor never writes the expanded address. -/
def coords : List Gap → Ray
  | [] => (1,1,1)
  | a::as => extend (3*a.fillers) (liftBlock a.last (coords as))

private theorem fill_encode (n : ℕ) (tail : List Block) :
    encode (word (List.replicate n fill ++ tail))=extend (3*n) (encode (word tail)) := by
  induction n with
  | zero => simp [extend]
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append]
    change lift 1 (lift 1 (lift 1 (encode (word (List.replicate n fill++tail)))))=_
    rw [ih]
    simp [lift,extend,mass,Nat.mul_succ,Nat.add_mul]
    omega

theorem coords_exact (as : List Gap) : coords as=encode (word (blocks as)) := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    simp only [coords,blocks,fill_encode,ih]
    rfl

private theorem one_lift (d : Fin 4) (p : Ray) : mass (lift d p)≤2*mass p := by
  fin_cases d <;> simp [lift,mass] <;> omega

private theorem grow (a : Gap) (p : Ray) :
    mass (extend (3*a.fillers) (liftBlock a.last p))≤24*(a.fillers+1)*mass p := by
  let r := liftBlock a.last p
  have triple : mass r≤8*mass p := by
    have h := one_lift a.last.1 (lift a.last.2.1 (lift a.last.2.2 p))
    have j := one_lift a.last.2.1 (lift a.last.2.2 p)
    have k := one_lift a.last.2.2 p
    change mass (lift _ (lift _ (lift _ p)))≤_
    omega
  have yz : r.2.1+r.2.2≤mass r := by simp [mass]
  have cut := Nat.mul_le_mul_left (3*a.fillers) yz
  calc
    mass (extend (3*a.fillers) r) ≤ (3*a.fillers+1)*mass r := by
      simp only [extend,mass,Nat.add_mul,one_mul] at cut ⊢
      omega
    _ ≤ (3*a.fillers+1)*(8*mass p) := Nat.mul_le_mul_left _ triple
    _ ≤ _ := by nlinarith

theorem mass_bound (as : List Gap) (n : ℕ) (cap : ∀ a ∈ as, a.fillers≤n) :
    mass (coords as) ≤ 3*(24*(n+1))^as.length := by
  induction as with
  | nil => simp [coords,mass]
  | cons a as ih =>
    have tail := ih (fun b h => cap b (List.mem_cons_of_mem _ h))
    have width := cap a (by simp)
    have one := grow a (coords as)
    calc
      mass (coords (a::as)) ≤ _ := one
      _ ≤ (24*(n+1))*(3*(24*(n+1))^as.length) := Nat.mul_le_mul (by omega) tail
      _ = _ := by rw [List.length_cons,pow_succ]; ring

private theorem fill_gates (n : ℕ) (c : Fin 3) (tail : List Block) :
    gates c (List.replicate n fill ++ tail)=List.replicate n (fillGate c)++gates c tail := by
  have reset : ∀ c, (frameRead c fill).2=c := by decide
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,gates,reset,ih,fillGate]

private def segment (c : Fin 3) (a : Gap) :=
  List.replicate a.fillers (fillGate c) ++ [(frameRead c a.last).1]

private theorem gates_cons (c : Fin 3) (k : ℕ) (delta : Fin 9) (as : List Gap) :
    gates c (blocks (gap c k delta::as))=segment c (gap c k delta)++gates c (blocks as) := by
  simp [blocks,fill_gates,gap,gates,(correct_table c _).2,segment]

private theorem segment_fold (c : Fin 3) (k : ℕ) (x y : Fin 9) :
    (segment c (gap c k (y-x))).foldl accumulate x=y := by
  have same := prefix_exact [(fillGate c,k)] k
  simp [PackedRayFrames.expand] at same
  simp [segment,gap,fold_add,accumulate,show (64:Fin 9)=1 by decide,(correct_table c _).1,same]

/-- The input points after i are strictly increasing. Only their labels are queried. -/
def compile (c : Fin 3) (p : ℕ → Fin 9) : ℕ → List ℕ → List Gap
  | _,[] => []
  | i,j::js => gap c (j-i-1) (p j-p i)::compile c p j js

theorem compile_count (c : Fin 3) (p : ℕ → Fin 9) (i : ℕ) (js : List ℕ) :
    (compile c p i js).length=js.length := by
  induction js generalizing i with
  | nil => rfl
  | cons j js ih => simp [compile,ih]

theorem compile_cap (c : Fin 3) (p : ℕ → Fin 9) (i n : ℕ) (js : List ℕ)
    (cap : ∀ j ∈ js, j≤n) : ∀ a ∈ compile c p i js, a.fillers≤n := by
  induction js generalizing i with
  | nil => simp [compile]
  | cons j js ih =>
    intro a ha
    rcases List.mem_cons.mp ha with rfl|h
    · have bound := cap j (by simp)
      simp [gap]; omega
    · exact ih _ (fun j h => cap j (by simp [h])) _ h

/-- Every cut inherits its prescribed absolute prefix label. The total frame count
    lies between every cut and every common upper bound. -/
theorem realize (c : Fin 3) (p : ℕ → Fin 9) (i n : ℕ) (js : List ℕ)
    (order : (i::js).Pairwise (·<·)) (cap : ∀ j ∈ (i::js), j≤n) :
    let gs := gates c (blocks (compile c p i js))
    i+gs.length≤n ∧ (∀ j ∈ (i::js), j ≤ i + gs.length ∧ (gs.take (j-i)).foldl accumulate (p i) = p j) := by
  induction js generalizing i with
  | nil => simpa [compile,blocks,gates] using cap i (by simp)
  | cons j js ih =>
    have h := List.pairwise_cons.mp order
    have lt := h.1 j (by simp)
    have rest := ih j h.2 (fun t ht => cap t (List.mem_cons_of_mem _ ht))
    let a := gap c (j-i-1) (p j-p i)
    let seg := segment c a
    let tail := gates c (blocks (compile c p j js))
    have len : seg.length=j-i := by simp [seg,segment,a,gap]; omega
    change j+tail.length≤n ∧ _ at rest
    simp only [compile,gates_cons]
    change i+(seg++tail).length≤n ∧ ∀ t ∈ (i::j::js), t ≤ i + (seg++tail).length ∧ _=_
    rw [List.length_append,len]
    refine ⟨by omega,?_⟩
    intro t ht
    rcases List.mem_cons.mp ht with rfl|ht
    · simp
    · have after : j≤t := by
        rcases List.mem_cons.mp ht with rfl|mem
        · rfl
        · exact (List.pairwise_cons.mp h.2 |>.1 _ mem).le
      obtain ⟨bound,reading⟩ := rest.2 t ht
      change t ≤ j + tail.length at bound
      refine ⟨by omega,?_⟩
      change ((seg++tail).take (t-i)).foldl accumulate (p i)=p t
      rw [List.take_append,List.take_of_length_le (by omega : seg.length≤t-i),
        List.foldl_append,show seg.foldl accumulate (p i)=p j from segment_fold ..,len,
        show t-i-(j-i)=t-j by omega]
      exact reading

end D5.S3.Geometry.AngularReadouts.SparseEndpointRay
