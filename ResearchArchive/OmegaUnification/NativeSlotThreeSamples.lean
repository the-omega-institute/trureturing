import Mathlib.Data.List.Nodup
namespace NativeSlotThreeSamples

abbrev Triple := Nat × Nat × Nat

def shapes (q : Nat) : List Triple :=
  (List.range 18).flatMap fun j =>
    ((List.range (j+1)).filter fun d => 18 ≤ j+d).map fun d => (q,j,d)

def sample (x : Triple) (i : Nat) : Nat :=
  let (q,j,d) := x
  ((List.range (j/d+1)).foldl (fun (s : Int) m =>
    let k := j-m*d
    let a := Int.ofNat (((i-k)+(k-i))*q^m)
    if k%2 = 0 then s+a else s-a) 0).natAbs

def key (x : Triple) : Triple := (sample x 0,sample x 6,sample x 13)

def fold (M x : Nat) := min (x%M) (M-x%M)
def folded (M : Nat) (x : Triple) : Triple := (fold M x.1,fold M x.2.1,fold M x.2.2)
def singleton (j : Nat) : Triple := (j,(6-j)+(j-6),(13-j)+(j-13))

def check (M : Nat) (qs : List Nat) : Bool :=
  let rows := (qs.flatMap shapes).map key
  rows.length == 81*qs.length && decide rows.Nodup &&
    rows.all fun x => !((List.range 18).map singleton).contains (folded M x)

def groups : List (Nat × List Nat) :=
  [(64,[2,4,8,16,32]),(81,[3,9,27]),(125,[5,25]),(49,[7]),
   (121,[11]),(169,[13]),(289,[17]),(361,[19]),(529,[23]),(841,[29]),(961,[31])]

theorem count : (groups.map (fun g => 81*g.2.length)).sum = 1458 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem allCases : groups.all (fun g => check g.1 g.2) = true := by decide +kernel

theorem certified (M : Nat) (qs : List Nat) (h : (M,qs) ∈ groups) :
    check M qs = true := List.all_eq_true.mp allCases _ h

private theorem inject {x y : Triple} (l : List Triple) (nd : (l.map key).Nodup)
    (a : x ∈ l) (b : y ∈ l) (e : key x = key y) : x = y := by
  induction l with
  | nil => simp at a
  | cons z l ih =>
    rw [List.map_cons,List.nodup_cons] at nd
    rcases List.mem_cons.mp a with rfl|ax <;> rcases List.mem_cons.mp b with rfl|by'
    · rfl
    · exact (nd.1 (List.mem_map.mpr ⟨_,by',e.symm⟩)).elim
    · exact (nd.1 (List.mem_map.mpr ⟨_,ax,e⟩)).elim
    exact ih nd.2 ax by'

theorem unique {M : Nat} {qs : List Nat} (h : (M,qs) ∈ groups)
    {x y : Triple} (a : x ∈ qs.flatMap shapes) (b : y ∈ qs.flatMap shapes)
    (e : key x = key y) : x = y := by
  have c := certified M qs h
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at c
  exact inject _ c.1.2 a b e

theorem separate {M : Nat} {qs : List Nat} (h : (M,qs) ∈ groups)
    {x : Triple} (a : x ∈ qs.flatMap shapes) (j : Nat) (hj : j < 18) :
    folded M (key x) ≠ singleton j := by
  have c := certified M qs h
  simp only [check,Bool.and_eq_true] at c
  have n := List.all_eq_true.mp c.2 (key x) (List.mem_map.mpr ⟨x,a,rfl⟩)
  intro e
  have m : folded M (key x) ∈ (List.range 18).map singleton :=
    List.mem_map.mpr ⟨j,List.mem_range.mpr hj,e.symm⟩
  simp [m] at n

#print axioms unique
#print axioms separate
#print axioms count
#print axioms allCases
#print axioms certified
end NativeSlotThreeSamples
