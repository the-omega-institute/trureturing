/- GID: D5/S3/Combinatorics/Hamming/ConstantPowerCooling/CyclicCandidates
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Hamming/ConstantPowerCooling/CyclicCandidates
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Complete cyclic row generation by joining complementary residues. -/

import D5.S3.Combinatorics.Hamming.ConstantPowerCooling.CyclicCorrelation

/-! Candidate completeness for the three remaining lines of Requests 2862. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CPECCBridge.Biplane.CyclicCorrelation

abbrev Row := List Cell
abbrev Keyed := Nat × Row
abbrev Triple := Fin 7 × Fin 7 × Fin 7

def residues : Cell := [0,1,2,3,4,5,6]

def shifts : List Triple :=
  residues.flatMap fun i => residues.flatMap fun j => residues.map fun k => (i,j,k)

private theorem covers (t : Triple) : t ∈ shifts := by
  have all : ∀ i : Fin 7, i ∈ residues := by decide
  obtain ⟨x,y,z⟩ := t
  exact List.mem_flatMap.mpr ⟨x,all x,List.mem_flatMap.mpr
    ⟨y,all y,List.mem_map.mpr ⟨z,all z,rfl⟩⟩⟩

def steps : List Triple := [(1,2,3),(1,3,2),(2,1,3),(2,3,1),(3,1,2),(3,2,1)]

inductive Line where
  | a124 | b235 | c156

def cellAt (x d : Fin 7) : Cell := if d = 0 then [x] else [x,x+d]

def leftPart (l : Line) (d x : Triple) : Row :=
  let (i,j,k) := x
  let (u,v,_) := d
  match l with
  | .a124 => [[0],cellAt i u,cellAt j v,[k]]
  | .b235 => [[0],[i],cellAt j u,cellAt k v]
  | .c156 => [[0],cellAt i u,[j],[k]]

def rightPart (l : Line) (d x : Triple) : Row :=
  let (i,j,k) := x
  let (_,v,w) := d
  match l with
  | .a124 => [cellAt i w,[j],[k]]
  | .b235 => [[i],cellAt j w,[k]]
  | .c156 => [[i],cellAt j v,cellAt k w]

def baseRow : Row := [[0,1],[0,2],[0],[0,3],[0],[0],[0]]
def compatible (a b : Row) : Prop := ∀ t, hits (diffs (a.zip b)) t = 2

def lk (r : Row) : Keyed :=
  ((35791394 + 268435455 - dot (baseRow.zip r) % 268435455) % 268435455,r)

def rk (r : Row) : Keyed :=
  (dot ([[0],[0],[0]].zip r) % 268435455,r)

def bucket (n : Nat) (b : Bool) (xs : List Keyed) :=
  xs.filter fun x => x.1.testBit n == b

def joinRows : Nat → List Keyed → List Keyed → List Row
  | 0, xs, ys => xs.flatMap fun x =>
      (ys.filter fun y => x.1 == y.1).map fun y => x.2 ++ y.2
  | n+1, xs, ys =>
    if xs.isEmpty || ys.isEmpty then [] else
    joinRows n (bucket n false xs) (bucket n false ys) ++
    joinRows n (bucket n true xs) (bucket n true ys)

private theorem joined (n : Nat) (xs ys : List Keyed) (x y : Keyed)
    (hx : x ∈ xs) (hy : y ∈ ys) (eq : x.1 = y.1) :
    x.2 ++ y.2 ∈ joinRows n xs ys := by
  induction n generalizing xs ys with
  | zero =>
    exact List.mem_flatMap.mpr ⟨x,hx,List.mem_map.mpr
      ⟨y,List.mem_filter.mpr ⟨hy,beq_iff_eq.mpr eq⟩,rfl⟩⟩
  | succ n ih =>
    have ne : (xs.isEmpty || ys.isEmpty) = false := by
      cases xs <;> cases ys <;> simp_all
    rw [joinRows,ne,if_neg (by decide)]
    have hit : ∀ b : Bool, x.1.testBit n = b →
        x.2 ++ y.2 ∈ joinRows n (bucket n b xs) (bucket n b ys) := by
      intro b h
      exact ih _ _ (List.mem_filter.mpr ⟨hx,beq_iff_eq.mpr h⟩)
        (List.mem_filter.mpr ⟨hy,beq_iff_eq.mpr (eq ▸ h)⟩)
    cases h : x.1.testBit n with
    | false => exact List.mem_append.mpr (.inl (hit false h))
    | true => exact List.mem_append.mpr (.inr (hit true h))

def candidates (l : Line) (choices : List Triple := steps) : List Row :=
  choices.flatMap fun d => joinRows 12
    (shifts.map fun x => lk (leftPart l d x))
    (shifts.map fun y => rk (rightPart l d y))

private theorem splitDot (l : Line) (d x y : Triple) :
    dot (baseRow.zip (leftPart l d x ++ rightPart l d y)) =
      dot (baseRow.zip (leftPart l d x)) + dot ([[0],[0],[0]].zip (rightPart l d y)) := by
  obtain ⟨a,b,c⟩ := d
  obtain ⟨i,j,k⟩ := x
  obtain ⟨u,v,w⟩ := y
  cases l <;> simp [baseRow,leftPart,rightPart,List.zip,dot,Nat.add_assoc]

theorem candidates_complete (l : Line) (choices : List Triple) (d x y : Triple) (hd : d ∈ choices)
    (h : compatible baseRow (leftPart l d x ++ rightPart l d y)) :
    leftPart l d x ++ rightPart l d y ∈ candidates l choices := by
  have z := ((correlation_test _).mp h).1
  rw [splitDot] at z
  have eq : (lk (leftPart l d x)).1 = (rk (rightPart l d y)).1 := by
    simp only [lk,rk]
    rw [Nat.add_mod] at z
    omega
  apply List.mem_flatMap.mpr
  refine ⟨d,hd,?_⟩
  exact joined 12 _ _ _ _ (List.mem_map.mpr ⟨x,covers x,rfl⟩)
    (List.mem_map.mpr ⟨y,covers y,rfl⟩) eq

end CPECCBridge.Biplane.CyclicCorrelation
