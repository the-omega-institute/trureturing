/- GID: D5/S3/Geometry/AngularReadouts/LatticePortExport
   generality: I
   mirror-B: D5/B/S3/Geometry/AngularReadouts/LatticePortExport
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: An executable port exports distinct weighted unit lattice edges. Its spine, cycles and tail read back to the prescribed rational conditional weight. -/
import D5.S3.Geometry.AngularReadouts.RawBilinearPort

namespace D5.S3.Geometry.AngularReadouts.LatticePortExport
open D5.S3.Geometry.AngularReadouts
open TwoSquareTransfer EvenAngularWords RawBilinearPort
set_option autoImplicit false

abbrev Point := ℕ × ℕ

/-- The endpoint with smaller coordinate and the positive unit axis
uniquely identify an undirected lattice edge. -/
structure Bond where
  start : Point
  horizontal : Bool
deriving DecidableEq, Repr

def Bond.finish (b : Bond) : Point :=
  if b.horizontal then (b.start.1+1,b.start.2) else (b.start.1,b.start.2+1)

abbrev Slot (n : ℕ) := Fin n ⊕ Fin 14

def key (n : ℕ) : Slot n → Bond
  | .inl i => ⟨(1,n+2-i.val),false⟩
  | .inr k =>
    ![⟨(1,2),false⟩,⟨(1,1),false⟩,⟨(1,1),true⟩,⟨(2,1),false⟩,
      ⟨(0,1),true⟩,⟨(0,0),false⟩,⟨(0,0),true⟩,⟨(1,0),false⟩,
      ⟨(2,1),true⟩,⟨(3,0),false⟩,⟨(2,0),true⟩,⟨(2,0),false⟩,
      ⟨(1,n+3),false⟩,⟨(1,n+4),false⟩] k

def source (n : ℕ) : Point := (1,n+3)
def sink : Point := (2,2)
def color (p : Point) := (p.1+p.2)%2

theorem opposite (b : Bond) : color b.start ≠ color b.finish := by
  rcases b with ⟨⟨x,y⟩,d⟩
  cases d <;> simp [Bond.finish,color] <;> omega

/-- Each canonical lattice segment occurs once, for prefixes of any length. -/
theorem unique_keys (n : ℕ) : Function.Injective (key n) := by
  rintro (i|i) (j|j) eq
  · apply congrArg Sum.inl
    apply Fin.ext
    have h := congrArg (fun b : Bond => b.start.2) eq
    change n+2-i.val = n+2-j.val at h
    omega
  · have h := congrArg (fun b : Bond => b.start.2) eq
    fin_cases j <;> simp [key] at h <;> omega
  · have h := congrArg (fun b : Bond => b.start.2) eq
    fin_cases i <;> simp [key] at h <;> omega
  · apply congrArg Sum.inr
    fin_cases i <;> fin_cases j <;> simp [key] at eq ⊢

def atSlot (ts : List ℚ) (v : ℚ) : Slot ts.length → ℚ
  | .inl i => ts.get i
  | .inr k => ![2,3,3,3,left 0,left 1,left 2,left 3,right 0,right 1,right 2,right 3,1,v] k

private def slots (n : ℕ) : List (Slot n) :=
  (List.finRange n).map Sum.inl ++ (List.finRange 14).map Sum.inr

private theorem mem_slots {n : ℕ} (k : Slot n) : k ∈ slots n := by
  cases k <;> simp [slots]

private theorem slots_nodup (n : ℕ) : (slots n).Nodup := by
  apply List.nodup_append.mpr
  refine ⟨(List.nodup_finRange _).map Sum.inl_injective,(List.nodup_finRange _).map Sum.inr_injective,?_⟩
  simp

private def edgesFrom (ts : List ℚ) (v : ℚ) : List (Bond × ℚ) :=
  (slots ts.length).map fun k => (key ts.length k,atSlot ts v k)

/-- Emit rational weights with their canonical undirected lattice segments. -/
def edges (A : Mat) := edgesFrom (parameters A).1 (parameters A).2

theorem edge_count (A : Mat) :
    (edges A).length = (parameters A).1.length + 14 ∧ (edges A).length ≤ 90 := by
  simp only [edges,edgesFrom,slots,List.length_append,List.length_map,List.length_finRange]
  exact ⟨trivial,Nat.add_le_add_right (parameters_spec A).2.1 14⟩

theorem edges_nodup (A : Mat) : ((edges A).map Prod.fst).Nodup := by
  simpa [edges,edgesFrom,List.map_map,Function.comp_def] using
    (slots_nodup (parameters A).1.length).map (unique_keys _)

private theorem lookup_from (ts : List ℚ) (v : ℚ) (k : Slot ts.length) :
    (edgesFrom ts v).lookup (key ts.length k) = some (atSlot ts v k) := by
  have aux (ks : List (Slot ts.length)) (hk : k ∈ ks) :
      (ks.map (fun u => (key ts.length u,atSlot ts v u))).lookup (key ts.length k) =
        some (atSlot ts v k) := by
    induction ks with
    | nil => simp at hk
    | cons u us ih =>
      by_cases eq : k = u
      · subst u
        simp
      · have ne : key ts.length k ≠ key ts.length u := fun e => eq (unique_keys _ e)
        have be : (key ts.length k == key ts.length u) = false := by simpa using ne
        simpa [List.lookup_cons,be] using ih ((List.mem_cons.mp hk).resolve_left eq)
  exact aux _ (mem_slots k)

theorem terminals_same_color (A : Mat) :
    color (source (parameters A).1.length) = color sink := by
  obtain ⟨k,hk⟩ := (parameters_spec A).1
  simp [source,sink,color,hk]
  omega

private def cycle (w : Fin 4 → ℚ) (i : Address) : ℚ :=
  (coupling (w 0)*coupling (w 1)*coupling (w 2)*coupling (w 3)) i i

/-- Contract the four spine bonds, two square loops and the two tail bonds
using their table entries. Each prefix bond precedes the spine. -/
def readBack {n : ℕ} (w : Slot n → ℚ) (i j : Address) : ℚ :=
  let f (a : Fin 14) := w (.inr a)
  let spine := coupling (f 0) * (coupling (f 1) *
    Matrix.diagonal (cycle ![f 4,f 5,f 6,f 7]) * coupling (f 2) *
    Matrix.diagonal (cycle ![f 8,f 9,f 10,f 11]) * coupling (f 3))
  (∑ k, coupling (f 12) i k * CenterLeafFilter.leaf k (f 13)) *
    prepend (List.ofFn (fun u => w (.inl u))) spine i j

private theorem readBack_slots (ts : List ℚ) (v : ℚ) (i j : Address) :
    readBack (atSlot ts v) i j = physical ts v i j := by
  unfold readBack
  simp only [atSlot,List.ofFn_get]
  rfl

theorem readBack_parameters (A : Mat) (i j : Address) :
    readBack (atSlot (parameters A).1 (parameters A).2) i j = value A i j := by
  rw [readBack_slots]
  exact (parameters_spec A).2.2 i j

/-- Re-read by undirected vertex coordinates, independently of the list order. -/
def readEdges (n : ℕ) (es : List (Bond × ℚ)) : Table :=
  fun i j => readBack (fun k : Slot n => ((es.lookup (key n k)).getD 0)) i j

theorem readEdges_export (A : Mat) (i j : Address) :
    readEdges (parameters A).1.length (edges A) i j = value A i j := by
  unfold readEdges edges
  simp only [lookup_from,Option.getD_some]
  exact readBack_parameters A i j

end D5.S3.Geometry.AngularReadouts.LatticePortExport
