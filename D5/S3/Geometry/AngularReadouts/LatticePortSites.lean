/- GID: D5/S3/Geometry/AngularReadouts/LatticePortSites
   generality: I
   mirror-B: D5/B/S3/Geometry/AngularReadouts/LatticePortSites
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The finite vertices of an exported lattice port support the ordinary all-interior assignment sum. -/
import D5.S3.Geometry.AngularReadouts.LatticePortExport
import D5.S3.Geometry.AngularReadouts.RawIncidenceGluing

namespace D5.S3.Geometry.AngularReadouts.LatticePortSites
open D5.S3.Geometry.AngularReadouts
open D5.S3.Geometry.AngularReadouts.TwoSquareTransfer
open LatticePortExport RawBilinearPort
set_option autoImplicit false

abbrev Interior (n : ℕ) := Fin n ⊕ Fin 11
abbrev Site (n : ℕ) := Bool ⊕ Interior n

def fixed {n : ℕ} (k : Fin 11) : Site n := .inr (.inr k)
def path {n : ℕ} (i : Fin (n+1)) : Site n :=
  Fin.cases (.inl false) (fun k => .inr (.inl k)) i

/-- The fixed sites are the tail pair, three successive spine junctions,
and the three additional sites of each square in walk order. -/
def position (n : ℕ) : Site n → Point
  | .inl false => source n
  | .inl true => sink
  | .inr (.inl i) => (1,n+2-i.val)
  | .inr (.inr k) =>
    ![(1,n+4),(1,n+5),(1,2),(1,1),(2,1),(0,1),(0,0),(1,0),(3,1),(3,0),(2,0)] k

private theorem position_path {n : ℕ} (i : Fin (n+1)) :
    position n (path i) = (1,n+3-i.val) := by
  refine Fin.cases ?_ (fun k => ?_) i
  · rfl
  · simp [path,position]

def endpoints (n : ℕ) : Slot n → Site n × Site n
  | .inl k => (path k.succ,path k.castSucc)
  | .inr k =>
    ![(fixed 2,path (Fin.last n)),(fixed 3,fixed 2),(fixed 3,fixed 4),(fixed 4,.inl true),
      (fixed 5,fixed 3),(fixed 6,fixed 5),(fixed 6,fixed 7),(fixed 7,fixed 3),
      (fixed 4,fixed 8),(fixed 9,fixed 8),(fixed 10,fixed 9),(fixed 10,fixed 4),
      (.inl false,fixed 0),(fixed 0,fixed 1)] k

theorem endpoints_key (n : ℕ) (k : Slot n) :
    (position n (endpoints n k).1, position n (endpoints n k).2) =
      ((key n k).start,(key n k).finish) := by
  rcases k with k | k
  · simp [endpoints,position_path,key,Bond.finish]
    omega
  · fin_cases k <;> try rfl
    change ((1,2),position n (path (Fin.last n))) = ((1,2),(1,3))
    rw [position_path]
    simp

theorem position_injective (n : ℕ) : Function.Injective (position n) := by
  rintro (b | (i | k)) (d | (j | l)) h
  · cases b <;> cases d <;> simp_all [position,source,sink]
  · cases b <;> simp [position,source,sink] at h
    omega
  · cases b <;> fin_cases l <;> simp [position,source,sink] at h
  · cases d <;> simp [position,source,sink] at h
    omega
  · simp [position] at h
    have eq : i = j := Fin.ext (by omega)
    rw [eq]
  · fin_cases l <;> simp [position] at h <;> omega
  · cases d <;> fin_cases k <;> simp [position,source,sink] at h
  · fin_cases k <;> simp [position] at h <;> omega
  · fin_cases k <;> fin_cases l <;> simp [position] at h ⊢

theorem incident (n : ℕ) (s : Site n) :
    ∃ k, (endpoints n k).1 = s ∨ (endpoints n k).2 = s := by
  rcases s with b | (i | k)
  · cases b
    · exact ⟨.inr 12,Or.inl rfl⟩
    · exact ⟨.inr 3,Or.inr rfl⟩
  · exact ⟨.inl i,Or.inl rfl⟩
  · refine ⟨.inr (![12,13,0,1,3,4,5,7,8,9,10] k),?_⟩
    fin_cases k <;> first | exact Or.inl rfl | exact Or.inr rfl

def gadget {n : ℕ} (w : Slot n → ℚ) : RawIncidenceGluing.Gadget Bool (Interior n) (Slot n) where
  left k := (endpoints n k).1
  right k := (endpoints n k).2
  parameter := w

def pins (i j : Address) (b : Bool) := if b then j else i

end D5.S3.Geometry.AngularReadouts.LatticePortSites
