/- GID: D5/S3/Geometry/AngularReadouts/UnmarkedSlotWindows
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/UnmarkedSlotWindows
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: An unannotated window list admits a native decision procedure and visible circuit parameterized by its minimum number of crossing exceptions. -/
import D5.S3.Geometry.AngularReadouts.OptimalWindowPartition
import D5.S3.Geometry.AngularReadouts.ExceptionalSlotCircuit

namespace D5.S3.Geometry.AngularReadouts.UnmarkedSlotWindows
open IntervalTape FreeSlotPolynomial PartialSlotFeasibility OptimalWindowPartition ExceptionalSlotWindows
open UnrestrictedSlotWindows SlotCompletion IntervalSlotReader MvPolynomial
set_option autoImplicit false

private theorem reordered (ws : List Window) :
    ((partition ws).1++List.ofFn (partition ws).2.get).Perm ws := by simpa using perm ws

private theorem tests_perm {xs ys : List Window} (eq : xs.Perm ys) (gs : List Gate) :
    tests gs xs ↔ tests gs ys :=
  ⟨fun h w hw => h w (eq.mem_iff.mpr hw),fun h w hw => h w (eq.mem_iff.mp hw)⟩

private theorem feasible_perm {xs ys : List Window} (eq : xs.Perm ys) {n : ℕ}
    (mask : Fin n → Option Name) : feasible mask xs ↔ feasible mask ys := by
  unfold feasible
  exact exists_congr (fun a => and_congr_right (fun _ => tests_perm eq (List.ofFn a)))

private theorem polynomial_perm {xs ys : List Window} (eq : xs.Perm ys) (n : ℕ) :
    unrestricted n xs=unrestricted n ys := by
  have same : histories n xs=histories n ys := by
    ext ss; simp only [histories,Finset.mem_image,Finset.mem_filter,tests_perm eq]
  simp only [unrestricted,same]

def accepts (mask : Array (Option Name)) (ws : List Window) :=
  let parts := partition ws
  ExceptionalSlotWindows.accepts mask parts.1 parts.2.get

theorem correct (mask : Array (Option Name)) (ws : List Window) :
    accepts mask ws=true ↔ (∀ w ∈ ws, Fits mask.size w) ∧ feasible (fun i : Fin mask.size => mask[i]) ws := by
  rw [accepts,ExceptionalSlotWindows.correct,feasible_perm (reordered ws)]
  simp only [laminar,true_and,(reordered ws).mem_iff]

/-- The exceptional targets accompany the emitted network, so evaluation does not rerun the optimizer. -/
structure Circuit (n : ℕ) where
  exceptions : List Window
  net : Option (LaminarSlotGates.Network (Summary exceptions.length) n)

def build (n : ℕ) (ws : List Window) : Circuit n :=
  let p := partition ws
  ⟨p.2,ExceptionalSlotCircuit.build n p.1 p.2.get⟩

def run {R : Type*} [CommSemiring R] {n : ℕ} (c : Circuit n) (v : Fin n → Name → R) : R :=
  ExceptionalSlotCircuit.run c.exceptions.get c.net v

theorem polynomial (n : ℕ) (ws : List Window) (fit : ∀ w ∈ ws, Fits n w) :
    run (build n ws) (fun i s => X (i,s))=unrestricted n ws := by
  apply Eq.trans (ExceptionalSlotCircuit.polynomial n _ _ (laminar ws) _)
  · exact polynomial_perm (reordered ws) n
  · intro w hw; exact fit w ((reordered ws).mem_iff.mp hw)

def gateCount {n : ℕ} (c : Circuit n) := ExceptionalSlotCircuit.gateCount c.exceptions.get c.net

theorem size (n : ℕ) (ws : List Window) :
    let k := (partition ws).2.length
    let q := ExceptionalSlotCircuit.capacity k
    gateCount (build n ws) ≤ 36*n+2*q^2*(n-1)+q :=
  ExceptionalSlotCircuit.size n _ _

theorem degree {n : ℕ} (c : Circuit n) :
    ExceptionalSlotCircuit.formalDegree c.exceptions.get c.net ≤ n :=
  ExceptionalSlotCircuit.degree _ _

end D5.S3.Geometry.AngularReadouts.UnmarkedSlotWindows
