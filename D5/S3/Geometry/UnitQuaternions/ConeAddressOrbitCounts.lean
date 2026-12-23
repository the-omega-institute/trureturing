/- GID: D5/S3/Geometry/UnitQuaternions/ConeAddressOrbitCounts
   generality: I
   mirror-B: D5/B/S3/Geometry/UnitQuaternions/ConeAddressOrbitCounts
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=bounded-enumeration; basis=refutes=gid:D5/S3/Geometry/UnitQuaternions/ConeAddressOrbitCounts.orderedCountsDetermineUnordered; result=D5/S3/Geometry/UnitQuaternions/ConeAddressOrbitCounts.ordered_counts_do_not_determine_unordered; claim=D5/S3/Geometry/UnitQuaternions/ConeAddressOrbitCounts.orderedCountsDetermineUnordered
   digest: Unordered address orbits of the eleven residual corner actions and failure of the ordered orbit count to determine them. -/

import D5.S3.Geometry.UnitQuaternions.ConeAddressCommutants

namespace D5.S3.Geometry.UnitQuaternions.ConeAddressOrbitCounts

open ConeAddressCommutants (Address Corner transport coneMove normalMove)

noncomputable section

private abbrev Perm := Equiv.Perm Corner
private abbrev c₀ : Corner := (0,0)
private abbrev c₁ : Corner := (0,1)
private abbrev c₂ : Corner := (1,0)
private abbrev c₃ : Corner := (1,1)
private def transposition := Equiv.swap c₀ c₁
private def triangle : Perm := Equiv.swap c₀ c₂ * Equiv.swap c₀ c₁
private def rotation : Perm := Equiv.swap c₀ c₃ * Equiv.swap c₀ c₂ * Equiv.swap c₀ c₁
private def rotations (g : Perm) (n : Nat) := (List.range n).map (fun j => g ^ j)
private def product (x y : List Perm) := x.flatMap fun i => y.map (i * ·)
private def four := [normalMove c₀, normalMove c₁, normalMove c₂, normalMove c₃]
private def rotations3 := rotations triangle 3
private def rotations4 := rotations rotation 4
private def stabilizer := product rotations3 [1,transposition]

/-- Permutations on the actual four corners, listed in the order of the residual holonomy table. -/
def residualActions : List (List (Equiv.Perm Corner)) :=
  [[1], [1,transposition], [1,coneMove 1], rotations3, rotations4, four,
   product [1,transposition] [1,Equiv.swap c₂ c₃], stabilizer,
   product rotations4 [1,Equiv.swap c₀ c₂], product four rotations3,
   product four stabilizer]

private def addresses : List Address := (List.finRange 2).flatMap fun s =>
  (List.finRange 2).flatMap fun x => (List.finRange 2).map fun y => (s,x,y)

private def code (a : Address) : Nat := 4 * a.1.val + 2 * a.2.1.val + a.2.2.val
private def pairCode (rev : Bool) (a b : Address) : Nat :=
  if rev then min (8 * code a + code b) (8 * code b + code a) else 8 * code a + code b

/-- Number of distinct least representatives obtained by transporting both endpoints
and optionally identifying the two endpoint orders. -/
def orbitCount (rev : Bool) (moves : List (Equiv.Perm Corner)) : Nat :=
  ((addresses.flatMap fun a => addresses.map fun b =>
    moves.foldl (fun best p => min best (pairCode rev (transport p a) (transport p b)))
      (pairCode rev a b)).eraseDups).length

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

/-- Number of physical address classes for the indicated residual action. -/
def classCount (h : Fin 11) := orbitCount true (residualActions[h.val]!)

/-- The eleven counts, from trivial to full residual holonomy. -/
theorem unordered_orbit_counts (h : Fin 11) :
    classCount h = ([36,24,20,14,10,12,16,13,9,6,6] : List Nat)[h.val]! := by
  fin_cases h <;> decide +kernel

def orderedCountsDetermineUnordered : Prop :=
  ∀ h k : Fin 11, orbitCount false (residualActions[h.val]!) =
    orbitCount false (residualActions[k.val]!) → classCount h = classCount k

theorem ordered_counts_do_not_determine_unordered : ¬ orderedCountsDetermineUnordered := by
  intro h
  have hh := h 3 6 (by decide +kernel)
  rw [unordered_orbit_counts, unordered_orbit_counts] at hh
  exact (by decide : (14 : Nat) ≠ 16) hh

end

end D5.S3.Geometry.UnitQuaternions.ConeAddressOrbitCounts
