/- GID: D5/S3/Geometry/AngularReadouts/BicliquePairPorts
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/BicliquePairPorts
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A private right leaf with two distinct incident left leaves contributes its count of compatible residues after specialization to a zero-one list. -/
import D5.S3.Geometry.AngularReadouts.BicliqueGapProfiles
import D5.S3.Geometry.AngularReadouts.StarResiduePolynomial

namespace D5.S3.Geometry.AngularReadouts.BicliquePairPorts
open GapStarEdges BicliqueSupportWindows UnitBicliqueWindows MvPolynomial
set_option autoImplicit false
abbrev Z := Fin 9
variable {m n : ℕ} {R : Type} [CommSemiring R]

structure Port where
  first : Names
  second : Names
  keep : Z → Bool

def Port.count (p : Port) (x z : Z) :=
  (Finset.univ.filter (fun y => p.keep y=true ∧ permits p.first x y ∧ permits p.second z y)).card

structure Column (m : ℕ) extends Port where
  src : Fin m
  dst : Fin m
  apart : src ≠ dst

def labels (cs : Fin n → Column m) : Labels m n := fun i j =>
  if i=(cs j).src then (cs j).first else if i=(cs j).dst then (cs j).second else (none,none)

def assignment (cs : Fin n → Column m) (w : Fin m → Z → R) : Vertex m n × Z → R
  | (.inl i,x) => w i x
  | (.inr j,y) => if (cs j).keep y then 1 else 0

private theorem compatible (cs : Fin n → Column m) (a : Fin m → Z) (j : Fin n) (y : Z) :
    (∀ i, permits (labels cs i j) (a i) y) ↔
    permits (cs j).first (a (cs j).src) y ∧ permits (cs j).second (a (cs j).dst) y := by
  constructor
  · intro h
    exact ⟨by simpa [labels] using h (cs j).src,by simpa [labels,(cs j).apart.symm] using h (cs j).dst⟩
  · rintro ⟨a₁,a₂⟩ i
    by_cases h : i=(cs j).src
    · simpa [labels,h] using a₁
    · by_cases d : i=(cs j).dst
      · simpa [labels,d,(cs j).apart.symm] using a₂
      · have free : ∀ x z : Z, permits (none,none) x z := by decide
        simpa [labels,h,d] using free (a i) y

theorem evaluate [Algebra ℚ R] (cs : Fin n → Column m) (w : Fin m → Z → R) :
    aeval (assignment cs w) (StarResiduePolynomial.polynomial (windows (labels cs))) =
    ∑ a : Fin m → Z, (∏ i, w i (a i)) * ∏ j, ((cs j).count (a (cs j).src) (a (cs j).dst) : R) := by
  classical
  simp only [StarResiduePolynomial.polynomial,map_sum,map_mul,map_prod,aeval_X,Fintype.prod_sum_type,assignment]
  rw [BicliqueGapProfiles.by_columns (labels cs) w (fun j y => if (cs j).keep y then 1 else 0)]
  congr 1
  funext a
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  simp only [compatible,Port.count,Finset.card_filter,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro y _
  split_ifs <;> simp_all

end D5.S3.Geometry.AngularReadouts.BicliquePairPorts
