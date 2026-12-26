/- GID: D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPSharedLengthImbalance
   generality: I
   mirror-B: D5/B/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPSharedLengthImbalance
   mirror-E: none(waiver:literal-shared-length-imbalance)
   anchors: []
   utility: none
   digest: Equal opposite angle cosines leave a transverse-product obstruction to matched dual lengths. -/
import D5.S3.Geometry.Hyperideal.CFMPConnectedMixedCapObstruction
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

namespace D5.S3.Geometry.Hyperideal.ProjectiveVolume.CFMPSharedLengthImbalance

def diagCofactor (x u v : ℝ) : ℝ := 1-x^2-u^2-v^2-2*x*u*v
def imbalance (x a b c d : ℝ) : ℝ :=
  a*b+a*c+2*a*d*x+2*b*c*x+b*d+c*d+2*x*(1-x^2)

theorem cofactor_product_difference (x a b c d : ℝ) :
    diagCofactor x c d*diagCofactor x a b -
    diagCofactor x b d*diagCofactor x a c =
    -(a-d)*(b-c)*imbalance x a b c d := by
  unfold diagCofactor imbalance
  ring

theorem cofactor_products_eq_iff (x a b c d : ℝ)
    (hx : 0 < x) (hx1 : x < 1) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) :
    diagCofactor x c d*diagCofactor x a b =
      diagCofactor x b d*diagCofactor x a c ↔ a=d ∨ b=c := by
  have hpow : 0 < 1-x^2 := by nlinarith [mul_pos (sub_pos.mpr hx1) (show 0 < 1+x by linarith)]
  have hI : imbalance x a b c d ≠ 0 := ne_of_gt (by unfold imbalance; positivity)
  rw [← sub_eq_zero, cofactor_product_difference, mul_eq_zero,
    or_iff_left hI, mul_eq_zero, neg_eq_zero, sub_eq_zero, sub_eq_zero]

/-- Jacobi's complementary minor yields this value for each squared cosh length
opposite the fixed angle cosine, with P the diagonal cofactor product. -/
noncomputable def dualLengthSq (det x P : ℝ) : ℝ := 1-det*(1-x^2)/P

theorem matched_opposite_lengths_iff (det x a b c d : ℝ)
    (hdet : det < 0) (hx : 0 < x) (hx1 : x < 1)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hp : diagCofactor x c d*diagCofactor x a b ≠ 0)
    (hq : diagCofactor x b d*diagCofactor x a c ≠ 0) :
    dualLengthSq det x (diagCofactor x c d*diagCofactor x a b) =
      dualLengthSq det x (diagCofactor x b d*diagCofactor x a c) ↔ a=d ∨ b=c := by
  rw [← cofactor_products_eq_iff x a b c d hx hx1 ha hb hc hd]
  constructor
  · intro h
    have hpow : 0 < 1-x^2 := by nlinarith [mul_pos (sub_pos.mpr hx1) (show 0 < 1+x by linarith)]
    have hne : det*(1-x^2) ≠ 0 := mul_ne_zero (ne_of_lt hdet) hpow.ne'
    unfold dualLengthSq at h
    have hh := (div_eq_div_iff hp hq).mp (sub_right_injective h)
    exact (mul_left_cancel₀ hne hh).symm
  · intro h
    rw [h]

def gramDet (x a b c d : ℝ) : ℝ :=
  a^2*d^2-a^2-2*a*b*c*d-2*a*b*x-2*a*c*x-2*a*d*x^2+b^2*c^2-b^2-
    2*b*c*x^2-2*b*d*x-c^2-2*c*d*x-d^2+x^4-2*x^2+1

def offFirst (x a b c d : ℝ) : ℝ := a*c+a*d*x+b*c*x+b*d-x^3+x
def offSecond (x a b c d : ℝ) : ℝ := a*b+a*d*x+b*c*x+c*d-x^3+x

theorem literal_complementary_cofactor_identities (x a b c d : ℝ) :
    diagCofactor x c d*diagCofactor x a b-(offFirst x a b c d)^2 =
      gramDet x a b c d*(1-x^2) ∧
    diagCofactor x b d*diagCofactor x a c-(offSecond x a b c d)^2 =
      gramDet x a b c d*(1-x^2) := by
  constructor <;> simp only [diagCofactor, offFirst, offSecond, gramDet] <;> ring

theorem asymmetric_profile_imbalance (x e : ℝ) :
    imbalance x (x+3*e) (x+e) (x-e) (x-3*e) =
      2*x*((1+x)^2-10*e^2) := by
  unfold imbalance
  ring

theorem exact_seam_fixture :
    gramDet (4/5) (83/100) (81/100) (79/100) (77/100) =
      -(3189656/390625) ∧
    (offFirst (4/5) (83/100) (81/100) (79/100) (77/100))^2 /
      (diagCofactor (4/5) (79/100) (77/100)*diagCofactor (4/5) (83/100) (81/100)) -
    (offSecond (4/5) (83/100) (81/100) (79/100) (77/100))^2 /
      (diagCofactor (4/5) (81/100) (77/100)*diagCofactor (4/5) (83/100) (79/100)) =
      7140991645900800/5565852802091859361 := by
  norm_num [gramDet, offFirst, offSecond, diagCofactor]

#print axioms exact_seam_fixture

#print axioms literal_complementary_cofactor_identities
#print axioms asymmetric_profile_imbalance

#print axioms cofactor_product_difference
#print axioms matched_opposite_lengths_iff
def facePairs : Array (Nat × Nat) := #[(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
def ownerFiber (i : Nat) : List Nat :=
  let (a,b,row) := CFMPMixedSplice.orbitRows[i]!
  let k := facePairs.toList.idxOf (a,b)
  row.flatMap (fun t => [6*t+k,6*(80+CFMPMixedSplice.perm a t)+k])

def compensation : List (Nat × Nat × Nat) :=
  [(1,3,0),(2,0,1),(5,128,1),(18,40,4),(24,41,5)]

theorem literal_seam_owner_and_compensation :
    80+CFMPMixedSplice.perm 1 48=132 ∧
    ([1,5,7,14,18,24].zipIdx.all fun (i,k) =>
      (ownerFiber i).contains (6*48+k))=true ∧
    ([1,2,10,14,18,24].zipIdx.all fun (i,k) =>
      (ownerFiber i).contains (6*132+k))=true ∧
    (compensation.all fun (i,t,k) =>
      (ownerFiber i).contains (6*t+k) && decide (t≠48 ∧ t≠132))=true := by
  decide +kernel

#print axioms literal_seam_owner_and_compensation

end D5.S3.Geometry.Hyperideal.ProjectiveVolume.CFMPSharedLengthImbalance

namespace D5.S3.Geometry.Hyperideal.ProjectiveVolume.CFMPSharedLengthImbalance

def oppositeSlot (k : Nat) : Nat := 5-k
def ownerColor (i : Nat) : Nat :=
  if i<2 ∨ 20≤i then 0
  else if i<6 ∨ 15≤i then 1
  else 2
def slotColor (k : Nat) : Nat := min k (oppositeSlot k)

theorem actual_owner_color_types :
    ((List.range 25).all fun i =>
      let (a,b,_) := CFMPMixedSplice.orbitRows[i]!
      decide (ownerColor i = slotColor (facePairs.toList.idxOf (a,b))))=true := by
  decide +kernel

def oppositeTrees : List (Nat × Nat × Nat × Nat) :=
  [(0,20,0,0),(0,21,1,0),(21,1,3,0),(1,22,7,0),(1,23,40,0),(1,24,41,0),
   (2,15,0,1),(2,16,2,1),(2,17,6,1),(15,3,8,1),(2,18,40,1),(18,5,48,1),
   (2,19,53,1),(19,4,42,1),
   (6,11,0,2),(6,12,3,2),(12,7,1,2),(12,8,12,2),(7,14,41,2),
   (14,9,43,2),(9,13,40,2),(14,10,52,2)]

theorem literal_opposition_spanning_edges :
    (oppositeTrees.all fun (i,j,t,k) =>
      let a := 6*t+k
      let b := 6*t+oppositeSlot k
      ((ownerFiber i).contains a && (ownerFiber j).contains b) ||
      ((ownerFiber j).contains a && (ownerFiber i).contains b))=true := by
  decide +kernel

/-- Diagonal, opposite and transverse coefficients split into the three
physical opposite-pair symmetry types in the literal six coordinates. -/
theorem regular_spectrum_quadratic_identity (a b c u v w x y z : ℝ) :
    a*(u^2+v^2+w^2+x^2+y^2+z^2)+2*c*(u*z+v*y+w*x)+
      2*b*((u+z)*(v+y)+(u+z)*(w+x)+(v+y)*(w+x)) =
    (a-c)/2*((u-z)^2+(v-y)^2+(w-x)^2)+
    (a+c-2*b)/6*(((u+z)-(v+y))^2+((u+z)-(w+x))^2+((v+y)-(w+x))^2)+
    (a+4*b+c)/6*(u+v+w+x+y+z)^2 := by
  ring

#print axioms actual_owner_color_types
#print axioms literal_opposition_spanning_edges
#print axioms regular_spectrum_quadratic_identity
end D5.S3.Geometry.Hyperideal.ProjectiveVolume.CFMPSharedLengthImbalance
