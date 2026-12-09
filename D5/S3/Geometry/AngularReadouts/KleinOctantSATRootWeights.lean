/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATRootWeights
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATRootWeights
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Independent weights at the positive member of each complementary root pair specialize the masked physical grid transfer to the assignment enumerator of the input incidence matrix. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATPadding

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATRootWeights
set_option autoImplicit false

open KleinOctantCompiledCertificates KleinOctantMixedClausePairs KleinOctantSATPadding
open KleinOctantClauseReduction KleinOctantClauseBits KleinOctantClauseWeights KleinOctantClauseLayout
open KleinOctantUnrestrictedSum KleinOctantGridClauseSelection KleinOctantPhysicalCube
open KleinOctantThirdsLink KleinOctantFullClauseSum TernarySupportTransfer
variable {c n m t : ℕ} {R : Type*} [CommSemiring R]

/-- Put weights on low bits of the first physical root numerator. -/
def lowWeights {S : Type*} [One S] (m t : ℕ) (W : Fin t → Bool → S) : Weight m t S := fun i j h v =>
  if i=0 ∧ j=coord 4 0 then if h' : h.val<t then W ⟨h.val,h'⟩ v else 1 else 1

private theorem low_term (s : Clauses m t) (p : Fin (m+1) → Bool) (x : Bits t)
    (W : Fin t → Bool → R) :
    term (lowWeights m t W) (encode s p x)=∏ h, W h (finTwoEquiv (x h)) := by
  classical
  have digit (h : Fin t) :
      (num t (encode s p x) 0 (coord 4 0)).testBit h.val=finTwoEquiv (x h) := by
    have eq : rootWord (encode s p x) (scale m t)=(padded 0 (32*4^m+1) x:ℕ) := by
      rw [root_read]; simp [padded,scale]; ring
    change (⌊rootWord (encode s p x) (scale m t)⌋₊).testBit h.val=_
    rw [eq,Nat.floor_natCast]
    have bit := middle 0 (32*4^m+1) x h
    rw [Nat.zero_add] at bit
    rw [bit]
    generalize x h=d
    fin_cases d <;> rfl
  unfold term
  rw [Finset.prod_eq_single (0 : Fin (m+1))]
  case h₀ => intro i _ ne; simp [lowWeights,ne]
  case h₁ => simp
  rw [Finset.prod_eq_single (coord 4 0)]
  case h₀ => intro j _ ne; simp [lowWeights,ne]
  case h₁ => simp
  refine (Fin.prod_univ_add (fun h : Fin (t+(2*m+7)) => lowWeights m t W 0 (coord 4 0) h
    ((num t (encode s p x) 0 (coord 4 0)).testBit h.val))).trans ?_
  simp [lowWeights,Fin.natAdd,Fin.castAdd,digit]

def pairedWeights {S : Type*} [One S] (W : Fin n → Bool → S) (t : Fin (n*2+1)) (v : Bool) :=
  match (vars n).symm t with
  | .inl (j,true) => W j v
  | _ => 1

private theorem paired_term (W : Fin n → Bool → R) (x : Fin n → Bool) :
    (∏ h, pairedWeights W h (finTwoEquiv (toBits (extension x) h)))=∏ j, W j (x j) := by
  rw [←(vars n).prod_comp]
  simp [pairedWeights,toBits,Fintype.prod_sum_type,Fintype.prod_prod_type,extension]

noncomputable def evaluate (f : Matrix c n) (W : Fin n → Bool → R) : R := by
  classical
  exact if ∀ r, 0<full (clauseSet f r) then
    eval (maskWeight (clauseSet f) (signs c n) (lowWeights _ _ (pairedWeights W))) else 0

theorem assignment_sum (f : Matrix c n) (W : Fin n → Bool → R) :
    let : Fintype (Models f) := Fintype.ofFinite _
    evaluate f W=∑ x : Models f, ∏ j, W j (x.val j) := by
  classical
  let : Fintype (Models f) := Fintype.ofFinite _
  let s := clauseSet f
  let p := signs c n
  by_cases ne : ∀ r, 0<full (s r)
  · let : Fintype (Solutions s p) := Fintype.ofFinite _
    let : Fintype (Arrays s p) := Fintype.ofEquiv _ (correspond s p ne)
    rw [evaluate,ite_eq_left ne,restrict_sum _ _ ne]
    let F := term (lowWeights (c+n*2) (n*2+1) (pairedWeights W))
    change (∑ a : Arrays s p, F a.val)=_
    rw [KleinOctantClauseWeights.weighted s p ne F,←(solutionEquiv f).sum_comp]
    apply Finset.sum_congr rfl
    intro x _
    exact (low_term _ _ _ _).trans (paired_term W x.val)
  · let : IsEmpty (Models f) := ⟨fun x => ne (inhabited_rows x.property)⟩
    simp [evaluate,ne,s]

/-- Weights on the unused root bits factor independently of all clauses. -/
theorem factor (f : Matrix c n) (W : Fin n → Bool → R) :
    let : Fintype (Supported f) := Fintype.ofFinite _
    evaluate f W=(∑ x : Supported f, ∏ j : Used f, W j.val (x.val j)) *
      ∏ j : Unused f, (W j.val false+W j.val true) := by
  classical
  let : Fintype (Models f) := Fintype.ofFinite _
  let : Fintype (Supported f) := Fintype.ofFinite _
  let F := fun y : Supported f × (Unused f → Bool) =>
    (∏ j : Used f, W j.val (y.1.val j)) * ∏ j : Unused f, W j.val (y.2 j)
  have h (x : Models f) : (∏ j, W j (x.val j))=F (splitSlots f x) :=
    (Fintype.prod_subtype_mul_prod_subtype (occurs f) (fun j => W j (x.val j))).symm
  rw [assignment_sum]
  simp_rw [h]
  rw [(splitSlots f).sum_comp F,Fintype.sum_prod_type]
  simp only [F,←Finset.mul_sum,←Fintype.prod_sum,←Finset.sum_mul,Fintype.sum_bool,add_comm]

def pinUnused {S : Type*} [Zero S] [One S] (f : Matrix c n) (W : Used f → Bool → S) (j : Fin n) (v : Bool) :=
  if hj : occurs f j then W ⟨j,hj⟩ v else if v then 0 else 1

/-- The physical projection with zero weight on unused true bits recovers the supported enumerator. -/
theorem normalized (f : Matrix c n) (W : Used f → Bool → R) :
    let : Fintype (Supported f) := Fintype.ofFinite _
    evaluate f (pinUnused f W)=∑ x : Supported f, ∏ j, W j (x.val j) := by
  classical
  let : Fintype (Supported f) := Fintype.ofFinite _
  rw [factor]
  have used (j : Used f) (v) : pinUnused f W j.val v=W j v := by simp [pinUnused,j.property]
  have unused (j : Unused f) : pinUnused f W j.val false+pinUnused f W j.val true=1 := by
    simp [pinUnused,j.property]
  simp only [used,unused,Finset.prod_const_one,mul_one]


end D5.S3.Geometry.AngularReadouts.KleinOctantSATRootWeights
