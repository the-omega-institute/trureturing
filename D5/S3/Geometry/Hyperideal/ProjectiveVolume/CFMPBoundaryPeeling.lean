/- GID: D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPBoundaryPeeling
   generality: G
   mirror-B: D5/B/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPBoundaryPeeling
   mirror-E: none(waiver:exact-boundary-certificate)
   anchors: []
   utility: none
   digest: Exact owner-normal Gordan peeling and local determinant certificate for generalized metric fibers. -/
import D5.S3.Geometry.Hyperideal.OriginalCosineDeterminantInterface
import D5.S3.Geometry.Hyperideal.CFMPAnisotropicAngleCorners
import D5.S3.Geometry.Hyperideal.ActualCornerTransport
import Mathlib.Tactic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

set_option autoImplicit false
noncomputable section
open scoped BigOperators
open scoped Classical
namespace D5.S3.Geometry.Hyperideal.ProjectiveVolume.CFMPBoundaryPeeling
open D5.S3.Geometry.Hyperideal.OriginalCosineDeterminantInterface

def gramDelta (r a b o c d : ℝ) : ℝ := -(gram r a b o c d).det

/-- Exact finite-difference derivative in the original opposite
coordinate, with no limit or metric-domain premise. -/
theorem opposite_update (r a b o c d u : ℝ) :
    gramDelta r a b (o+u) c d-gramDelta r a b o c d =
      2*N r a b o c d*u-(r^2-1)*u^2 := by
  simp [gramDelta,gram,N,Matrix.det_succ_row_zero,Matrix.submatrix_apply,
    Fin.sum_univ_succ,Fin.succAbove]
  ring

/-- Literal original six-slot opposite and selected-frame maps. -/
def oppSlot : Fin 6→Fin 6 := ![3,4,5,0,1,2]
def slotFrame : Fin 6→Fin 6→Fin 6 :=
  ![![0,1,2,3,4,5],![1,2,0,4,5,3],![2,1,0,5,4,3],
    ![3,1,5,0,4,2],![4,5,0,1,2,3],![5,4,0,2,1,3]]

def deltaVec (x : Fin 6→ℝ) : ℝ :=
  gramDelta (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)

def oppNum (x : Fin 6→ℝ) (j : Fin 6) : ℝ :=
  let y := x ∘ slotFrame (oppSlot j)
  N (y 0) (y 1) (y 2) (y 3) (y 4) (y 5)

/-- Exact finite-difference normal in every literal original slot. -/
theorem all_slot_update (x : Fin 6→ℝ) (j : Fin 6) (u : ℝ) :
    deltaVec (Function.update x j (x j+u))-deltaVec x =
      2*oppNum x j*u-(x (oppSlot j)^2-1)*u^2 := by
  fin_cases j <;>
    simp [deltaVec,gramDelta,gram,oppNum,oppSlot,slotFrame,Function.comp_def,
      N,Matrix.det_succ_row_zero,Matrix.submatrix_apply,Fin.sum_univ_succ,
      Fin.succAbove,Function.update] <;> ring

/-- The boundary factorization in an actual opposite-adjacent repeated
chart. The two roots are rational in the three frozen cosh coordinates. -/
theorem symmetric_opposite_factor (r a b o : ℝ) (hr : 1<r) :
    gramDelta r a b o a b =
      (r^2-1)*(o-((a-b)^2/(r+1)-1))*(((a+b)^2/(r-1)+1)-o) := by
  have hp : r+1≠0 := by linarith
  have hm : r-1≠0 := by linarith
  simp [gramDelta,gram,Matrix.det_succ_row_zero,Matrix.submatrix_apply,
    Fin.sum_univ_succ,Fin.succAbove]
  field_simp [hp,hm]
  ring

/-- Exact determinant classifications used in the literal eighteen-cell
mixed-boundary witness, in the original six-coordinate order. -/
theorem carrier_determinants :
    gramDelta 2 5 2 2 5 2=0 ∧
    gramDelta 50 5 2 2 5 2=0 ∧
    gramDelta 2 5 2 (9/4) 5 2=573/16 ∧
    gramDelta 2 5 2 (7/4) 5 2= -579/16 ∧
    gramDelta 50 5 2 (9/4) 5 2= -30723/16 ∧
    gramDelta 50 5 2 (7/4) 5 2=25725/16 := by
  norm_num [gramDelta,gram,Matrix.det_succ_row_zero,Matrix.submatrix_apply,
    Fin.sum_univ_succ,Fin.succAbove]

/-- Opposite normals of the two boundary cell types are exactly
opposed on their single unfixed shared owner. -/
theorem carrier_normal_certificate :
    2*N 2 5 2 2 5 2=144 ∧ 2*N 50 5 2 2 5 2= -7056 ∧
    49*(2*N 2 5 2 2 5 2)+(2*N 50 5 2 2 5 2)=0 := by
  norm_num [N]

section FinitePeeling
variable {T E : Type*} [Fintype E] [DecidableEq E]

/-- An owner row may have repeated slots; only its support, not
multiplicity, is used by the certificate-removal rule. -/
def rowSupported (p : T→Fin 6→E) (a : T→E→ℝ) : Prop :=
    ∀ t e, (∀ j,p t j≠e) → a t e=0

def rowScore (a : T→E→ℝ) (w : E→ℝ) (t : T) : ℝ :=
    ∑ e,a t e*w e

def fixedOutside (U : Finset E) (w : E→ℝ) : Prop :=
    ∀ e,e∉U→w e=0

def touching (p : T→Fin 6→E) (U : Finset E) (t : T) : Prop :=
    ∃ j,p t j∈U

/-- The exact owner coefficient in rescaled true-length coordinates:
sum the original opposite numerators over every occurrence slot. -/
def ownerNormal (p : T→Fin 6→E) (x : E→ℝ) (t : T) (e : E) : ℝ :=
    ∑ j : Fin 6, if p t j=e then 2*oppNum (fun k=>x (p t k)) j else 0

omit [Fintype E] in
theorem ownerNormal_supported (p : T→Fin 6→E) (x : E→ℝ) :
    rowSupported p (ownerNormal p x) := by
  intro t e h
  unfold ownerNormal
  apply Finset.sum_eq_zero
  intro j _
  simp [h j]

theorem ownerNormal_score (p : T→Fin 6→E) (x w : E→ℝ) (t : T) :
    rowScore (ownerNormal p x) w t =
      ∑ j : Fin 6, 2*oppNum (fun k=>x (p t k)) j*w (p t j) := by
  unfold rowScore ownerNormal
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  simp only [ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true]

/-- Exact direction test after the geometric strict supporting condition:
a boundary cell either stays literally fixed or moves strictly inward. -/
def admissible (p : T→Fin 6→E) (a : T→E→ℝ) (B : Finset T)
    (U : Finset E) (w : E→ℝ) : Prop :=
    fixedOutside U w ∧ ∀ t∈B,(∀ j,w (p t j)=0) ∨ rowScore a w t<0

theorem rowScore_zero_of_fixed (p : T→Fin 6→E) (a : T→E→ℝ)
    (hs : rowSupported p a) (w : E→ℝ) (t : T)
    (h : ∀ j,w (p t j)=0) : rowScore a w t=0 := by
  unfold rowScore
  apply Finset.sum_eq_zero
  intro e _
  by_cases he : ∃ j,p t j=e
  · obtain ⟨j,hj⟩ := he
    rw [←hj,h j,mul_zero]
  · push Not at he
    rw [hs t e he,zero_mul]

theorem admissible_score_nonpos (p : T→Fin 6→E) (a : T→E→ℝ)
    (B : Finset T) (U : Finset E) (w : E→ℝ) (hs : rowSupported p a)
    (hw : admissible p a B U w) (t : T) (ht : t∈B) :
    rowScore a w t≤0 := by
  rcases hw.2 t ht with h|h
  · exact (rowScore_zero_of_fixed p a hs w t h).le
  · exact h.le

/-- Nonnegative Gordan cancellation forces every positive-weight cell
to stay literally fixed, not merely its weighted normal score. -/
theorem certificate_forces_slots (p : T→Fin 6→E) (a : T→E→ℝ)
    (B : Finset T) (U : Finset E) (w : E→ℝ)
    (hs : rowSupported p a) (hw : admissible p a B U w)
    (lam : T→ℝ) (hl : ∀ t∈B,0≤lam t)
    (hbal : ∀ e∈U,(∑ t∈B,lam t*a t e)=0)
    (t : T) (ht : t∈B) (hp : 0<lam t) :
    ∀ j,w (p t j)=0 := by
  have he : (∑ t∈B,lam t*rowScore a w t)=0 := by
    unfold rowScore
    simp_rw [Finset.mul_sum,←mul_assoc]
    rw [Finset.sum_comm]
    simp_rw [←Finset.sum_mul]
    apply Finset.sum_eq_zero
    intro e _
    by_cases h : e∈U
    · rw [hbal e h,zero_mul]
    · rw [hw.1 e h,mul_zero]
  have hnon (s : T) (h : s∈B) : lam s*rowScore a w s≤0 :=
    mul_nonpos_of_nonneg_of_nonpos (hl s h)
      (admissible_score_nonpos p a B U w hs hw s h)
  rcases hw.2 t ht with hh|hh
  · exact hh
  · exfalso
    have hn : (∑ s∈B,lam s*rowScore a w s)<0 := by
      apply Finset.sum_neg'
      · exact hnon
      · exact ⟨t,ht,mul_neg_of_pos_of_neg hp hh⟩
    linarith

/-- Remove every free owner touching a positive-weight certificate row. -/
def peel (p : T→Fin 6→E) (B : Finset T) (U : Finset E) (lam : T→ℝ) : Finset E :=
    U.filter fun e=>∀ t∈B,0<lam t→∀ j,p t j≠e

omit [Fintype E] in
theorem peel_subset (p : T→Fin 6→E) (B : Finset T) (U : Finset E) (lam : T→ℝ) :
    peel p B U lam⊆U := Finset.filter_subset _ _

/-- A certificate peel preserves exactly all admissible directions. -/
theorem peel_direction_iff (p : T→Fin 6→E) (a : T→E→ℝ)
    (B : Finset T) (U : Finset E) (w : E→ℝ)
    (hs : rowSupported p a) (lam : T→ℝ) (hl : ∀ t∈B,0≤lam t)
    (hbal : ∀ e∈U,(∑ t∈B,lam t*a t e)=0) :
    admissible p a B U w↔admissible p a B (peel p B U lam) w := by
  constructor
  · intro hw
    refine ⟨?_,hw.2⟩
    intro e he
    by_cases hu : e∈U
    · have hn : ¬ (∀ t∈B,0<lam t→∀ j,p t j≠e) := by
        intro h
        exact he (Finset.mem_filter.mpr ⟨hu,h⟩)
      push Not at hn
      obtain ⟨t,ht,hp,j,hj⟩ := hn
      rw [←hj]
      exact certificate_forces_slots p a B U w hs hw lam hl hbal t ht hp j
    · exact hw.1 e hu
  · intro hw
    refine ⟨?_,hw.2⟩
    intro e he
    exact hw.1 e fun h=>he (peel_subset p B U lam h)

omit [Fintype E] in
/-- A certificate using at least one row touching the current free
owner set strictly reduces its cardinality. -/
theorem peel_card_lt (p : T→Fin 6→E) (B : Finset T) (U : Finset E)
    (lam : T→ℝ) (hp : ∃ t∈B,0<lam t ∧ touching p U t) :
    (peel p B U lam).card<U.card := by
  obtain ⟨t,ht,hpos,j,hj⟩ := hp
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨peel_subset p B U lam,?_⟩
  intro h
  have hh : p t j∈peel p B U lam := h.symm ▸ hj
  exact (Finset.mem_filter.mp hh).2 t ht hpos j rfl

omit [DecidableEq E] in
/-- A successful strict system on all touching rows automatically
satisfies the full disjunctive direction test. -/
theorem strict_terminal_admissible (p : T→Fin 6→E) (a : T→E→ℝ)
    (B : Finset T) (U : Finset E) (w : E→ℝ)
    (hf : fixedOutside U w)
    (h : ∀ t∈B,touching p U t → rowScore a w t<0) :
    admissible p a B U w := by
  refine ⟨hf,?_⟩
  intro t ht
  by_cases hh : touching p U t
  · exact Or.inr (h t ht hh)
  · apply Or.inl
    intro j
    exact hf _ fun hj=>hh ⟨j,hj⟩

omit [DecidableEq E] in
theorem empty_terminal_zero (p : T→Fin 6→E) (a : T→E→ℝ)
    (B : Finset T) (w : E→ℝ) (hw : admissible p a B ∅ w) :
    w=0 := by
  funext e
  exact hw.1 e (Finset.notMem_empty e)

/-- Changing one coordinate shifts a boundary row score by exactly the
corresponding coefficient (owner multiplicities already retained). -/
theorem rowScore_bump (a : T→E→ℝ) (w : E→ℝ) (t : T) (e : E) (eps : ℝ) :
    rowScore a (fun f=>w f+if f=e then eps else 0) t =
      rowScore a w t+a t e*eps := by
  unfold rowScore
  simp only [mul_add,Finset.sum_add_distrib,mul_ite,mul_zero,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true]

/-- A terminal strict system with unit margin has independent nonzero
coordinate perturbations in every remaining free owner. This is the
exact finite span step behind full affine dimension. -/
theorem terminal_coordinate_perturb (p : T→Fin 6→E) (a : T→E→ℝ)
    (B : Finset T) (U : Finset E) (w : E→ℝ)
    (hf : fixedOutside U w)
    (hm : ∀ t∈B,touching p U t → rowScore a w t≤ -1)
    (e : E) (he : e∈U) :
    ∃ eps>0,admissible p a B U w ∧
      admissible p a B U (fun f=>w f+if f=e then eps else 0) := by
  let M := ∑ t∈B,|a t e|
  have hM : 0≤M := Finset.sum_nonneg fun _ _=>abs_nonneg _
  let eps := 1/(2*(1+M))
  have hden : 0<2*(1+M) := by linarith
  have hp : 0<eps := div_pos one_pos hden
  have hprod : eps*(2*(1+M))=1 := div_mul_cancel₀ _ hden.ne'
  refine ⟨eps,hp,strict_terminal_admissible p a B U w hf
    (fun t ht h => (hm t ht h).trans_lt (by norm_num)),?_⟩
  apply strict_terminal_admissible p a B U
  · intro f hf'
    have hne : f≠e := fun h=>hf' (h.symm ▸ he)
    simp [hf f hf',hne]
  · intro t ht hh
    rw [rowScore_bump]
    have hbound : |a t e|≤M :=
      Finset.single_le_sum (fun i _=>abs_nonneg (a i e)) ht
    have ha : a t e≤M := (le_abs_self _).trans hbound
    have hmul := mul_le_mul_of_nonneg_right ha hp.le
    have hsmall : M*eps<1/2 := by nlinarith only [hprod,hp]
    linarith only [hm t ht hh,hmul,hsmall]

end FinitePeeling

section ActualPairing
open D5.S3.Geometry.Hyperideal.ActualCornerTransport
variable {T : Type*}

def actualOwnerNormal (q : Pairing T) (x : GlobalEdge q→ℝ) :
    T→GlobalEdge q→ℝ := ownerNormal (fun t j=>P q (t,j)) x

theorem actualOwnerNormal_score (q : Pairing T) [Fintype (GlobalEdge q)]
    (x w : GlobalEdge q→ℝ) (t : T) :
    rowScore (actualOwnerNormal q x) w t =
      ∑ j : Fin 6,2*oppNum (fun k=>x (P q (t,k))) j*w (P q (t,j)) :=
  ownerNormal_score (fun t j=>P q (t,j)) x w t

/-- Literal quotient-owner certificate cancellation preserves the exact
finite boundary direction test on the actual occurrence map. -/
theorem actual_peel_direction_iff (q : Pairing T) [Fintype (GlobalEdge q)]
    (x w : GlobalEdge q→ℝ) (B : Finset T) (U : Finset (GlobalEdge q))
    (lam : T→ℝ) (hl : ∀ t∈B,0≤lam t)
    (hbal : ∀ e∈U,(∑ t∈B,lam t*actualOwnerNormal q x t e)=0) :
    admissible (fun t j=>P q (t,j)) (actualOwnerNormal q x) B U w ↔
      admissible (fun t j=>P q (t,j)) (actualOwnerNormal q x) B
        (peel (fun t j=>P q (t,j)) B U lam) w :=
  peel_direction_iff (fun t j=>P q (t,j)) (actualOwnerNormal q x) B U w
    (ownerNormal_supported (fun t j=>P q (t,j)) x) lam hl hbal

end ActualPairing

#print axioms actualOwnerNormal_score
#print axioms actual_peel_direction_iff
#print axioms all_slot_update
#print axioms terminal_coordinate_perturb
#print axioms opposite_update
#print axioms symmetric_opposite_factor
#print axioms carrier_determinants
#print axioms carrier_normal_certificate
#print axioms certificate_forces_slots
#print axioms peel_direction_iff
#print axioms peel_card_lt
#print axioms strict_terminal_admissible

end D5.S3.Geometry.Hyperideal.ProjectiveVolume.CFMPBoundaryPeeling
