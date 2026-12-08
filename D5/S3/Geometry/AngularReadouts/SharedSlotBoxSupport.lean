/- GID: D5/S3/Geometry/AngularReadouts/SharedSlotBoxSupport
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/SharedSlotBoxSupport
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A shared monomial slot table has only 36 exponent generators, so any degree-D native ray box sum has at most (D+1)^36 distinct monomials. -/
import D5.S3.Geometry.AngularReadouts.BoxCoefficientTickets
import D5.S3.Geometry.AngularReadouts.FreeSlotPolynomial

namespace D5.S3.Geometry.AngularReadouts.SharedSlotBoxSupport
open BlueprintRayAddress BoxCoefficientTickets RunCoefficientWitness IntervalSlotReader
open FreeSlotPolynomial PackedRayFrames MvPolynomial IntervalTape
set_option autoImplicit false
variable {v : ℕ}

private def frequency (s : Name) : List GateRun → ℕ
  | [] => 0
  | (g,n)::rs => (if name (slot g)=s then n else 0)+frequency s rs

private def combine (row : Slot → Entry v) (h : Name → ℕ) (j : Fin v) :=
  ∑ s, h s * (row (readName s)).2 j

private theorem exponent_counts (row : Slot → Entry v) (rs : List GateRun) (j : Fin v) :
    exponent (rs.map (fun r => (row,r))) j=combine row (fun s => frequency s rs) j := by
  induction rs with
  | nil => simp [exponent,combine,frequency]
  | cons r rs ih =>
    obtain ⟨g,n⟩ := r
    simp only [List.map_cons,exponent,ih,combine,frequency,add_mul,Finset.sum_add_distrib]
    apply congrArg (· + _)
    simp only [ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true,native]

private theorem generators (cap depth : ℕ) (c : Fin 3) (ws : List Window) (row : Slot → Entry v)
    (m : Fin v →₀ ℕ) (hm : m ∈ (polynomial cap depth c ws row).support) :
    ∃ h : Name → ℕ, ∀ j, m j=combine row h j := by
  have nz := mem_support_iff.mp hm
  rw [polynomial,coeff_sum] at nz
  obtain ⟨p,_,term⟩ := Finset.exists_ne_zero_of_sum_ne_zero nz
  cases hr : rows depth c ws row p with
  | none => simp [weight,hr] at term
  | some a =>
    obtain ⟨rs,rfl⟩ : ∃ rs : List GateRun, rs.map (fun r => (row,r))=a := by
      cases ho : BinaryDepthReader.primitiveAt depth p with
      | none => simp [rows,ho] at hr
      | some o =>
        cases hg : BinaryDepthWindows.gateRuns c o with
        | none => simp [rows,ho,hg] at hr
        | some rs =>
          simp [rows,ho,hg] at hr
          exact ⟨rs,hr.2⟩
    simp only [hr,weight,Option.map_some,Option.getD_some,monomial_exact,coeff_monomial] at term
    split at term
    · rename_i eq
      subst m
      exact ⟨_,exponent_counts row rs⟩
    · contradiction

/-- Coordinatewise clipping removes the unbounded visit counts for constant rows. -/
theorem support_bound (cap depth : ℕ) (c : Fin 3) (ws : List Window) (row : Slot → Entry v)
    (D : ℕ) (hd : (polynomial cap depth c ws row).totalDegree≤D) :
    (polynomial cap depth c ws row).support.card≤(D+1)^36 := by
  classical
  let code := fun a : Name → Fin (D+1) => index (combine row (fun s => (a s).val))
  have cover : (polynomial cap depth c ws row).support ⊆ Finset.univ.image code := by
    intro m hm
    obtain ⟨h,expEq⟩ := generators cap depth c ws row m hm
    let a (s : Name) : Fin (D+1) := ⟨min (h s) D,by omega⟩
    refine Finset.mem_image.mpr ⟨a,Finset.mem_univ _,?_⟩
    ext j
    change combine row (fun s => (a s).val) j=m j
    rw [expEq]
    apply Finset.sum_congr rfl
    intro s _
    by_cases z : (row (readName s)).2 j=0
    · simp [z]
    · have part : h s*(row (readName s)).2 j≤m j := by
        rw [expEq]
        exact Finset.single_le_sum (f := fun u : Name => h u*(row (readName u)).2 j)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ s)
      have le := (MvPolynomial.degreeOf_le_iff.mp
        ((degreeOf_le_totalDegree _ j).trans hd)) m hm
      have lower := Nat.mul_le_mul_left (h s) (show 1≤(row (readName s)).2 j by omega)
      simp only [mul_one] at lower
      change min (h s) D * _ = _
      rw [min_eq_left (show h s≤D from (lower.trans part).trans le)]
  exact (Finset.card_le_card cover).trans (Finset.card_image_le.trans (by simp [names]))

end D5.S3.Geometry.AngularReadouts.SharedSlotBoxSupport
