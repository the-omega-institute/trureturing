/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATCalibratedCount
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATCalibratedCount
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Count models on both selector branches, including the zero-coin case. The corrected CNF has a strict majority precisely when the original number of models exceeds half the coin cube. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATMajorityCalibration

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATCalibratedCount
open Complexity.SAT Finset
open KleinOctantSATClauseFreeVariables (Var names)
open KleinOctantSATFirstTrueBijection (Sat)
open KleinOctantSATMajorityCalibration (fill formula valuation rectangle Good)
set_option autoImplicit false

private theorem tally (f : CNF) (n : ℕ) (range : ∀ j,j∈names f ↔ j<n) :
    Fintype.card (Sat f)=∑ a : Fin n → Bool,(evalCNF (valuation a) f).toNat := by
  rw [←Fintype.card_congr (rectangle f n range),Fintype.card_subtype,Finset.card_filter]
  apply Finset.sum_congr rfl
  intro a _
  cases evalCNF (valuation a) f <;> rfl

private def tailBit {k h : ℕ} (a : Fin (k+h) → Bool) := (List.ofFn fun i : Fin h => a (Fin.natAdd k i)).any id

private theorem missing (k h : ℕ) :
    (∑ a : Fin (k+h) → Bool,(!tailBit (k:=k) (h:=h) a).toNat)=2^k := by
  rw [←(Fin.appendEquiv (α:=Bool) k h).sum_comp (fun a => (!tailBit a).toNat),Fintype.sum_prod_type]
  have each (p : Fin k → Bool) (q : Fin h → Bool) :
      (!tailBit (Fin.appendEquiv k h (p,q))).toNat=if q=(fun _ => false) then 1 else 0 := by
    change (!((List.ofFn fun i => Fin.append p q (Fin.natAdd k i)).any id)).toNat=_
    simp only [Fin.append_right]
    by_cases allZero : q=(fun _ => false)
    · subst q; simp
    · obtain ⟨i,ne⟩ := Function.ne_iff.mp allZero
      have hit : (List.ofFn q).any id=true := List.any_eq_true.mpr ⟨q i,List.mem_ofFn.mpr ⟨i,rfl⟩,by
        cases eq : q i <;> simp_all⟩
      simp [hit,allZero]
  simp [each]

private theorem split (n : ℕ) (g : (Fin (n+2) → Bool) → ℕ) :
    ∑ x,g x=∑ s : Bool,∑ b : Bool,∑ a : Fin n → Bool,g (fill s b a) := by
  rw [←(Fin.consEquiv (fun _ : Fin (n+2) => Bool)).sum_comp g,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro s _
  change (∑ a : Fin (n+1) → Bool,g (Fin.cons (α:=fun _ => Bool) s a))=_
  rw [←(Fin.consEquiv (fun _ : Fin (n+1) => Bool)).sum_comp
    (fun a => g (Fin.cons s a)),Fintype.sum_prod_type]
  rfl

theorem count (f : CNF) (k h : ℕ) (range : ∀ j,j∈names f ↔ j<k+h) :
    Fintype.card (Sat (formula f k h))+2^k=2*Fintype.card (Sat f)+2^(k+h+1) := by
  rw [tally _ _ (KleinOctantSATMajorityCalibration.name_range f k h range),split,tally _ _ range]
  simp only [KleinOctantSATMajorityCalibration.eval,Fintype.sum_bool,Bool.not_true,Bool.not_false,
    Bool.false_or,Bool.true_or,Bool.and_true,Bool.true_and,Bool.or_true,Bool.or_false,Bool.toNat_true]
  have complement : (∑ a : Fin (k+h) → Bool,(tailBit (k:=k) (h:=h) a).toNat)+2^k=2^(k+h) := by
    rw [←missing k h,←Finset.sum_add_distrib]
    have one (b : Bool) : b.toNat+(!b).toNat=1 := by cases b <;> rfl
    simp [one]
  simp only [Finset.sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,
    nsmul_eq_mul,mul_one,pow_succ] at *
  unfold tailBit at complement
  norm_cast
  omega

theorem majority (f : CNF) (k h : ℕ) (range : ∀ j,j∈names f ↔ j<k+h) :
    2^Fintype.card (Var (formula f k h))<2*Fintype.card (Sat (formula f k h)) ↔
      2^k<2*Fintype.card (Sat f) := by
  have vars : names (formula f k h)=Finset.range (k+h+2) := by
    ext j; simp [KleinOctantSATMajorityCalibration.name_range f k h range]
  have cnt := count f k h range
  simp only [KleinOctantSATClauseFreeVariables.Var,vars,Fintype.card_coe,Finset.card_range,pow_succ] at *
  omega

end D5.S3.Geometry.AngularReadouts.KleinOctantSATCalibratedCount
