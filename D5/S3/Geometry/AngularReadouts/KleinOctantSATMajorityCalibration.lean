/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATMajorityCalibration
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATMajorityCalibration
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Guard a rectangular-source CNF with a selector and one long clause. In the balancing branch exactly the assignments with a fixed extra bit and all suffix bits zero are excluded. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATParsimoniousVerifier

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATMajorityCalibration
open Complexity.SAT
open KleinOctantSATClauseFreeVariables (names Var assign)
open KleinOctantSATFirstTrueVertexNumbers (occursName occurs_iff)
open KleinOctantSATMajoritySelector (shift guardClause)
open KleinOctantSATFirstTrueBijection (Sat)
set_option autoImplicit false

def suffix (k h : ℕ) : Clause := (List.range h).map fun i => ⟨k+i+2,true⟩
def formula (f : CNF) (k h : ℕ) : CNF :=
  (⟨0,false⟩::⟨1,false⟩::suffix k h)::f.map guardClause

def valuation {n : ℕ} (a : Fin n → Bool) : Assignment := fun j => if h : j<n then a ⟨j,h⟩ else false
abbrev Good (f : CNF) (n : ℕ) := {a : Fin n → Bool // evalCNF (valuation a) f=true}

def rectangle (f : CNF) (n : ℕ) (range : ∀ j,j∈names f ↔ j<n) : Good f n ≃ Sat f where
  toFun a := ⟨fun i => a.val ⟨i.val,(range _).mp i.property⟩,by
    convert a.property using 2
    funext j; by_cases h : j<n <;> simp [assign,valuation,range,h]⟩
  invFun a := ⟨fun i => a.val ⟨i.val,(range _).mpr i.isLt⟩,by
    convert a.property using 2
    funext j; by_cases h : j<n <;> simp [assign,valuation,range,h]⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem name_range (f : CNF) (k h : ℕ) (range : ∀ j,j∈names f ↔ j<k+h) (j : ℕ) :
    j∈names (formula f k h) ↔ j<k+h+2 := by
  have occ (i : ℕ) : occursName f i=true ↔ i<k+h := (occurs_iff ..).trans (range _)
  rw [←occurs_iff]
  rcases j with _|⟨_|j⟩
  · simp [occursName,formula]
  · simp [occursName,formula]
  · have guard : (f.map guardClause).any (fun c => c.any (fun l => l.var==(j+2)))=occursName f j := by
      simp [occursName,List.any_map,guardClause,shift,Function.comp_def]
    change (_ || (f.map guardClause).any (fun c => c.any (fun l => l.var==(j+2))))=true ↔ _
    rw [guard]
    simp [suffix,List.any_map,Function.comp_def,List.any_eq_true,occ]
    omega

def fill {n : ℕ} (s b : Bool) (a : Fin n → Bool) : Fin (n+2) → Bool := Fin.cons s (Fin.cons b a)

theorem eval (f : CNF) (k h : ℕ) (s b : Bool) (a : Fin (k+h) → Bool) :
    evalCNF (valuation (fill s b a)) (formula f k h)=
      ((!s || !b || (List.ofFn fun i : Fin h => a (Fin.natAdd k i)).any id) &&
        (s || evalCNF (valuation a) f)) := by
  let v := valuation (fill s b a)
  have v0 : v 0=s := rfl
  have v1 : v 1=b := rfl
  have v2 (j : ℕ) : v (j+2)=valuation a j := by
    by_cases hj : j<k+h
    · have h2 : j+2<k+h+2 := by omega
      simp only [v,valuation,dite_eq_left h2,dite_eq_left hj]
      change fill s b a (⟨j,hj⟩ : Fin (k+h)).succ.succ=a ⟨j,hj⟩
      simp only [fill,Fin.cons_succ]
    · simp [v,valuation,hj,show ¬j+2<k+h+2 by omega]
  have guarded : evalCNF v (f.map guardClause)=(s || evalCNF (valuation a) f) := by
    have cl (c : Clause) : evalClause v (guardClause c)=(s || evalClause (valuation a) c) := by
      simp [guardClause,evalClause,List.any_map,Function.comp_def,shift,evalLiteral,v0,v2]
      rfl
    induction f with
    | nil => simp
    | cons c f ih => cases s <;> simp_all
  have endClause : evalClause v (suffix k h)=(List.ofFn fun i : Fin h => a (Fin.natAdd k i)).any id := by
    apply Bool.eq_iff_iff.mpr
    simp only [evalClause,suffix,List.any_eq_true,List.mem_map,List.mem_range,evalLiteral,
      List.mem_ofFn,id_eq,exists_exists_eq_and]
    constructor
    · rintro ⟨l,⟨i,hi,rfl⟩,ok⟩
      exact ⟨⟨i,hi⟩,by simpa [v2,valuation,show k+i<k+h by omega] using ok⟩
    · rintro ⟨i,ok⟩
      refine ⟨⟨k+i.val+2,true⟩,⟨i.val,i.isLt,rfl⟩,?_⟩
      simpa [v2,valuation,Fin.natAdd,show k+i.val<k+h by omega] using ok
  change evalCNF v _=_
  rw [formula,evalCNF_cons,guarded]
  simp [evalClause_cons,evalLiteral,v0,v1,endClause,Bool.or_assoc]

end D5.S3.Geometry.AngularReadouts.KleinOctantSATMajorityCalibration
