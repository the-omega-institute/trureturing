/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATMajoritySemanticEquivalence
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATMajoritySemanticEquivalence
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Compare formulas over the union of their occurring variables. Free choices multiply both the total and the satisfying assignments by the same power of two, so pointwise equivalence preserves strict majority even across different syntactic supports. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATVerifierMajorityFile
import D5.S0.Computability.BinaryMachine.EmitterTools

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATMajoritySemanticEquivalence
open Complexity SAT StackTableauEmitter
open KleinOctantSATClauseFreeVariables (names Var assign)
open KleinOctantSATFirstTrueBijection (Sat)
open KleinOctantSATFirstTrueVertexNumbers (occursName occurs_iff)
open KleinOctantSATMajorityWordReduction (language)
set_option autoImplicit false

private theorem local_eval (f : CNF) (a b : Assignment) (eq : ∀ i∈names f,a i=b i) :
    evalCNF a f=true ↔ evalCNF b f=true := by
  simp only [evalCNF,List.all_eq_true,evalClause,List.any_eq_true]
  apply forall_congr'
  intro c
  apply forall_congr'
  intro hc
  apply exists_congr
  intro l
  apply and_congr_right
  intro hl
  have mem := (occurs_iff f l.var).mp (List.any_eq_true.mpr
    ⟨c,hc,List.any_eq_true.mpr ⟨l,hl,by simp⟩⟩)
  rw [evalLiteral,evalLiteral,eq _ mem]

private def extend (s : Finset ℕ) (a : ↥s → Bool) : Assignment := fun i => if h : i∈s then a ⟨i,h⟩ else false
private abbrev Models (s : Finset ℕ) (f : CNF) := {a : ↥s → Bool // evalCNF (extend s a) f=true}

private def split (f : CNF) (s : Finset ℕ) (sub : names f ⊆ s) :
    Models s f ≃ Sat f × (↥(s \ names f) → Bool) where
  toFun a := (⟨fun i => a.val ⟨i.val,sub i.property⟩,(local_eval f _ _ (fun i hi => by
    simp [extend,assign,hi,sub hi])).mp a.property⟩,fun j => a.val ⟨j.val,(Finset.mem_sdiff.mp j.property).1⟩)
  invFun p :=
    let a (i : ↥s) := if hi : i.val∈names f then p.1.val ⟨i.val,hi⟩ else
      p.2 ⟨i.val,Finset.mem_sdiff.mpr ⟨i.property,hi⟩⟩
    ⟨a,(local_eval f _ _ (fun i hi => by simp [a,extend,assign,hi,sub hi])).mp p.1.property⟩
  left_inv a := by
    apply Subtype.ext
    funext i; dsimp only; split <;> rfl
  right_inv p := by
    apply Prod.ext
    · apply Subtype.ext; funext i; exact dite_eq_left i.property
    · funext i; exact dite_eq_right (Finset.mem_sdiff.mp i.property).2

private theorem scaled (f : CNF) (s : Finset ℕ) (sub : names f⊆s) :
    language (encode f) ↔ 2^s.card<2*Fintype.card (Models s f) := by
  have count := Fintype.card_congr (split f s sub)
  simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_bool,Fintype.card_coe] at count
  have size : s.card=(names f).card+(s \ names f).card := by
    rw [Finset.card_sdiff_of_subset sub]; have := Finset.card_le_card sub; omega
  simp only [language,decode_encode,Option.some.injEq,exists_eq_left',Var,Fintype.card_coe]
  rw [count,size,pow_add,←Nat.mul_assoc,Nat.mul_lt_mul_right (by positivity : 0<2^(s \ names f).card)]

theorem majority {f g : CNF} (eq : Equivalent f g) : language (encode f) ↔ language (encode g) := by
  let s := names f ∪ names g
  have same : Models s f=Models s g := by
    unfold Models; congr 1; funext a; exact propext (eq (extend s a))
  rw [scaled f s Finset.subset_union_left,scaled g s Finset.subset_union_right,Fintype.card_congr (Equiv.cast same)]

private theorem guarded (f : CNF) (a : Assignment) :
    evalCNF a (f.map KleinOctantSATMajoritySelector.guardClause)=
      (a 0 || evalCNF (fun i => a (i+2)) f) := by
  have cl (c : Clause) : evalClause a (KleinOctantSATMajoritySelector.guardClause c)=
      (a 0 || evalClause (fun i => a (i+2)) c) := by
    simp [KleinOctantSATMajoritySelector.guardClause,KleinOctantSATMajoritySelector.shift,
      evalClause,List.any_map,Function.comp_def,evalLiteral]
    rfl
  induction f with
  | nil => simp
  | cons c f ih => simp only [List.map_cons,evalCNF_cons,cl,ih]; cases a 0 <;> simp

theorem calibrated {f g : CNF} (eq : Equivalent f g) (k h : ℕ) :
    Equivalent (KleinOctantSATMajorityCalibration.formula f k h) (KleinOctantSATMajorityCalibration.formula g k h) := by
  intro a
  simp only [KleinOctantSATMajorityCalibration.formula,evalCNF_cons,guarded,Bool.and_eq_true,Bool.or_eq_true]
  exact and_congr_right fun _ => or_congr_right (eq _)

end D5.S3.Geometry.AngularReadouts.KleinOctantSATMajoritySemanticEquivalence
