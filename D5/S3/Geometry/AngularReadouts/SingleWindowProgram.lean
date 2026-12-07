/- GID: D5/S3/Geometry/AngularReadouts/SingleWindowProgram
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/SingleWindowProgram
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Each visible name acts on the rational row basis of a single-window compatibility matrix. The resulting linear layers compute the native eight-frame polynomial at width 25 or 14. -/
import D5.S3.Geometry.AngularReadouts.LinearSlotProgram
import D5.S3.Geometry.AngularReadouts.ConcentricSlotFormula

namespace D5.S3.Geometry.AngularReadouts.SingleWindowProgram
open FreeSlotPolynomial PartialSlotFeasibility SingleWindowStates SingleWindowRank OrderedSlotProgram
open ConcentricSlotWindows LaminarSlotWindows CrossingSlotProfiles MvPolynomial
set_option autoImplicit false

private theorem move (t : Fin 9) (v : Name) (s u : State) :
    hit t (readSlot v s) u=hit t s (readSlot v u) := by
  apply Bool.eq_iff_iff.mpr
  simp only [hit,decide_eq_true_eq,read_contains,Bool.or_eq_true]
  constructor
  · rintro ⟨x,hs,hu⟩
    rcases hs with h|h
    · exact ⟨x-delta v,h,Or.inl (by rw [show t-(x-delta v)-delta v=t-x by abel]; exact hu)⟩
    · exact ⟨x+delta v,h,Or.inr (by rw [show t-(x+delta v)+delta v=t-x by abel]; exact hu)⟩
  · rintro ⟨x,hs,hu⟩
    rcases hu with h|h
    · exact ⟨x+delta v,Or.inl (by simpa using hs),by rw [show t-(x+delta v)=t-x-delta v by abel]; exact h⟩
    · exact ⟨x-delta v,Or.inr (by simpa using hs),by rw [show t-(x-delta v)=t-x+delta v by abel]; exact h⟩

def transition (c : Fin 3) (v : Name) : Sq (width c) ℚ :=
  Matrix.of fun i j => leftFactor c (readSlot v (basisState c i)) j

private theorem residual (c : Fin 3) (v : Name) (u : State) :
    (transition c v).mulVec (fun j => rightFactor c j u) =
      fun j => rightFactor c j (readSlot v u) := by
  funext i
  change (∑ j, leftFactor c (readSlot v (basisState c i)) j * rightFactor c j u)=_
  rw [←separated,basisRow]
  simp only [table,move]

private theorem words (c : Fin 3) (ss : List Name) :
    (ss.map (transition c)).prod.mulVec (fun j => rightFactor c j 0)=
      fun j => rightFactor c j (ss.foldr readSlot 0) := by
  induction ss with
  | nil => simp
  | cons s ss ih =>
    simp only [List.map_cons,List.prod_cons,←Matrix.mulVec_mulVec,ih,residual,List.foldr_cons]

def anchor (c : Fin 3) : Fin (width c) := ⟨0,by unfold width; split <;> decide⟩

private def start (c : Fin 3) : Sq (width c) ℚ :=
  Matrix.of fun i j => if i=anchor c then leftFactor c 0 j else 0

private def finish (c : Fin 3) : Sq (width c) ℚ :=
  Matrix.of fun i j => if j=anchor c then rightFactor c i 0 else 0

private theorem full (c : Fin 3) (s : Fin 8 → Name) :
    hit (target (localWindow c)) 0 ((List.ofFn s).foldr readSlot 0)=true ↔
      ConcentricSlotFormula.test c s=true := by
  rw [ConcentricSlotFormula.local_spec]
  have empty (t : Fin 9) (u : State) : hit t 0 u=true ↔ contains u t=true := by simp [hit,initial]
  rw [empty]
  rw [←classify_full 0 (localWindow c) (List.ofFn s) (by decide : 0≤0) (by simp [localWindow]),possible]
  apply exists_congr
  intro g
  apply and_congr_right
  intro _
  rw [at_zero]
  simp

private theorem word_matrix (c : Fin 3) (s : Fin 8 → Name) :
    start c*(List.ofFn fun i => transition c (s i)).prod*finish c=
      Matrix.of (fun i j => if i=anchor c ∧ j=anchor c ∧ ConcentricSlotFormula.test c s=true then (1:ℚ) else 0) := by
  let m := (List.ofFn fun i => transition c (s i)).prod
  have hz := words c (List.ofFn s)
  simp only [List.map_ofFn,Function.comp_def] at hz
  rw [Matrix.mul_assoc]
  apply Matrix.ext
  intro i j
  change (∑ q, (if i=anchor c then leftFactor c 0 q else 0) *
    (∑ b, m q b*(if j=anchor c then rightFactor c b 0 else 0)))=_
  by_cases hi : i=anchor c <;> by_cases hj : j=anchor c <;>
    simp only [hi,hj,ite_true,ite_false,mul_zero,zero_mul,Finset.sum_const_zero,Matrix.of_apply,
      true_and,false_and]
  change (∑ q, leftFactor c 0 q * (m.mulVec (fun b => rightFactor c b 0)) q)=_
  rw [show m.mulVec (fun b => rightFactor c b 0)=_ from hz,←separated]
  simp only [table,←full,target,localWindow]

noncomputable def block (c : Fin 3) : Program (Fin 8) (width c) :=
  LinearSlotProgram.program id (start c) (finish c) (fun _ => transition c)

theorem reads (c : Fin 3) : order (block c)=List.ofFn id := LinearSlotProgram.reads ..

theorem computes (c : Fin 3) (i j : Fin (width c)) :
    run (block c) i j =
      if i=anchor c ∧ j=anchor c then unrestricted 8 [localWindow c] else 0 := by
  rw [block,LinearSlotProgram.expansion,LaminarSlotPolynomial.visible_of_test _ _ _ (ConcentricSlotFormula.local_spec c)]
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,word_matrix,RingHom.mapMatrix_apply,
    Matrix.map_apply,Matrix.of_apply,id_eq]
  by_cases hi : i=anchor c <;> by_cases hj : j=anchor c <;>
    simp [hi,hj,apply_ite C,mul_ite]

end D5.S3.Geometry.AngularReadouts.SingleWindowProgram
