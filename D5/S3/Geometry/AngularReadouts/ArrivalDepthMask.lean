/- GID: D5/S3/Geometry/AngularReadouts/ArrivalDepthMask
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/ArrivalDepthMask
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: First arrival is determined by the last noncentral letter. A polynomial-size arithmetic mask tests any prescribed depth using only pairs of existing ordered gate bits. -/
import D5.S3.Geometry.AngularReadouts.ExactArrivalProjection
import D5.S3.Geometry.AngularReadouts.RectangularRayFormula

namespace D5.S3.Geometry.AngularReadouts.ArrivalDepthMask
open BlueprintRayAddress ProjectiveRayTerminal ExactArrivalProjection PrimitiveGateReduction
open RayTableauBits RayRegisterReadout RayLiftWiring BooleanLookupFormula RayDynamicGeometry
open IntervalSlotReader IntervalBlueprintSlots
set_option autoImplicit false

def At (h j : ℕ) (d : Fin 4) := (h≤j → d=0) ∧ (j+1=h → d≠0)
instance (h j : ℕ) (d : Fin 4) : Decidable (At h j d) := by unfold At; infer_instance

def Pattern (h : ℕ) (w : Word) := h≤w.length ∧ ∀ j (inside : j<w.length), At h j w[j]

private theorem snoc (h : ℕ) (w : Word) (d : Fin 4) :
    Pattern h (w++[d]) ↔ if d=0 then Pattern h w else h=w.length+1 := by
  have endVal : (w++[d])[w.length]'(by simp)=d := by simp
  constructor
  · rintro ⟨fit,all⟩
    simp only [List.length_append,List.length_cons,List.length_nil,Nat.zero_add] at fit
    have endAt := all w.length (by simp)
    rw [endVal] at endAt
    obtain ⟨tail,last⟩ := endAt
    split <;> rename_i cond
    · refine ⟨by by_contra! le; exact last (by omega) cond,?_⟩
      intro j hj
      have ok := all j (by simp; omega)
      rwa [List.getElem_append_left hj] at ok
    · by_contra ne
      exact cond (tail (by omega))
  · intro casesAt
    split at casesAt <;> rename_i cond
    · obtain ⟨fit,all⟩ := casesAt
      refine ⟨by simp; omega,?_⟩
      intro j hj
      by_cases pre : j<w.length
      · simpa only [List.getElem_append_left pre] using all j pre
      · have eq : j=w.length := by simp at hj; omega
        subst j; rw [endVal]; exact ⟨fun _ => cond,fun h => by omega⟩
    · subst h
      refine ⟨by simp,?_⟩
      intro j hj
      simp at hj
      refine ⟨fun tail => by omega,?_⟩
      intro atEnd
      have eq : j=w.length := by omega
      subst j; rwa [endVal]

theorem geometric (h : ℕ) (w : Word) :
    firstDepth (primitive (encode w))=some h ↔ Pattern h w := by
  induction w using List.reverseRecOn with
  | nil =>
    have first : firstDepth (primitive (encode []))=some 0 := by decide
    simp [first,Pattern,eq_comm]
  | append_singleton w d ih =>
    rw [snoc]
    split <;> rename_i cond
    · subst d
      change firstDepth (primitive (encode (w++List.replicate 1 0)))=some h ↔ _
      rw [ProjectiveAddressDepth.central_suffix,primitive_scale _ (Nat.two_pow_pos _),ih]
    · have read := (primitive_iff (w.length+1) (primitive (encode (w++[d]))) (w++[d])).mpr ⟨by simp,rfl⟩
      rw [final_corner w d cond _ read]
      simp [eq_comm]

private def low (s : Fin 3) : Fin 6 := ⟨2*(2-s.val),by have := s.isLt; omega⟩
private def high (s : Fin 3) : Fin 6 := ⟨(low s).val+1,by change 2*(2-s.val)+1<6; omega⟩

variable {n : ℕ}

def central (j : Fin (3*n)) : Expr n :=
  .mul (.var (.inl (frame j,low (subletter j)))) (.var (.inl (frame j,high (subletter j))))

theorem central_eval {R : Type*} [CommRing R] (j : Fin (3*n)) (b : Index n → Bool) (c : Fin 3) (r : ℚ →+* R) :
    (central j).eval r (assign b)=if digitsOf c (readGate b) j=0 then 1 else 0 := by
  have table : ∀ (c : Fin 3) (g : Gate) (s : Fin 3), atLetter (fromGate c g) s=0 ↔
      bits (w:=6) g (low s)=true ∧ bits (w:=6) g (high s)=true := by decide
  simp only [native_digit,table]
  have get := unpacked (fun t => b (.inl (frame j,t)))
  change bits (w:=6) (readGate b (frame j))=_ at get
  rw [get]
  simp only [central,Formula.eval,assign]
  split <;> split <;> simp_all

/-- Only columns at or following the requested last corner need a test. -/
def positions (n h : ℕ) := (List.finRange (3*n)).drop (h-1)

def test (h : ℕ) (j : Fin (3*n)) : Expr n :=
  if j.val+1=h then .sub (.scalar 1) (central j) else central j

def mask (n h : ℕ) : Expr n :=
  if h≤3*n then every (positions n h) (test h) else .scalar 0

private theorem mem_positions (h : ℕ) (j : Fin (3*n)) : j ∈ positions n h ↔ h≤j.val+1 := by
  simp only [positions,List.mem_iff_getElem,List.getElem_drop,List.length_drop,List.length_finRange,List.getElem_finRange,Fin.ext_iff,Fin.val_cast]
  constructor
  · rintro ⟨i,_,e⟩; omega
  · intro le
    exact ⟨j.val-(h-1),by have := j.isLt; omega,by omega⟩

theorem mask_eval {R : Type*} [CommRing R] (h : ℕ) (c : Fin 3) (b : Index n → Bool) (r : ℚ →+* R) :
    (mask n h).eval r (assign b)=if firstDepth (address c (List.ofFn (readGate b)))=some h then 1 else 0 := by
  classical
  let ds := digitsOf c (readGate b)
  have key : firstDepth (address c (List.ofFn (readGate b)))=some h ↔
      h≤3*n ∧ ∀ j ∈ positions n h, At h j.val (ds j) := by
    change firstDepth (primitive (encode _))=some h ↔ _
    rw [← list_digits,geometric]
    simp only [Pattern,List.length_ofFn,List.getElem_ofFn]
    constructor
    · rintro ⟨bound,all⟩; exact ⟨bound,fun j _ => all j.val j.isLt⟩
    · rintro ⟨bound,all⟩
      refine ⟨bound,fun i hi => ?_⟩
      let j : Fin (3*n) := ⟨i,hi⟩
      by_cases t : h ≤ i+1
      · exact all j ((mem_positions h j).mpr t)
      · exact ⟨fun _ => by omega,fun _ => by omega⟩
  simp only [key,mask]
  split <;> rename_i bound
  · rw [every_eval _ _ (fun j => if j.val+1=h then ds j≠0 else ds j=0) _ _ (by
      intro j
      by_cases eq : j.val+1=h <;> by_cases z : digitsOf c (readGate b) j=0 <;> simp [test,eq,Formula.eval,central_eval j b c r,ds,z])]
    have rel (j : Fin (3*n)) (mem : j∈positions n h) :
        (if j.val+1=h then ds j≠0 else ds j=0) ↔ At h j.val (ds j) := by
      have := (mem_positions h j).mp mem
      by_cases e : j.val+1=h <;> simp [At,e,show (h≤j.val) ↔ ¬j.val+1=h by omega]
    simp only [bound,true_and]
    congr 1; exact propext (forall_congr' fun j => forall_congr' (rel j))
  · simp [Formula.eval,bound]

theorem bounds (n h : ℕ) : (mask n h).gates≤3*(3*n-(h-1)) ∧ (mask n h).degree≤2*(3*n-(h-1)) := by
  unfold mask
  split
  · simpa [positions] using every_bounds (positions n h) (test (n:=n) h) 2 2
      (by intro j; unfold test; split <;> simp [central,Formula.gates,Formula.degree])
  · simp [Formula.gates,Formula.degree]

end D5.S3.Geometry.AngularReadouts.ArrivalDepthMask
