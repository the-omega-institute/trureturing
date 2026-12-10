/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATAxisTableWords
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATAxisTableWords
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Self-delimiting binary incidence tables and two-bit axis certificates have exact parsers. The executable face verifier accepts precisely proper three-axis readings. -/
import D5.S0.Computability.BinaryMachine.UnaryWords
import D5.S3.Geometry.AngularReadouts.KleinOctantSATSharedAxisFaces

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATAxisTableWords
open Complexity.SAT KleinOctantSATSharedAxisFaces
set_option autoImplicit false
variable {A : Type} {n k : ℕ}

def emit (one : A → Word) (a : Fin n → A) := (List.ofFn a).flatMap one

def readMany (one : Parser A) : (n : ℕ) → Parser (Fin n → A)
  | 0 => fun w => some (Fin.elim0,w)
  | n+1 => fun w => do
    let (x,s) ← one w
    let (xs,t) ← readMany one n s
    return (Fin.cons x xs,t)

theorem readMany_iff (one : Parser A) (put : A → Word)
    (exactly : ∀ w x t, one w=some (x,t) ↔ w=put x++t)
    (w : Word) (a : Fin n → A) (t : Word) :
    readMany one n w=some (a,t) ↔ w=emit put a++t := by
  induction n generalizing w t with
  | zero =>
    have eq : a=Fin.elim0 := Subsingleton.elim _ _
    subst a
    simp [readMany,emit]
  | succ n ih =>
    rw [show emit put a=put (a 0) ++ emit put (Fin.tail a) by simp [emit,List.ofFn_succ,Fin.tail_def]]
    constructor
    · intro h
      cases hx : one w with
      | none => simp [readMany,hx] at h
      | some v =>
        obtain ⟨x,s⟩ := v
        cases hs : readMany one n s with
        | none => simp [readMany,hx,hs] at h
        | some v =>
          obtain ⟨xs,rest⟩ := v
          simp [readMany,hx,hs] at h
          obtain ⟨rfl,rfl⟩ := h
          simp [Fin.tail_cons,(exactly ..).mp hx,(ih ..).mp hs]
    · intro h
      have hx := (exactly _ (a 0) (emit put (Fin.tail a)++t)).mpr (by simpa [List.append_assoc] using h)
      have hs := (ih (emit put (Fin.tail a)++t) (Fin.tail a) t).mpr rfl
      simp [readMany,hx,hs]

theorem emit_bound (one : A → Word) (a : Fin n → A) (B : ℕ) (h : ∀ i,(one (a i)).length ≤ B) :
    (emit one a).length ≤ n*B := by
  induction n with
  | zero => simp [emit]
  | succ n ih =>
    rw [show emit one a=one (a 0)++emit one (Fin.tail a) by simp [emit,List.ofFn_succ,Fin.tail_def]]
    simpa [Nat.succ_mul,Nat.add_comm] using Nat.add_le_add (h 0) (ih (Fin.tail a) (fun i => h i.succ))

def readIndex (v : ℕ) : Parser (Fin v) := fun w => do
  let (x,t) ← readNat w
  if h : x<v then return (⟨x,h⟩,t) else none

private theorem index_iff (v : ℕ) (w : Word) (i : Fin v) (t : Word) :
    readIndex v w=some (i,t) ↔ w=writeNat i.val++t := by
  constructor
  · intro h
    cases e : readNat w with
    | none => simp [readIndex,e] at h
    | some p =>
      obtain ⟨x,s⟩ := p
      by_cases lt : x<v
      · simp [readIndex,e,lt] at h
        obtain ⟨rfl,rfl⟩ := h
        exact readNat_eq_some e
      · simp [readIndex,e,lt] at h
  · rintro rfl
    simp [readIndex]

structure Table (arity : ℕ) where
  vertices : ℕ
  rows : ℕ
  atIndex : Fin rows → Fin arity → Fin vertices

def file (T : Table k) : Word := writeNat T.vertices ++ writeNat T.rows ++
  emit (emit (fun i => writeNat i.val)) T.atIndex

def parse (k : ℕ) (w : Word) : Option (Table k) := do
  let (v,s) ← readNat w
  let (m,t) ← readNat s
  let (rows,tail) ← readMany (readMany (readIndex v) k) m t
  if tail.isEmpty then return ⟨v,m,rows⟩ else none

theorem parse_iff (w : Word) (T : Table k) : parse k w=some T ↔ w=file T := by
  have rows (v m : ℕ) (t : Word) (a : Fin m → Fin k → Fin v) (rest : Word) :=
    readMany_iff _ _ (fun _ _ _ => readMany_iff _ _ (index_iff v) _ _ _) t a rest
  constructor
  · intro h
    cases h₁ : readNat w with
    | none => simp [parse,h₁] at h
    | some p =>
      obtain ⟨v,s⟩ := p
      cases h₂ : readNat s with
      | none => simp [parse,h₁,h₂] at h
      | some p =>
        obtain ⟨m,t⟩ := p
        cases h₃ : readMany (readMany (readIndex v) k) m t with
        | none => simp [parse,h₁,h₂,h₃] at h
        | some p =>
          obtain ⟨a,rest⟩ := p
          cases rest with
          | cons hd tl => simp [parse,h₁,h₂,h₃] at h
          | nil =>
            simp [parse,h₁,h₂,h₃] at h
            subst T
            simp [file,readNat_eq_some h₁,readNat_eq_some h₂,(rows ..).mp h₃]
  · rintro rfl
    have h₃ := (rows T.vertices T.rows _ T.atIndex []).mpr (List.append_nil _).symm
    simp [parse,file,List.append_assoc,h₃]

theorem file_bounds (T : Table k) :
    T.vertices+T.rows+2 ≤ (file T).length ∧ (file T).length ≤ T.vertices+T.rows+2+T.rows*(k*T.vertices) := by
  let put (x : Fin T.vertices) := writeNat x.val
  have h := emit_bound (emit put) T.atIndex (k*T.vertices) (fun i => emit_bound put (T.atIndex i) T.vertices
    (fun j => by simpa only [put,Complexity.SATBounds.writeNat_length] using Nat.succ_le_of_lt (T.atIndex i j).isLt))
  dsimp only [put] at h
  simp only [file,List.length_append,Complexity.SATBounds.writeNat_length]
  omega

def axisBits (x : Axis) : Word := ![[false,false],[false,true],[true,false]] x

def readAxis : Parser Axis
  | false::false::w => some (0,w)
  | false::true::w => some (1,w)
  | true::false::w => some (2,w)
  | _ => none

private theorem axis_iff (w : Word) (x : Axis) (t : Word) :
    readAxis w=some (x,t) ↔ w=axisBits x++t := by
  match w with
  | [] => fin_cases x <;> simp [readAxis,axisBits]
  | [_] => fin_cases x <;> simp [readAxis,axisBits]
  | b::c::s => cases b <;> cases c <;> fin_cases x <;> simp [readAxis,axisBits]

def checked (T : Table 3) (a : Fin T.vertices → Axis) : Bool :=
  decide (∀ i, a (T.atIndex i 0) ≠ a (T.atIndex i 1) ∧
    a (T.atIndex i 1) ≠ a (T.atIndex i 2) ∧ a (T.atIndex i 2) ≠ a (T.atIndex i 0))

private theorem distinct_iff : ∀ p : Axis → Axis,
    (p 0 ≠ p 1 ∧ p 1 ≠ p 2 ∧ p 2 ≠ p 0) ↔ Function.Injective p := by
  unfold Function.Injective
  decide +kernel

def verify (w cert : Word) : Bool := (do
  let T ← parse 3 w
  let (a,rest) ← readMany readAxis T.vertices cert
  return rest.isEmpty && checked T a).getD false

theorem checked_iff (T : Table 3) (a : Fin T.vertices → Axis) : checked T a=true ↔ ∀ i, Legal (T.atIndex i) a := by
  simp only [checked,decide_eq_true_eq]
  exact forall_congr' (fun i => distinct_iff (a ∘ T.atIndex i))

theorem verify_encoded (T : Table 3) (a : Fin T.vertices → Axis) :
    verify (file T) (emit axisBits a)=checked T a := by
  have h := (readMany_iff _ _ axis_iff _ a []).mpr (List.append_nil _).symm
  simp [verify,(parse_iff _ T).mpr rfl,h]

theorem verify_iff (w cert : Word) : verify w cert=true ↔ ∃ (T : Table 3) (a : Fin T.vertices → Axis),
    w=file T ∧ cert=emit axisBits a ∧ ∀ i, Legal (T.atIndex i) a := by
  constructor
  · intro h
    cases hw : parse 3 w with
    | none => simp [verify,hw] at h
    | some T =>
      cases hc : readMany readAxis T.vertices cert with
      | none => simp [verify,hw,hc] at h
      | some p =>
        obtain ⟨a,s⟩ := p
        simp [verify,hw,hc] at h
        obtain ⟨rfl,ok⟩ := h
        exact ⟨T,a,(parse_iff ..).mp hw,by simpa using (readMany_iff _ _ axis_iff ..).mp hc,(checked_iff ..).mp ok⟩
  · rintro ⟨T,a,rfl,rfl,ok⟩
    have hc := (readMany_iff _ _ axis_iff _ a []).mpr (List.append_nil _).symm
    simp [verify,(parse_iff _ T).mpr rfl,hc,(checked_iff ..).mpr ok]

theorem certificate_length (a : Fin n → Axis) : (emit axisBits a).length = 2*n := by
  induction n with
  | zero => simp [emit]
  | succ n ih =>
    rw [show emit axisBits a=axisBits (a 0)++emit axisBits (Fin.tail a) by simp [emit,List.ofFn_succ,Fin.tail_def]]
    have h : ∀ x : Axis, (axisBits x).length=2 := by decide
    rw [List.length_append,h,ih,Nat.mul_succ,Nat.add_comm]

theorem accepted_length {w cert : Word} (ok : verify w cert=true) : cert.length ≤ 2*w.length := by
  obtain ⟨T,a,rfl,rfl,_⟩ := (verify_iff ..).mp ok
  rw [certificate_length]
  have := (file_bounds T).1
  omega

end D5.S3.Geometry.AngularReadouts.KleinOctantSATAxisTableWords
