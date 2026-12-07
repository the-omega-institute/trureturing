/- GID: D5/S3/Geometry/AngularReadouts/IntervalDifferenceCompiler
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/IntervalDifferenceCompiler
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A window compiler for Boolean variables and forbidden ternary differences realizes every admissible assignment with a fixed multiplicity. -/
import D5.S3.Geometry.AngularReadouts.IntervalBoolean

namespace D5.S3.Geometry.AngularReadouts.IntervalDifferenceCompiler
open IntervalBoolean IntervalFiber IntervalTape IntervalRayColoring IntervalRecordCount
set_option autoImplicit false

def slot (i : ℕ) := 7*i+6
def mark (i : ℕ) := slot i+1

def registers : ℕ → List Window
  | 0 => []
  | i+1 => registers i ++ windows (7*i)

private def pins (a : ℕ → Bool) (n : ℕ) : List Pin :=
  List.ofFn (fun i : Fin n => (mark i,bit (a i)))

private theorem pin_mem (a : ℕ → Bool) {n : ℕ} (i : Fin n) :
    (mark i,bit (a i)) ∈ pins a n := List.mem_ofFn.mpr ⟨i,rfl⟩

private def lastBit (a : ℕ → Bool) : ℕ → Fin 3
  | 0 => 0
  | i+1 => bit (a i)

private theorem register_fiber (a : ℕ → Bool) (n : ℕ) :
    Nonempty (Fiber (7*n) (registers n) (pins a n) (lastBit a n) (2^n)) := by
  induction n with
  | zero => simpa [registers,pins,lastBit] using (Nonempty.intro start)
  | succ i ih =>
    obtain ⟨f⟩ := ih
    have grow : pins a (i+1) = pins a i ++ [(mark i,bit (a i))] := List.ofFn_succ_last
    simpa only [Nat.mul_succ,pow_succ,registers,grow,lastBit,mark,slot] using register f (a i)

structure Ban (n : ℕ) where
  left : Fin n
  right : Fin n
  diff : Fin 3
  deriving DecidableEq

def Allows {n : ℕ} (a : Fin n → Bool) (e : Ban n) :=
  bit (a e.right) - bit (a e.left) ≠ e.diff

def Valid {n : ℕ} (a : Fin n → Bool) (es : List (Ban n)) := ∀ e ∈ es, Allows a e

instance {n : ℕ} (a : Fin n → Bool) (es : List (Ban n)) : Decidable (Valid a es) :=
  inferInstanceAs (Decidable (∀ e ∈ es, bit (a e.right) - bit (a e.left) ≠ e.diff))

def length {n : ℕ} (es : List (Ban n)) := 7*n+7*es.length

def compile {n : ℕ} : List (Ban n) → List Window
  | [] => registers n
  | e::es => compile es ++ edgeChecks (length es) (mark e.left) (mark e.right) e.diff

private def finish {n : ℕ} (a : ℕ → Bool) : List (Ban n) → Fin 3
  | [] => lastBit a n
  | e::_ => bit (a e.right)+(2-e.diff)

private theorem compiled {n : ℕ} (a : ℕ → Bool) (es : List (Ban n)) :
    Nonempty (Fiber (length es) (compile es) (pins a n) (finish a es)
      (if Valid (fun i => a i) es then 2^(n+es.length) else 0)) := by
  induction es with
  | nil => simpa [length,compile,finish,Valid] using register_fiber a n
  | cons e es ih =>
    obtain ⟨f⟩ := ih
    have h := edge f (pin_mem a e.left) (pin_mem a e.right) e.diff
    have slots : length (e::es) = length es + 7 := by simp [length,Nat.mul_succ,Nat.add_assoc]
    have exp : n+(e::es).length = (n+es.length)+1 := by simp [Nat.add_assoc]
    let v : Fin n → Bool := fun i => a i
    have next : Valid v (e::es) ↔ Allows v e ∧ Valid v es := by simp [Valid]
    have mult :
        (if Valid v es then 2^(n+es.length) else 0) *
            (2*(if bit (a e.right)-bit (a e.left)=e.diff then 0 else 1)) =
        if Valid v (e::es) then 2^(n+(e::es).length) else 0 := by
      simp only [next,exp,pow_succ,Allows,v]
      by_cases valid : Valid v es <;>
        by_cases fail : bit (a e.right)-bit (a e.left)=e.diff <;> simp_all [v]
    rw [slots,← mult]
    exact h

theorem compile_fits {n : ℕ} (es : List (Ban n)) : ∀ w ∈ compile es, Fits (length es) w := by
  obtain ⟨f⟩ := compiled (fun _ => false) es
  exact f.windows_fit

theorem window_count {n : ℕ} (es : List (Ban n)) : (compile es).length = 3*n+4*es.length := by
  have regs (k : ℕ) : (registers k).length=3*k := by
    induction k with
    | zero => rfl
    | succ k ih => simp [registers,windows,bridge,ih,Nat.mul_succ]
  induction es with
  | nil => simp [compile,regs]
  | cons e es ih => simp [compile,edgeChecks,bridge,ih,Nat.mul_succ,Nat.add_assoc]

private theorem has_reset {n : ℕ} (es : List (Ban n)) (i : Fin n) : reset (slot i) ∈ compile es := by
  have regs (k j : ℕ) (hj : j<k) : reset (slot j) ∈ registers k := by
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases h : j=k
      · simp [registers,windows,slot,h]
      · exact List.mem_append_left _ (ih (by omega))
  induction es with
  | nil => exact regs n i i.isLt
  | cons e es ih => exact List.mem_append_left _ ih

/-- The marked coordinates in the weight monomial are individual raw Boolean frames. -/
def decode {n : ℕ} (xs : List Bool) : Fin n → Bool := fun i => xs[slot i]?.getD false

theorem fiber_count {n : ℕ} (a : Fin n → Bool) (es : List (Ban n)) :
    ∃ ts : Finset (List Bool),
      (∀ xs, xs ∈ ts ↔ xs.length=length es ∧ passes (compile es) xs ∧ decode xs=a) ∧
      ts.card = if Valid a es then 2^(n+es.length) else 0 := by
  let v (i : ℕ) := if h : i<n then a ⟨i,h⟩ else false
  have extn : (fun i : Fin n => v i) = a := by funext i; simp [v]
  obtain ⟨f⟩ := compiled v es
  refine ⟨f.tapes,?_,by simpa only [extn] using f.exact_card⟩
  intro xs
  rw [f.exact_mem]
  apply and_congr_right
  intro hl
  apply and_congr_right
  intro hw
  have equal (i : Fin n) : pref xs (mark i) = bit (decode xs i) := by
    have lt : slot i < xs.length := by
      have := i.isLt
      simp only [slot,hl,length]; omega
    simpa [mark,decode,List.getElem?_eq_getElem lt] using read_bit _ lt (hw _ (has_reset es i))
  have inj : Function.Injective bit := by decide
  constructor
  · intro hp
    funext i
    have eq := hp _ (pin_mem v i)
    rw [equal] at eq
    simpa [v] using inj eq
  · rintro rfl p hp
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hp
    simpa [v] using equal i

end D5.S3.Geometry.AngularReadouts.IntervalDifferenceCompiler
