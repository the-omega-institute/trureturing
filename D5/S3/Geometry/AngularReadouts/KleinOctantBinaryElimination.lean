/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantBinaryElimination
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantBinaryElimination
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Boolean Gaussian elimination decides the consistency queries used to test clause winners. The dense rows include repeated variable positions modulo two, inconsistent unary domains and zero-dimensional systems. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantParityClosure

namespace D5.S3.Geometry.AngularReadouts.KleinOctantBinaryElimination
open ExactOneRookBlocks KleinOctantParityClosure
set_option autoImplicit false

abbrev Vec (n : ℕ) := Fin n → Bool
abbrev Row (n : ℕ) := Vec n × Bool
def dot : {n : ℕ} → Vec n → Vec n → Bool
  | 0,_,_ => false
  | _+1,x,y => (x 0 && y 0) ^^ dot (Fin.tail x) (Fin.tail y)
def Holds {n : ℕ} (r : Row n) (a : Vec n) := dot r.1 a=r.2
def All {n : ℕ} (rs : List (Row n)) (a : Vec n) := ∀ r∈rs, Holds r a
def add {n : ℕ} (r s : Row n) : Row n := (fun i => r.1 i ^^ s.1 i,r.2 ^^ s.2)
def tail {n : ℕ} (r : Row (n+1)) : Row n := (Fin.tail r.1,r.2)
def reduce {n : ℕ} (p r : Row (n+1)) : Row n := tail (if r.1 0 then add r p else r)

/-- Store the new coefficients before the next column uses them. -/
def storeRow {n : ℕ} (r : Row n) : Row n :=
  let data := Vector.ofFn r.1
  (fun i => data.get i,r.2)

@[simp] theorem store_eq {n : ℕ} (r : Row n) : storeRow r=r := by simp [storeRow]

def solve : {n : ℕ} → List (Row n) → Bool
  | 0,rs => rs.all (fun r => !r.2)
  | _+1,rs => match rs.find? (fun r => r.1 0) with
    | none => solve (rs.map (storeRow ∘ tail))
    | some p => solve (rs.map (storeRow ∘ reduce p))

theorem dot_add {n : ℕ} (x y a : Vec n) :
    dot (fun i => x i ^^ y i) a=(dot x a ^^ dot y a) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (((x 0 ^^ y 0) && a 0) ^^ dot (fun i => Fin.tail x i ^^ Fin.tail y i) (Fin.tail a))=_
    rw [ih]
    exact (show ∀ (u v w b c : Bool),
      (((u ^^ v) && w) ^^ (b ^^ c))=(((u && w) ^^ b) ^^ ((v && w) ^^ c)) by decide)
      _ _ _ _ _

private theorem head_eval {n : ℕ} (r : Row (n+1)) (d : Bool) (a : Vec n) :
    Holds r (Fin.cons d a) ↔ ((r.1 0 && d) ^^ dot (tail r).1 a)=r.2 := by
  simp [Holds,dot,tail]

private theorem reduce_iff {n : ℕ} (p r : Row (n+1)) (a : Vec n) :
    Holds (reduce p r) a ↔ Holds r (Fin.cons (p.2 ^^ dot (tail p).1 a) a) := by
  rw [head_eval]
  cases h : r.1 0
  · simp [reduce,h,Holds,tail]
  · simp only [reduce,h,ite_true,Holds,add,tail]
    change (dot (fun i => r.1 i.succ ^^ p.1 i.succ) a = (r.2 ^^ p.2)) ↔ _
    rw [dot_add]
    exact (show ∀ (x y b c : Bool), ((x ^^ y)=(b ^^ c)) ↔ ((true && (c ^^ y)) ^^ x)=b by decide)
      _ _ _ _

theorem correct {n : ℕ} (rs : List (Row n)) : solve rs=true ↔ ∃ a, All rs a := by
  induction n with
  | zero =>
    simp only [solve,List.all_eq_true,Bool.not_eq_true']
    exact ⟨fun h => ⟨Fin.elim0,fun r hr => (h r hr).symm⟩,fun ⟨_,h⟩ r hr => (h r hr).symm⟩
  | succ n ih =>
    unfold solve
    split
    next missing =>
      have zero (r) (hr : r∈rs) : r.1 0=false := by simpa using (List.find?_eq_none.mp missing r hr)
      simp only [store_eq,Function.comp_def] at *
      rw [ih]
      constructor
      · rintro ⟨a,ok⟩
        exact ⟨Fin.cons false a,fun r hr => (head_eval ..).mpr (by simpa [Holds,tail] using ok _ (List.mem_map_of_mem hr))⟩
      · rintro ⟨a,ok⟩
        refine ⟨Fin.tail a,?_⟩
        rintro _ h
        obtain ⟨r,hr,rfl⟩ := List.mem_map.mp h
        have eq := ok r hr
        simpa [Holds,dot,zero r hr,tail] using eq
    next p found =>
      have hp := List.find?_some found
      have mem := List.mem_of_find?_eq_some found
      simp only [store_eq,Function.comp_def] at *
      rw [ih]
      constructor
      · rintro ⟨a,ok⟩
        exact ⟨Fin.cons (p.2 ^^ dot (tail p).1 a) a,fun r hr => (reduce_iff p r a).mp (ok _ (List.mem_map_of_mem hr))⟩
      · rintro ⟨a,ok⟩
        have pivot := ok p mem
        change ((p.1 0 && a 0) ^^ dot (tail p).1 (Fin.tail a))=p.2 at pivot
        have eq : (p.2 ^^ dot (tail p).1 (Fin.tail a))=a 0 := by
          rw [hp] at pivot
          revert pivot
          generalize dot (tail p).1 (Fin.tail a)=y
          cases a 0 <;> cases y <;> cases p.2 <;> decide
        refine ⟨Fin.tail a,?_⟩
        rintro _ h
        obtain ⟨r,hr,rfl⟩ := List.mem_map.mp h
        apply (reduce_iff p r (Fin.tail a)).mpr
        rw [eq,Fin.cons_self_tail]
        exact ok r hr

end D5.S3.Geometry.AngularReadouts.KleinOctantBinaryElimination
