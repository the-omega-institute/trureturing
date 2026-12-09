/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantWinnerTests
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantWinnerTests
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Compile the odd clause equations, a binary domain table, current zeros and a proposed winner to a dense Boolean linear system. Running the certified solver at each occurrence computes the propagation closure. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantBinaryElimination

namespace D5.S3.Geometry.AngularReadouts.KleinOctantWinnerTests
open KleinOctantBinaryElimination KleinOctantParityClosure ExactOneRookBlocks
set_option autoImplicit false
variable {v m : ℕ} (F : Formula v m) (U : Fin v → Bool → Bool)

def unit {n : ℕ} (x : Fin n) : Vec n := fun i => decide (i=x)
def pin {n : ℕ} (x : Fin n) (b : Bool) : Row n := (unit x,b)

private theorem dot_zero {n : ℕ} (a : Vec n) : dot (fun _ => false) a=false := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (false ^^ dot (fun _ => false) (Fin.tail a))=false
    rw [ih]; rfl

private theorem dot_unit {n : ℕ} (x : Fin n) (a : Vec n) : dot (unit x) a=a x := by
  induction n with
  | zero => exact Fin.elim0 x
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) x
    · have ht : Fin.tail (unit (0 : Fin (n+1)))=fun _ => false := by
        funext i; simp [Fin.tail,unit]
      change ((true && a 0) ^^ dot (Fin.tail (unit 0)) (Fin.tail a))=_
      simp [ht,dot_zero]
    · have ht : Fin.tail (unit j.succ)=unit j := by funext i; simp [Fin.tail,unit]
      have h0 : unit j.succ 0=false := by simp [unit,Ne.symm (Fin.succ_ne_zero j)]
      change ((unit j.succ 0 && a 0) ^^ dot (Fin.tail (unit j.succ)) (Fin.tail a))=_
      simp only [h0,Bool.false_and,Bool.false_xor,ht]
      exact ih j (Fin.tail a)

def clause (c : Fin m) : Row v :=
  add (add (pin (F c 0) true) (pin (F c 1) false)) (pin (F c 2) false)

private theorem clause_ok (c : Fin m) (a : Vec v) : Holds (clause F c) a ↔ odd (a ∘ F c) := by
  simp [clause,Holds,add,pin,KleinOctantBinaryElimination.dot_add,dot_unit,odd]

def tests (D : Finset (Fin v)) (c : Fin m) (j : Fin 3) : List (Row v) :=
  (List.finRange m).map (clause F) ++
  ((List.finRange v).filter (fun x => !(U x false))).map (fun x => pin x true) ++
  ((List.finRange v).filter (fun x => !(U x true) || decide (x∈D))).map (fun x => pin x false) ++
  (List.finRange 3).map (fun s => pin (F c s) (decide (s=j)))

theorem compiled (D : Finset (Fin v)) (c : Fin m) (j : Fin 3) (a : Vec v) :
    All (tests F U D c j) a ↔ Relax F (fun x b => U x b=true) D a ∧ ∀ s, a (F c s)=decide (s=j) := by
  have pinOk (x : Fin v) (b : Bool) : Holds (pin x b) a ↔ a x=b := by simp [pin,Holds,dot_unit]
  have append (xs ys : List (Row v)) : All (xs++ys) a ↔ All xs a ∧ All ys a := by
    unfold All
    simp only [List.mem_append,or_imp,forall_and]
  have mapped {A : Type} (xs : List A) (f : A → Row v) :
      All (xs.map f) a ↔ ∀ x∈xs, Holds (f x) a := by
    constructor
    · exact fun h x hx => h _ (List.mem_map_of_mem hx)
    · rintro h _ hy
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
      exact h x hx
  simp only [tests,append,mapped,List.mem_filter,List.mem_finRange,true_and,
    Bool.not_eq_true',Bool.or_eq_true,decide_eq_true_eq,forall_const,clause_ok,pinOk]
  constructor
  · rintro ⟨⟨⟨parity,ones⟩,zeros⟩,win⟩
    refine ⟨⟨parity,fun x => ?_,fun x hx => zeros x (.inr hx)⟩,win⟩
    cases val : a x with
    | false => by_contra bad; exact Bool.noConfusion (val.symm.trans (ones x (by simpa using bad)))
    | true => by_contra bad; exact Bool.noConfusion (val.symm.trans (zeros x (.inl (by simpa using bad))))
  · rintro ⟨⟨parity,dom,zeros⟩,win⟩
    refine ⟨⟨⟨parity,fun x hx => ?_⟩,fun x hx => ?_⟩,win⟩
    · have good := dom x
      cases val : a x <;> simp_all
    · rcases hx with hx|hx
      · have good := dom x
        cases val : a x <;> simp_all
      · exact zeros x hx

def testWinner (D : Finset (Fin v)) (c : Fin m) (j : Fin 3) := solve (tests F U D c j)

theorem test_iff (D : Finset (Fin v)) (c : Fin m) (j : Fin 3) :
    testWinner F U D c j=true ↔ Supports F (fun x b => U x b=true) D c j := by
  unfold testWinner Supports
  rw [correct]
  exact exists_congr (compiled F U D c j)

def scan (D : Finset (Fin v)) : Finset (Fin v) :=
  D ∪ (((Finset.univ : Finset (Fin m × Fin 3)).filter (fun cj => !(testWinner F U D cj.1 cj.2))).image
    (fun cj => F cj.1 cj.2))

theorem scan_eq (D : Finset (Fin v)) : scan F U D=step F (fun x b => U x b=true) D := by
  ext x
  simp only [scan,Finset.mem_union,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and,
    Bool.not_eq_true',Prod.exists,mem_step,←test_iff,Bool.not_eq_true,and_comm]

def run : ℕ → Finset (Fin v)
  | 0 => ∅
  | n+1 => scan F U (run n)

theorem computes (n : ℕ) : run F U n=rounds F (fun x b => U x b=true) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [run,rounds,scan_eq,ih]

end D5.S3.Geometry.AngularReadouts.KleinOctantWinnerTests
