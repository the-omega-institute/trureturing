/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantResidueFormula
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantResidueFormula
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A division-free formula on the physical numerator bits detects the common signed residue once, with explicit gate and degree bounds independent of the denominator value. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantFiniteRoots
import D5.S3.Geometry.AngularReadouts.KleinOctantGridReadback
import D5.S3.Geometry.AngularReadouts.RayDynamicGeometry

namespace D5.S3.Geometry.AngularReadouts.KleinOctantResidueFormula
set_option autoImplicit false

open BooleanLookupFormula RayDynamicGeometry KleinOctantSynchronousRows
open KleinOctantSynchronousWeights KleinOctantFiniteRoots KleinOctantSupportPeriod
open KleinOctantFoldedChain KleinOctantEndpointLifts KleinOctantThirdsLink TernarySupportTransfer
variable {m b : ℕ} {σ R : Type*} [CommRing R]

def negBit (x : Formula σ) : Formula σ := .sub (.scalar 1) x

def zeroWord (x : Fin b → Formula σ) := every (List.finRange b) fun h => negBit (x h)

theorem read_zero (w : Fin b → Digit) : readWord w=0 ↔ ∀ h, w h=0 := by
  induction b with
  | zero => simp [readWord]
  | succ b ih =>
    rw [Fin.forall_fin_succ]
    simp [readWord,ih,Fin.val_eq_zero_iff]

open scoped Classical in
theorem zero_eval (x : Fin b → Formula σ) (w : Fin b → Digit) (c : ℚ →+* R) (v : σ → R)
    (hx : ∀ h, (x h).eval c v=if w h=0 then 0 else 1) :
    (zeroWord x).eval c v=if readWord w=0 then 1 else 0 := by
  classical
  rw [zeroWord,every_eval (p:=fun h => w h=0)]
  · simp [read_zero]
  · intro h
    by_cases e : w h=0 <;> simp [negBit,Formula.eval,hx,e]

theorem zero_bounds (x : Fin b → σ) :
    (zeroWord (fun h => .var (x h))).gates≤2*b ∧
    (zeroWord (fun h => .var (x h))).degree≤b := by
  simpa [zeroWord] using every_bounds (List.finRange b) (fun h => negBit (.var (x h))) 1 1
    (fun _ => ⟨by rfl,by rfl⟩)

private theorem lookupCost (k : ℕ) (x : Fin k → Formula σ) (leaf : (Fin k → Bool) → ℚ)
    (g d : ℕ) (bound : ∀ j, (x j).gates≤g ∧ (x j).degree≤d) :
    (Formula.lookup k x (fun s => .scalar (leaf s))).gates+(2*g+4)≤2^k*(2*g+4) ∧
    (Formula.lookup k x (fun s => .scalar (leaf s))).degree≤k*d := by
  induction k with
  | zero => simp [Formula.lookup,Formula.gates,Formula.degree]
  | succ k ih =>
    have step (a : Bool) := ih (fun j => x j.succ) (fun s => leaf (Fin.cons a s))
      (fun j => bound j.succ)
    obtain ⟨lg,ld⟩ := step false
    obtain ⟨rg,rd⟩ := step true
    obtain ⟨zg,zd⟩ := bound 0
    simp only [Formula.lookup,Formula.gates,Formula.degree,Nat.zero_add,Nat.zero_max,
      pow_succ,Nat.add_mul,Nat.one_mul]
    rw [Nat.mul_right_comm (2^k) 2 (2*g+4)]
    omega

def supportOf (s : Fin 107 → Bool) := Finset.univ.filter fun j => s j

open scoped Classical in
noncomputable def localTest (x : Fin b → Fin 107 → σ) (i t : ℕ) : Formula σ :=
  Formula.lookup 107 (fun j => zeroWord (fun h => .var (x h j)))
    (fun s => .scalar (if fiber (supportOf s) (iter (t:ℤ) i) then 1 else 0))

open scoped Classical in
noncomputable def accepts (M : ℕ) (x : Fin b → Fin (m+1) → Fin 107 → σ) : Formula σ :=
  negBit (every (List.finRange M) fun t => negBit (every (List.finRange (m+1))
    fun i => localTest (fun h j => x h i j) i.val t.val))

variable (w : Word m b) (den : Fin b → Digit)

private theorem phys_zero (hd : 0<readWord den) (i : Fin (m+1)) (j : Fin 107) :
    phys den w i j=0 ↔ readWord (fun h => w h (physical i j))=0 := by
  have nz : (readWord den:ℚ)≠0 := by exact_mod_cast hd.ne'
  simp [phys,value,div_eq_zero_iff,nz]

open scoped Classical in
theorem local_eval (hd : 0<readWord den) (i : Fin (m+1)) (t : ℕ)
    (x : Fin b → Fin 107 → σ) (c : ℚ →+* R) (v : σ → R)
    (hx : ∀ h j, v (x h j)=if w h (physical i j)=0 then 0 else 1) :
    (localTest x i.val t).eval c v=if fiber (zeros (phys den w i)) (iter (t:ℤ) i.val) then 1 else 0 := by
  classical
  let mask := fun j => decide (phys den w i j=0)
  have eq : supportOf mask=zeros (phys den w i) := by ext j; simp [supportOf,mask,zeros]
  rw [localTest,Formula.eval_lookup _ _ _ _ _ mask]
  · simp only [Formula.eval,eq]
    split <;> simp
  · intro j
    rw [zero_eval (fun h => .var (x h j)) (fun h => w h (physical i j)) c v (fun h => hx h j)]
    simp [mask,phys_zero w den hd]

open scoped Classical in
theorem accepts_eval (hd : 0<readWord den) (M : ℕ)
    (x : Fin b → Fin (m+1) → Fin 107 → σ) (c : ℚ →+* R) (v : σ → R)
    (hx : ∀ h i j, v (x h i j)=if w h (physical i j)=0 then 0 else 1) :
    (accepts M x).eval c v=if ∃ t : Fin M, ∀ i, fiber (zeros (phys den w i)) (iter (t.val:ℤ) i.val)
      then 1 else 0 := by
  classical
  let P := fun (t : Fin M) (i : Fin (m+1)) => fiber (zeros (phys den w i)) (iter (t.val:ℤ) i.val)
  have row (t : Fin M) : (every (List.finRange (m+1)) (fun i =>
      localTest (fun h j => x h i j) i.val t.val)).eval c v=if ∀ i, P t i then 1 else 0 := by
    rw [every_eval (p:=P t)]
    · simp
    · exact fun i => local_eval w den hd i t.val _ c v (fun h j => hx h i j)
  unfold accepts negBit
  simp only [Formula.eval,map_one]
  rw [every_eval (p:=fun t => ¬ ∀ i, P t i)]
  · simp only [List.mem_finRange,forall_const]
    by_cases h : ∃ t, ∀ i, P t i
    · obtain ⟨t,ht⟩ := h
      rw [ite_eq_right (fun no => no t ht),ite_eq_left ⟨t,ht⟩,sub_zero]
    · rw [ite_eq_left (fun t ht => h ⟨t,ht⟩),ite_eq_right h,sub_self]
  · intro t
    by_cases ht : ∀ i, P t i <;> simp [Formula.eval,row,ht]

def localGates (b : ℕ) := 2^107*(2*(2*b)+4)
def gateBound (M m b : ℕ) := ((localGates b+1)*(m+1)+2)*M+1
def degreeBound (M m b : ℕ) := 107*b*(m+1)*M

theorem accepts_bounds (M : ℕ) (x : Fin b → Fin (m+1) → Fin 107 → σ) :
    (accepts M x).gates≤gateBound M m b ∧ (accepts M x).degree≤degreeBound M m b := by
  classical
  have localB (t : Fin M) (i : Fin (m+1)) :
      (localTest (fun h j => x h i j) i.val t.val).gates≤localGates b ∧
      (localTest (fun h j => x h i j) i.val t.val).degree≤107*b := by
    unfold localTest localGates
    have H := lookupCost 107 _ (fun s => if fiber (supportOf s) (iter (t.val:ℤ) i.val) then 1 else 0) (2*b) b (fun j => zero_bounds (fun h => x h i j))
    exact ⟨(Nat.le_add_right _ _).trans H.1,H.2⟩
  have blocks (t : Fin M) := every_bounds (List.finRange (m+1)) _ _ _ (localB t)
  have finalB := every_bounds (List.finRange M) (fun t => negBit (every (List.finRange (m+1))
      fun i => localTest (fun h j => x h i j) i.val t.val))
      ((localGates b+1)*(m+1)+1) (107*b*(m+1)) (by
        intro t
        simpa [negBit,Formula.gates,Formula.degree] using
          And.intro (Nat.add_le_add_right (blocks t).1 1) (blocks t).2)
  simpa [accepts,negBit,gateBound,degreeBound,Formula.gates,Formula.degree] using
    And.intro (Nat.add_le_add_right finalB.1 1) finalB.2


end D5.S3.Geometry.AngularReadouts.KleinOctantResidueFormula
