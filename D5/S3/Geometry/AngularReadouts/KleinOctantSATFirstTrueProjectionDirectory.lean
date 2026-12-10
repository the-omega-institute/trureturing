/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATFirstTrueProjectionDirectory
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATFirstTrueProjectionDirectory
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Serialize the variable-or-constant substitution in physical vertex-major, axis-minor order. Each unary entry names one of three rational constants or one of the two weights of an occurring source variable. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueSignedFile

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueProjectionDirectory
open Complexity.SAT KleinOctantSATFirstTrueSignedFile
open KleinOctantSATClauseFreeVariables (names Var)
open KleinOctantSATFirstTrueCircuit (Label)
open KleinOctantSATSharedAxisFaces (Axis)
open KleinOctantSATAxisTableWords (emit)
set_option autoImplicit false

def admissible {I : Type} : I ⊕ ℚ → Prop
  | .inl _ => True
  | .inr q => q=0 ∨ q=1 ∨ q= -1

theorem allowed (f : CNF) (p : Address (mesh f)) : admissible (replacement f p) := by
  have inner (v : Fin (KleinOctantSATFirstTrueSignedTable.table f).vertices) :
      admissible (KleinOctantSATFirstTrueSignedProjection.leaf f v) := by
    unfold KleinOctantSATFirstTrueSignedProjection.leaf
    rcases (KleinOctantSATFirstTrueSignedTable.label f).symm v with (_|_)|_ <;> simp [admissible]
  unfold replacement
  obtain ⟨i,a⟩ := p
  rcases (index f).symm i with (((v|v)|_)|c)|_
  · fin_cases a <;> first | exact inner _ | exact Or.inl rfl | exact Or.inr (Or.inl rfl)
  · fin_cases a <;> first | exact Or.inl rfl | exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inl rfl)
  · by_cases h : a=c <;> simp [KleinOctantSATPathGraphCircuit.leaf,h,admissible]
  · exact Or.inr (Or.inl rfl)

def code (f : CNF) : Label f ⊕ ℚ → ℕ
  | .inl (v,b) => 3+2*v.val+b.toNat
  | .inr q => if q=0 then 0 else if q=1 then 1 else 2

def readCode (f : CNF) (k : ℕ) : Option (Label f ⊕ ℚ) :=
  if k=0 then some (.inr 0) else if k=1 then some (.inr 1) else if k=2 then some (.inr (-1)) else
    let v := (k-3)/2
    if h : v∈names f then some (.inl (⟨v,h⟩,decide ((k-3)%2=1))) else none

theorem read_code (f : CNF) (s : Label f ⊕ ℚ) (h : admissible s) : readCode f (code f s)=some s := by
  cases s with
  | inl v =>
    obtain ⟨v,b⟩ := v
    cases b <;> simp (disch := omega) [code,readCode,v.property,Nat.mul_comm,Nat.add_assoc,
      show (v.val*2+1)/2=v.val by omega] <;> split_ifs <;> first | rfl | omega
  | inr q =>
    rcases h with h|h|h <;> subst q <;> norm_num [code,readCode]

def entries (f : CNF) := List.ofFn fun i : Fin ((mesh f).vertices*3) =>
  code f (replacement f (finProdFinEquiv.symm i))

theorem entry (f : CNF) (p : Address (mesh f)) :
    ((entries f)[(finProdFinEquiv p).val]?).bind (readCode f) = some (replacement f p) := by
  have len : (finProdFinEquiv p).val < (entries f).length := by simpa only [entries,List.length_ofFn] using (finProdFinEquiv p).isLt
  rw [List.getElem?_eq_getElem len]
  simp only [Option.bind_some,entries,List.getElem_ofFn]
  change readCode f (code f (replacement f (finProdFinEquiv.symm (finProdFinEquiv p)))) = _
  rw [Equiv.symm_apply_apply]
  exact read_code f _ (allowed f p)

def directory (f : CNF) := Complexity.SAT.writeValues Complexity.SAT.writeNat (entries f)

/-- The mesh size supplies the record count. A valid directory consumes the whole input. -/
def lookup (f : CNF) (bits : Complexity.Word) (p : Address (mesh f)) : Option (Label f ⊕ ℚ) := do
  let (xs,tail) ← Complexity.SAT.readMany Complexity.SAT.readNat ((mesh f).vertices*3) bits
  if tail.isEmpty then xs[(finProdFinEquiv p).val]?.bind (readCode f) else none

theorem lookup_directory (f : CNF) (p : Address (mesh f)) :
    lookup f (directory f) p = some (replacement f p) := by
  have parse := Complexity.SAT.readMany_writeValues Complexity.SAT.readNat Complexity.SAT.writeNat
    Complexity.SAT.readNat_writeNat (entries f) []
  simp only [List.append_nil] at parse
  rw [show (entries f).length=(mesh f).vertices*3 from List.length_ofFn] at parse
  unfold lookup
  rw [show Complexity.SAT.readMany Complexity.SAT.readNat ((mesh f).vertices*3) (directory f) = _ from parse]
  exact entry f p

private theorem code_bound (f : CNF) (s : Label f ⊕ ℚ) : code f s ≤ 2*(Complexity.SAT.encode f).length+2 := by
  cases s with
  | inr q => by_cases hz : q=0 <;> by_cases ho : q=1 <;> simp [code,hz,ho]
  | inl x =>
    obtain ⟨v,b⟩ := x
    obtain ⟨j,_,eq⟩ := Finset.mem_image.mp v.property
    have hv := KleinOctantLiteralListReduction.index_lt
      (List.get_mem f (KleinOctantSATClauseConflictGraph.row f j)) (KleinOctantSATClauseConflictGraph.literal_mem f j)
    change (KleinOctantSATClauseConflictGraph.lit f j).var=v.val at eq
    rw [eq] at hv
    cases b <;> simp only [code,Bool.toNat_false,Bool.toNat_true] <;> omega

theorem directory_length (f : CNF) :
    (directory f).length ≤ 2592*((Complexity.SAT.encode f).length+1)^3 := by
  let L := (Complexity.SAT.encode f).length
  have bound (xs : List ℕ) (h : ∀ x∈xs, x≤2*L+2) :
      (Complexity.SAT.writeValues Complexity.SAT.writeNat xs).length ≤ xs.length*(2*L+3) := by
    induction xs with
    | nil => simp [Complexity.SAT.writeValues]
    | cons x xs ih =>
      have k := ih (fun y hy => h y (by simp [hy]))
      have v := h x (by simp)
      simp only [Complexity.SAT.writeValues,List.length_append,Complexity.SATBounds.writeNat_length,
        List.length_cons,Nat.add_mul,one_mul]
      omega
  have a := bound (entries f) (by
    intro x hx
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
    exact code_bound f _)
  have hv := (mesh_bounds f).1
  change (mesh f).vertices ≤ 288*(L+1)^2 at hv
  have hlen : (entries f).length=(mesh f).vertices*3 := List.length_ofFn
  rw [hlen] at a
  change (directory f).length ≤ _ at a
  have t := Nat.mul_le_mul_right (2*L+3) (Nat.mul_le_mul_right 3 hv)
  change (directory f).length ≤ 2592*(L+1)^3
  nlinarith only [a,t,Nat.zero_le L,Nat.zero_le (L^2),Nat.zero_le (L^3)]

end D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueProjectionDirectory
