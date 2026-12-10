/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATFirstTrueIndexedWeights
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATFirstTrueIndexedWeights
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Compute the signed rational substitution at each numeric mesh vertex and axis from the source index and the sizes of the signed graph. Variable codes use original source names. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueIndexedTable
import D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueProjectionDirectory

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueIndexedWeights
open Complexity SAT KleinOctantSATFirstTrueSignedFile
open KleinOctantSATFirstTrueProjectionDirectory (code entries)
open KleinOctantSATFirstTrueSignedTable (table label)
open KleinOctantSATFirstTrueIndexedLookup (indexFile location locate)
open KleinOctantSATFirstTrueTable (number width)
open KleinOctantSATSharedAxisFaces (Axis)
set_option autoImplicit false

/-- An original choice carries a variable, an occurrence has unit weight and an added marker has weight -1. -/
def signedCode (idx : Complexity.Word) (i : ℕ) : ℕ :=
  match locate idx i with
  | some (.inl (v,b)) => 3+2*v+b.toNat
  | some (.inr _) => 1
  | none => 2

theorem signed_code (f : CNF) (i : Fin (table f).vertices) : signedCode (indexFile f) i.val=
    code f (KleinOctantSATFirstTrueSignedProjection.leaf f i) := by
  obtain ⟨x,rfl⟩ := (label f).surjective i
  unfold KleinOctantSATFirstTrueSignedProjection.leaf
  rw [Equiv.symm_apply_apply]
  cases x with
  | inl x =>
    have n : (label f (.inl x)).val=(number f x).val := rfl
    rw [signedCode,n,KleinOctantSATFirstTrueIndexedLookup.locate_number]
    rcases x with ⟨v,b⟩|i <;> simp [location,code]
  | inr b =>
    have bound : width f ≤ (label f (.inr b)).val := by
      change width f ≤ width f+(KleinOctantSATFirstTrueSignedTable.groupNumber f b).val
      omega
    rw [signedCode,KleinOctantSATFirstTrueIndexedLookup.locate_outside f _ bound]
    norm_num [code]

/-- Numbered intervals of vertices, in the ordering used by the triangle-file encoder. -/
def meshCodeWith (signed : ℕ → ℕ) (v e i a : ℕ) : ℕ :=
  let palette := 2*v+2*(e+2*v)
  if i<v then
    if a=0 then 0 else if a=1 then signed i else 1
  else if i<2*v then
    if a=1 then 0 else 1
  else if palette ≤ i ∧ i<palette+3 then
    if i=palette+a then 1 else 0
  else 1

def meshCode (idx : Complexity.Word) := meshCodeWith (signedCode idx)

theorem mesh_code (f : CNF) (p : Address (mesh f)) :
    meshCode (indexFile f) (table f).vertices (table f).rows p.1.val p.2.val=code f (replacement f p) := by
  obtain ⟨i,a⟩ := p
  obtain ⟨x,rfl⟩ := (index f).surjective i
  unfold replacement
  rw [Equiv.symm_apply_apply]
  let v := (table f).vertices
  let e := (table f).rows
  let pal := 2*v+2*(e+2*v)
  rcases x with (((i|i)|j)|c)|q
  · have h : ((index f) (.inl (.inl (.inl (.inl i))))).val=i.val := rfl
    rw [h]
    have lt : i.val<v := i.isLt
    change meshCode (indexFile f) v e i.val a.val=_
    fin_cases a <;> simp [meshCode,meshCodeWith,lt,KleinOctantSATPathGraphCircuit.leaf,code,signed_code]
  · have h : ((index f) (.inl (.inl (.inl (.inr i))))).val=v+i.val := rfl
    rw [h]
    have ge : ¬ v+i.val<v := by omega
    have lt : v+i.val<2*v := by have hi : i.val<v := i.isLt; omega
    change meshCode (indexFile f) v e (v+i.val) a.val=_
    fin_cases a <;> simp [meshCode,meshCodeWith,ge,lt,KleinOctantSATPathGraphCircuit.leaf,code]
  · let k := ((Equiv.prodCongr (KleinOctantSATPathGraphFiles.pathNumber v e) finTwoEquiv.symm).trans finProdFinEquiv) j
    have h : ((index f) (.inl (.inl (.inr j)))).val=v+v+k.val := rfl
    rw [h]
    have kt : k.val<(e+v*2)*2 := k.isLt
    have ge : ¬ v+v+k.val<v := by omega
    have ge' : ¬ v+v+k.val<2*v := by omega
    have low : ¬ 2*v+2*(e+2*v) ≤ v+v+k.val := by omega
    change meshCode (indexFile f) v e (v+v+k.val) a.val=_
    simp [meshCode,meshCodeWith,ge,ge',low,KleinOctantSATPathGraphCircuit.leaf,code]
  · have h : ((index f) (.inl (.inr c))).val=(v+v+(e+v*2)*2)+c.val := rfl
    have h' : ((index f) (.inl (.inr c))).val=pal+c.val := by rw [h]; dsimp [pal]; omega
    rw [h']
    have bound : c.val<3 := c.isLt
    have ge : ¬ pal+c.val<v := by dsimp [pal]; omega
    have ge' : ¬ pal+c.val<2*v := by dsimp [pal]; omega
    have lt : pal+c.val<pal+3 := by omega
    change meshCode (indexFile f) v e (pal+c.val) a.val=_
    change (if pal+c.val<v then _ else if pal+c.val<2*v then _ else
      if pal≤pal+c.val ∧ pal+c.val<pal+3 then _ else _) = _
    simp only [ge,ge',ite_false,Nat.le_add_right,lt,and_self,ite_true]
    by_cases same : a=c
    · subst c; simp [pal,KleinOctantSATPathGraphCircuit.leaf,code]
    · have ne : c.val≠a.val := fun eq => same (Fin.ext eq.symm)
      simp [pal,ne,same,KleinOctantSATPathGraphCircuit.leaf,code]
  · let k := finProdFinEquiv (KleinOctantSATPathGraphFiles.edgeNumber v e q.1,q.2)
    have h : ((index f) (.inr q)).val=(v+v+(e+v*2)*2+3)+k.val := rfl
    rw [h]
    let i := v+v+(e+v*2)*2+3+k.val
    have ge : ¬ i<v := by dsimp [i]; omega
    have ge' : ¬ i<2*v := by dsimp [i]; omega
    have high : ¬ i < 2*v+2*(e+2*v)+3 := by dsimp [i]; omega
    change meshCode (indexFile f) v e i a.val=_
    simp [meshCode,meshCodeWith,ge,ge',high,KleinOctantSATPathGraphCircuit.leaf,code]

end D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueIndexedWeights
