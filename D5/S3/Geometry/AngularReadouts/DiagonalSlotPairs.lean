/- GID: D5/S3/Geometry/AngularReadouts/DiagonalSlotPairs
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/DiagonalSlotPairs
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Alternating neutral and weighted triples give the edge-label product with the factor seven to the fifth power per edge. -/
import D5.S3.Geometry.AngularReadouts.DiagonalSlotBlocks

namespace D5.S3.Geometry.AngularReadouts.DiagonalSlotPairs
open IntervalTape FreeSlotPrefixSum DiagonalSlotTransfer DiagonalSlotWiring DiagonalSlotBlocks
set_option autoImplicit false
variable {m : ℕ} {X L R : Type*} [CommRing R]

def raw (xs : List X) (unit : L) (label : X → L) : List L :=
  xs.flatMap (fun x => [unit,unit,unit,label x,unit,unit])

theorem raw_length (xs : List X) (unit : L) (label : X → L) :
    (raw xs unit label).length=6*xs.length := by simp [raw,List.length_flatMap,Nat.mul_comm]

private theorem read_raw (xs : List X) (unit : L) (label : X → L) (i : ℕ) (hi : i<xs.length) (j : Fin 6) :
    (raw xs unit label)[6*i+j.val]'(by rw [raw_length]; omega) = if j=3 then label xs[i] else unit := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => fin_cases j <;> rfl
    | succ i =>
      have h : i<xs.length := by simpa using hi
      simpa only [raw,List.flatMap_cons,List.cons_append,List.nil_append,Nat.mul_succ,
        show 6*i+6+j.val=6*i+j.val+6 by omega,List.getElem_cons_succ] using ih i h

def pos (i : Fin m) (k : Fin 2) : Fin (2*m) := ⟨2*i.val+k.val,by omega⟩

private def pairs (m : ℕ) : Fin m × Fin 2 ≃ Fin (2*m) :=
  finProdFinEquiv.trans (finCongr (Nat.mul_comm ..))

private theorem pair_eq (i : Fin m) (k : Fin 2) : pairs m (i,k)=pos i k :=
  Fin.ext (by simp [pairs,finProdFinEquiv,pos,Nat.add_comm])

def left (i : Fin m) : Fin (2*m+1) := (pos i 1).castSucc
def right (i : Fin m) : Fin (2*m+1) := (pos i 1).succ

def edgeWeight (w : Fin m → R) (p : Path (2*m)) := ∏ i, kernel (w i) (p (left i)) (p (right i))

private theorem pair_weight (z : Fin (2*m) → R) (w : Fin m → R)
    (h : ∀ i, z (pos i 0)=0 ∧ z (pos i 1)=w i) (p : Path (2*m)) :
    pathWeight z p=7^m*edgeWeight w p := by
  let f (j : Fin (2*m)) := kernel (z j) (p j.castSucc) (p j.succ)
  change ∏ j, f j=_
  rw [← (pairs m).prod_comp f,Fintype.prod_prod_type]
  simp_rw [pair_eq]
  have two (i : Fin m) : (∏ j : Fin 2, f (pos i j))=7*kernel (w i) (p (left i)) (p (right i)) := by
    simp [Fin.prod_univ_two,f,(h i).1,(h i).2,kernel,left,right]
    rfl
  simp_rw [two]
  simp [edgeWeight,Finset.prod_mul_distrib]

/-- The six physical weights are (0,0,0,z,0,0) in this order for each input edge. -/
theorem contract [Algebra ℚ R] (xs : List X) (unit : L) (label : X → L) (read : L → R)
    (zero : read unit=0) (size : xs.length=m) (ws : List Window)
    (z : Fin (3*(2*m)) → R)
    (hz : ∀ j, z j=read ((raw xs unit label)[j.val]'(by rw [raw_length,size]; omega))) :
    MvPolynomial.aeval z (DiagonalSlotPolynomial.marked (3*(2*m)) (SlotVisibleFrame.compile (2*m) ws)) =
    7^(5*m)*∑ p : Path (2*m), if allowed p ws then
      edgeWeight (fun i => read (label (xs.get (i.cast size.symm)))) p else 0 := by
  subst m
  let w (i : Fin xs.length) := read (label (xs.get i))
  let c (j : Fin (2*xs.length)) := if h : j.val%2=1 then w ⟨j.val/2,by omega⟩ else 0
  have halves (i : Fin xs.length) : c (pos i 0)=0 ∧ c (pos i 1)=w i := by
    simp [c,pos,Nat.mul_add_div (by decide : 0<2)]
  have atRaw (i : Fin xs.length) (b : Fin 2) (k : Fin 3) :
      z (frame (pos i b) k) = if b=1 ∧ k=0 then w i else 0 := by
    rw [hz]
    let j : Fin 6 := ⟨3*b.val+k.val,by omega⟩
    have offset : (frame (pos i b) k).val=6*i.val+j.val := by dsimp [j,frame,pos]; omega
    simp only [getElem_congr_idx offset,read_raw xs unit label i.val i.isLt j]
    have eq : j=3 ↔ b=1 ∧ k=0 := by
      simp only [Fin.ext_iff,j]; omega
    by_cases h : b=1 ∧ k=0 <;> simp [eq,h,w,zero]
  have triples (j : Fin (2*xs.length)) :
      z (frame j 0)=c j ∧ z (frame j 1)=0 ∧ z (frame j 2)=0 := by
    obtain ⟨⟨i,b⟩,rfl⟩ := (pairs _).surjective j
    rw [pair_eq]
    fin_cases b <;> simp [atRaw,(halves i).1,(halves i).2]
  rw [DiagonalSlotBlocks.contract ws z c triples]
  have each (p : Path (2*xs.length)) :
      (if allowed p ws then pathWeight c p else 0) =
      7^xs.length*(if allowed p ws then edgeWeight w p else 0) := by
    rw [pair_weight c w halves]; split <;> simp
  simp_rw [each]
  rw [← Finset.mul_sum,← mul_assoc,show (49:R)=7^2 by norm_num,← pow_mul,← pow_add]
  simp only [w,Fin.cast_refl]
  congr 2
  omega

end D5.S3.Geometry.AngularReadouts.DiagonalSlotPairs
