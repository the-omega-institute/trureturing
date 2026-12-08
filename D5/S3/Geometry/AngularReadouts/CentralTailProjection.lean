/- GID: D5/S3/Geometry/AngularReadouts/CentralTailProjection
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/CentralTailProjection
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Setting each late central variable to one and each late noncentral variable to zero recovers the prefix polynomial at any depth, by a size-preserving rational projection. -/
import D5.S3.Geometry.AngularReadouts.CentralTailPolynomial
import D5.S3.Combinatorics.AlgebraicComplexity.Matching.Projection

namespace D5.S3.Geometry.AngularReadouts.CentralTailProjection
open BlueprintRayAddress ProjectiveRayTerminal SparsePinnedRay SparseSlotOrientations IntervalSlotReader
open IntervalTape IntervalBlueprintSlots SortedRayRecords FreeSlotPolynomial AxisRaySums PrimitiveGateReduction
open CentralTailRecords CentralTailPolynomial AxisFramePolynomial MvPolynomial
set_option autoImplicit false
variable {m k : ℕ}

def trim (m k : ℕ) (x : Var (m+k)) : Var m ⊕ ℚ :=
  if fit : x.1.val < m then .inl (⟨x.1.val,fit⟩,x.2)
  else .inr (if x.2=name (slot 63) then 1 else 0)

private theorem old (a : Fin m) (s : Name) :
    trim m k (a.castAdd k,s)=.inl (a,s) := by simp [trim,a.isLt]

private theorem late (i : Fin k) (s : Name) :
    trim m k (i.natAdd m,s)=.inr (if s=name (slot 63) then 1 else 0) := by simp [trim]

private theorem drop_suffix (p : MvPolynomial (Var m) ℚ) :
    bind₁ (OmegaMatching.leaf ∘ trim m k) (rename (embed k) p * suffix m k)=p := by
  have vars : (OmegaMatching.leaf ∘ trim m k) ∘ (embed k)=X (R:=ℚ) := by
    funext x; obtain ⟨i,s⟩ := x
    simp [Function.comp_apply,embed,old,OmegaMatching.leaf]
  rw [map_mul,bind₁_rename,vars,bind₁_X_left]
  simp [suffix,map_prod,late,OmegaMatching.leaf]

private theorem prefix_seen (c : Fin 3) (a : Fin (m+k) → Gate)
    (allCentral : ∀ j : Fin k, a (j.natAdd m)=63) :
    (CentralTailRecords.blocks m (address c (List.ofFn a))).isSome := by
  let gs := List.ofFn fun i : Fin m => a (i.castAdd k)
  have tail : List.ofFn a=gs++List.replicate k 63 := by
    rw [List.ofFn_add]
    change gs++List.ofFn (fun i => a (i.natAdd m))=_
    simp [allCentral,List.ofFn_const]
  let bs := blocksFor c gs
  have same : blocksFor c (List.ofFn a)=bs++List.replicate k (0,0,0) := by
    rw [←RectangularRayQueries.inverse (bs++List.replicate k (0,0,0)) c,gates_pad,tail,gates_blocksFor]
  have erase (j : ℕ) : primitive (encode (word (bs++List.replicate j (0,0,0))))=primitive (encode (word bs)) := by
    induction j with
    | zero => simp
    | succ j ih => rw [List.replicate_succ',←List.append_assoc,BoundedSlotDepth.pad_ray,ih]
  have len := gates_length bs c
  have pre : CentralTailRecords.blocks m (address c (List.ofFn a))=some bs := by
    apply (blocks_iff ..).mpr
    constructor
    · simpa [bs,gs,gates_blocksFor] using len.symm
    · simp [address,same,erase]
  simp [pre]

theorem kill_fresh (ps : Pins (m+k)) (ws : List Window) (c : Fin 3) (box : Ray) :
    bind₁ (OmegaMatching.leaf ∘ trim m k) (fresh ps ws c box)=0 := by
  classical
  rw [fresh,map_sum]
  apply Finset.sum_eq_zero
  intro p hp
  have absent := (Finset.mem_filter.mp hp).2
  by_cases yes : verify ps ws c p=true
  · obtain ⟨gs,len,rfl,_,_⟩ := (RectangularRayQueries.gate_witness ..).mp yes
    rw [score_address _ _ _ _ _ len yes]
    let a : Fin (m+k) → Gate := fun i => gs[i.val]'(by have := i.isLt; omega)
    have eq : List.ofFn a=gs := by
      apply List.ext_getElem
      · simpa using len.symm
      · intro i hi hj
        simp [a]
    have bad : ∃ j : Fin k, a (j.natAdd m)≠63 := by
      by_contra! allCentral
      have seen := prefix_seen c a allCentral
      rw [eq] at seen
      cases h : CentralTailRecords.blocks m (address c gs) <;> simp [h] at *
    obtain ⟨j,off⟩ := bad
    rw [←eq,term_on,map_prod]
    apply Finset.prod_eq_zero (Finset.mem_univ (j.natAdd m))
    have identity : ∀ g : Gate, name (slot g)=name (slot 63) ↔ g=63 := by decide
    simp [Function.comp_apply,late,OmegaMatching.leaf,(identity _).not.mpr off]
  · simp [score,yes]

theorem project (ps : Pins (m+k)) (ws : List Window) (c : Fin 3) (box : Ray) :
    bind₁ (OmegaMatching.leaf ∘ trim m k) (polynomial ps ws c box) =
      if tailOK m ps then polynomial (prefixPins m ps) ws c box else 0 := by
  rw [CentralTailPolynomial.split,map_add,kill_fresh,add_zero]
  split <;> simp [drop_suffix]

theorem prefix_circuit (ps : Pins (m+k)) (ws : List Window) (c : Fin 3) (box : Ray) (s : ℕ)
    (compatible : tailOK m ps=true) (h : Nc.Computes (polynomial ps ws c box) s) :
    Nc.Computes (polynomial (prefixPins m ps) ws c box) s := by
  have projected := OmegaMatching.computes_project (trim m k) h
  rw [project,ite_eq_left compatible] at projected
  exact projected

theorem padded_circuit (ps : Pins (m+k)) (ws : List Window) (c : Fin 3) (box : Ray) (s d : ℕ)
    (noneNew : arrivals ps ws c box=∅) (h : Nc.CSize (polynomial (prefixPins m ps) ws c box) s d) :
    Nc.CSize (polynomial ps ws c box) (s+2*k+2) (d+k) := by
  rw [(factor_iff ..).mpr noneNew]
  split
  · have renameBound : Nc.CSize (rename (embed k) (polynomial (prefixPins m ps) ws c box)) s d :=
      ⟨h.1.rename _,(totalDegree_rename_le ..).trans h.2⟩
    have tailBound : Nc.CSize (suffix m k) (2*k+1) k := by
      simpa [suffix,Nat.mul_comm] using Nc.CSize.prod Finset.univ
        (fun (j : Fin k) _ => Nc.CSize.var (F:=ℚ) (j.natAdd m,name (slot 63)))
    simpa [Nat.add_assoc] using renameBound.mul tailBound
  · simpa using (Nc.CSize.const (X:=Var (m+k)) (0:ℚ)).mono (s':=s+2*k+2) (d':=d+k) (by omega) (by omega)

end D5.S3.Geometry.AngularReadouts.CentralTailProjection
