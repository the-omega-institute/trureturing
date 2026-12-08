/- GID: D5/S3/Geometry/AngularReadouts/ExactArrivalProjection
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/ExactArrivalProjection
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A terminal corner forces first geometric arrival at the last raw digit. The final raw depth alone carries the unit-slab permanent and graph projections. -/
import D5.S3.Geometry.AngularReadouts.FirstArrivalProjection
import D5.S3.Geometry.AngularReadouts.ProjectiveAddressDepth

namespace D5.S3.Geometry.AngularReadouts.ExactArrivalProjection
open BlueprintRayAddress ProjectiveRayTerminal IntervalBlueprintSlots IntervalSlotReader FreeSlotPolynomial
open SparsePinnedRay SparseSlotOrientations IntervalTape SortedRayRecords AxisFramePolynomial AxisRaySums
open UnitSlabVisibleProjection UnitSlabRecords MvPolynomial
set_option autoImplicit false

def firstDepth (p : Ray) := (ProjectiveDepthProfile.profile p).map ProjectiveDepthProfile.Profile.firstDepth

private theorem raw_hit (p : Ray) (one : content p=1) (n : ℕ) :
    (primitiveRead n p).isSome=true ↔ ∃ v, ProjectiveDepthProfile.profile p=some v ∧ v.firstDepth≤n := by
  have eq := congrArg Option.isSome (ProjectiveBoxWitness.read_spec n p)
  rw [← ProjectiveDepthProfile.threshold]
  simpa [primitiveRead,one,ProjectiveBoxWitness.readProjective] using eq.symm

theorem final_corner (u : Word) (d : Fin 4) (corner : d≠0) (p : Ray)
    (read : primitiveRead (u.length+1) p=some (u++[d])) : firstDepth p=some (u.length+1) := by
  have pos := ((primitive_iff ..).mp read).2
  have one : content p=1 := pos ▸ primitive_content _ (encode_positive _)
  obtain ⟨v,found,hi⟩ := (raw_hit p one (u.length+1)).mp (by simp [read])
  have no : ¬v.firstDepth≤u.length := by
    intro le
    have early := (raw_hit p one u.length).mpr ⟨v,found,le⟩
    cases seen : primitiveRead u.length p with
    | none => simp [seen] at early
    | some w =>
      obtain ⟨len,pt⟩ := (primitive_iff ..).mp seen
      have dir := (direction_iff _ _ (encode_positive w) (encode_positive (u++[d]))).mpr (pt.symm.trans pos)
      have eq := (ProjectiveAddressDepth.ordered_depth w (u++[d]) (by simp [len])).mp dir
      have last := congrArg List.getLast? eq
      simp [len] at last
      exact corner last
  simp [firstDepth,found,show v.firstDepth=u.length+1 by omega]

/-- The final raw digit determines exact arrival even when earlier digits include centers. -/
theorem exact_iff_corner (u : Word) (d : Fin 4) (p : Ray)
    (read : primitiveRead (u.length+1) p=some (u++[d])) : firstDepth p=some (u.length+1) ↔ d≠0 := by
  refine ⟨?_,fun corner => final_corner u d corner p read⟩
  rintro exactDepth rfl
  have pt := ((primitive_iff ..).mp read).2
  have before : p=primitive (encode u) := by
    change p=primitive (encode (u++List.replicate 1 0)) at pt
    rwa [ProjectiveAddressDepth.central_suffix,primitive_scale _ (Nat.two_pow_pos _)] at pt
  have one : content p=1 := before ▸ primitive_content _ (encode_positive _)
  have earlier := (primitive_iff u.length p u).mpr ⟨rfl,before⟩
  obtain ⟨v,found,le⟩ := (raw_hit p one u.length).mp (by simp [earlier])
  simp [firstDepth,found] at exactDepth
  omega

/-- One unordered slot can have witnesses with different first raw depths. -/
theorem mixed_slot :
    slot 3=slot 24 ∧ PrimitiveGateReduction.address 0 [3]=(5,1,1) ∧
    PrimitiveGateReduction.address 0 [24]=(3,9,5) ∧
    firstDepth (5,1,1)=some 2 ∧ firstDepth (3,9,5)=some 3 := by decide

noncomputable def layer {n : ℕ} (depth : ℕ) (ps : Pins n) (ws : List Window) (c : Fin 3) (box : Ray) :=
  ∑ p ∈ (Finset.Iic box).filter (fun p => firstDepth p=some depth), score (term n) ps ws c p

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- All specializations that vanish on last frames ending in a central raw letter
    factor through the exact final-depth layer, for arbitrary pins, windows and boxes. -/
theorem specialize {m : ℕ} (f : Var (m+1) → R) (ps : Pins (m+1)) (ws : List Window) (c : Fin 3) (box : Ray)
    (mask : ∀ j b, b.2.2=(0 : Fin 4) → f (Fin.last m,name (slot (frameRead j b).1))=0) :
    aeval f (layer (3*(m+1)) ps ws c box)=aeval f (polynomial ps ws c box) := by
  classical
  rw [layer,polynomial,map_sum,map_sum]
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro p inside outside
  have early : firstDepth p≠some (3*(m+1)) := fun h => outside (Finset.mem_filter.mpr ⟨inside,h⟩)
  by_cases yes : verify ps ws c p=true
  · obtain ⟨ks,read,_,_⟩ := (verify_iff ..).mp yes
    have len := ((primitive_iff ..).mp read).1
    rw [word_size] at len
    induction ks using List.reverseRecOn with
    | nil => simp at len
    | append_singleton ks b _ =>
      have count : ks.length=m := by simp at len; omega
      let u := word ks++[b.1,b.2.1]
      have eq : word (ks++[b])=u++[b.2.2] := by simp [u,word,digits,List.flatMap_append]
      have size : u.length+1=3*(m+1) := by simp [u,word_size,count]; omega
      have central : b.2.2=0 := by
        by_contra other
        rw [eq,←size] at read
        exact early (size ▸ final_corner u b.2.2 other p read)
      obtain ⟨j,entry⟩ := SingleTerminalSlot.last_block ks b c
      rw [count] at entry
      let gs := gates c (ks++[b])
      have l : gs.length=m+1 := by simp [gs,gates_length,count]
      let a : Fin (m+1) → Gate := fun i => gs[i.val]'(by have := i.isLt; omega)
      have rows : List.ofFn a=gs := by
        apply List.ext_getElem
        · simpa using l.symm
        · intro i hi hj; simp only [List.getElem_ofFn]; rfl
      have g : a (Fin.last m)=(frameRead j b).1 := by
        change gs[m]?=some (frameRead j b).1 at entry
        rw [List.getElem?_eq_getElem (by omega)] at entry
        exact Option.some.inj entry
      change primitiveRead _ p=some _ at read
      simp only [score,yes,ite_true,read,Option.bind_some,parse_word,Option.map_some,Option.getD_some]
      change aeval f (term (m+1) gs)=0
      rw [←rows,term_on,map_prod]
      apply Finset.prod_eq_zero (Finset.mem_univ (Fin.last m))
      simp [g,mask j b central]
  · simp [score,yes]

omit [Algebra ℚ R] in
private theorem two_slots {m : ℕ} (v : Fin (m+1) → R) (j : Fin 3) (b : Block) (h : b.2.2=0) :
    row v (Fin.last m,name (slot (frameRead j b).1))=0 := by
  have table : ∀ (j : Fin 3) (b : Block), b.2.2=0 →
      slot (frameRead j b).1≠(0,0) ∧ slot (frameRead j b).1≠(2,5) := by decide
  obtain ⟨noA,noB⟩ := table j b h
  simp [row,SlotWeightFilter.first,FreeSlotPolynomial.native,noA,noB]

open IntervalDifferenceCompiler in
theorem permanent {r : ℕ} (A : Matrix (Fin r) (Fin r) R) :
    let es := bans r
    let n := length es+1
    aeval (labels A) (layer (3*n) (∅ : Pins n) (compile es) 0 (box n))=A.permanent := by
  dsimp only
  rw [specialize (labels A) _ _ _ _ (two_slots _)]
  exact UnitSlabVisibleProjection.permanent A

theorem graph {v m : ℕ} (es : List (IntervalGraphCompiler.Edge v)) (frames : IntervalGraphCompiler.length es=m+1) :
    0 < aeval (row (fun _ : Fin (m+1) => (1:ℚ))) (layer (3*(m+1)) (∅ : Pins (m+1))
      (IntervalGraphCompiler.compile es) 0 (box (m+1))) ↔
      ∃ c : IntervalGraphCompiler.Coloring v, IntervalGraphCompiler.Proper c es := by
  rw [specialize _ _ _ _ _ (two_slots _)]
  have h := UnitSlabVisibleProjection.graph es
  dsimp only at h
  rwa [frames] at h

end D5.S3.Geometry.AngularReadouts.ExactArrivalProjection
