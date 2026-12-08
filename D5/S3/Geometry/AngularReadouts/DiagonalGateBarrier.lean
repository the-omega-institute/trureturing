/- GID: D5/S3/Geometry/AngularReadouts/DiagonalGateBarrier
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/DiagonalGateBarrier
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A cyclic matching must encounter two of the eight diagonal gate slots and forces every six by six permanent projection below cap 275. -/
import D5.S3.Geometry.AngularReadouts.ReverseSlotIncidence

namespace D5.S3.Geometry.AngularReadouts.DiagonalGateBarrier
open BlueprintRayAddress PrimitiveGateReduction IntervalSlotReader IntervalTape
open FreeSlotPolynomial SlotCompletion BoundedSlotPermanent SaturatedSlotMultiplicity SlotBoxIncidence
open SharedSlotPermanentBarrier TernaryWindowWitness TernaryBoxPermanent
open SaturatedWindowObstruction RunCoefficientWitness MvPolynomial
set_option autoImplicit false
variable {v : ℕ}
attribute [local irreducible] kept records gatesFor

def diagonal (i : Fin 8) : Name := ⟨(i,i),le_rfl⟩

private theorem level (ds : Fin 6 → Gate) (k : Fin 6) (i : Fin 8) (hit : name (slot (ds k))=diagonal i) :
    flat (shadow (List.ofFn ds)) k := by
  let gs := List.ofFn ds
  have left (j : Fin 7) :
      (Fin.cons (α:=fun _ => Fin 3) 0 (shadow gs)) j=color (prefixValue gs j.val) := by
    refine Fin.cases ?_ (fun _ => rfl) j
    simp only [Fin.cons_zero,Fin.val_zero,prefixValue,List.take_zero,List.foldl_nil]; decide
  have same : ∀ (g : Gate) (r : Fin 8) (a : Fin 9), name (slot g)=diagonal r → accumulate a g=a := by decide
  change (Fin.cons (α:=fun _ => Fin 3) 0 (shadow gs)) k.castSucc=color (prefixValue gs (k.val+1))
  rw [left]
  have pos : k.val<gs.length := by simpa only [gs,List.length_ofFn] using k.isLt
  unfold prefixValue
  rw [List.take_succ_eq_append_getElem pos,List.foldl_append]
  change color ((gs.take k.val).foldl accumulate 1) = color (accumulate ((gs.take k.val).foldl accumulate 1) (gs[k.val]))
  have g : gs[k.val]=ds k := by simp only [gs,List.getElem_ofFn]
  rw [g,same _ _ _ hit]

/-- The six translations of Fin 6 partition the 36 cells. Some translation
    contains two distinct images of diagonal slots, independently of the labeling. -/
private theorem cyclic_pair (f : (Fin 1 × Name) ≃ Cell 6) :
    ∃ (π : Equiv.Perm (Fin 6)) (i j : Fin 8), i≠j ∧
      matching π (f (0,diagonal i))=1 ∧ matching π (f (0,diagonal j))=1 := by
  let pos := fun i => f (0,diagonal i)
  let diff := fun i => (pos i).1-(pos i).2
  obtain ⟨i,j,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt diff (by decide)
  let π := Equiv.addRight (diff i)
  have atCell (k : Fin 8) (hk : diff i=diff k) : matching π (pos k)=1 := by
    change matching π ((pos k).1,(pos k).2)=1
    rw [entry,ite_eq_left]
    change (pos k).2+diff i=(pos k).1
    rw [hk]; dsimp [diff]; abel
  exact ⟨π,i,j,ne,atCell i rfl,atCell j eq⟩

theorem cap_lt_275 (cap N : ℕ) (c : Fin 3) (ws : List Window) (row : Slot → Entry v)
    (e : Fin v → Cell 6 →₀ ℕ) (q : Fin v → ℚ)
    (eq : aeval (fun j => monomial (e j) (q j)) (BoxCoefficientTickets.polynomial cap (3*(N+1)) c ws row)=
      Statement.perm ℚ 6) : cap<275 := by
  have depth := (cap_bound cap N c ws row e q eq).1
  obtain rfl : N=5 := by omega
  obtain ⟨f,pick,_⟩ := matching_records cap c ws row e q eq
  obtain ⟨π,i,j,ne,hi,hj⟩ := cyclic_pair f
  obtain ⟨a,ha,hm⟩ := pick π
  let ds : Fin 6 → Gate := Fin.cons (α:=fun _ => Gate) a.1 a.2
  have gs : List.ofFn ds=gatesOf a := by simp [ds,gatesOf,List.ofFn_succ]
  have find (k : Fin 8) (h : matching π (f (0,diagonal k))=1) :
      ∃ u, name (slot (ds u))=diagonal k := by
    have count : (labels (gatesOf a)).count (diagonal k)=1 := by
      rw [← occurrences f,← oneTable_gates,hm,h]
    have mem := List.count_pos_iff.mp (by omega : 0<(labels (gatesOf a)).count (diagonal k))
    rw [← gs] at mem
    obtain ⟨g,mg,hg⟩ := List.mem_map.mp mem
    obtain ⟨u,rfl⟩ := List.mem_ofFn.mp mg
    exact ⟨u,hg⟩
  obtain ⟨u,hu⟩ := find i hi
  obtain ⟨v,hv⟩ := find j hj
  have uv : u≠v := by
    rintro rfl
    exact ne (congrArg (fun s : Name => s.val.1) (hu.symm.trans hv))
  have pair : twoFlat (shadow (gatesOf a)) := by
    rw [← gs]; exact ⟨u,v,uv,level ds u i hu,level ds v j hv⟩
  exact (before_repeat cap c ws row e q eq a (by with_reducible exact ha)).trans_le (pair_bound _ pair c)

/-- After the diagonal obstruction only three interval counts at offset zero
    suffice to exclude the single-table projection for all positive depths. -/
theorem impossible_of_three (bounds : let xs := ReverseSlotIncidence.intervals 274 0
    ReverseSlotIncidence.overlaps 0 158 xs<120 ∧ ReverseSlotIncidence.overlaps 159 217 xs<120 ∧
    ReverseSlotIncidence.overlaps 218 274 xs<120)
    (cap N : ℕ) (c : Fin 3) (ws : List Window) (row : Slot → Entry v)
    (e : Fin v → Cell 6 →₀ ℕ) (q : Fin v → ℚ) :
    aeval (fun j => monomial (e j) (q j)) (BoxCoefficientTickets.polynomial cap (3*(N+1)) c ws row)≠
      Statement.perm ℚ 6 := by
  intro eq
  have limit := cap_lt_275 cap N c ws row e q eq
  have depth := (cap_bound cap N c ws row e q eq).1
  obtain rfl : N=5 := by omega
  have need := TernaryBoxPermanent.required cap c ws row e q eq
  rw [ReverseSlotIncidence.pool_offset cap c,← ReverseSlotIncidence.pool_card 274 cap 0 (by omega)] at need
  obtain ⟨h₀,h₁,h₂⟩ := bounds
  by_cases h : cap≤158
  · exact h₀.not_ge (need.trans (ReverseSlotIncidence.hits_le_overlaps (Nat.zero_le _) h _))
  by_cases j : cap≤217
  · exact h₁.not_ge (need.trans (ReverseSlotIncidence.hits_le_overlaps (by omega) j _))
  exact h₂.not_ge (need.trans (ReverseSlotIncidence.hits_le_overlaps (by omega) (by omega) _))

end D5.S3.Geometry.AngularReadouts.DiagonalGateBarrier
