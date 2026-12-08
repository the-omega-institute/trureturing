/- GID: D5/S3/Geometry/AngularReadouts/SlotBoxIncidence
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/SlotBoxIncidence
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A six-cell matching needs six distinct native slot labels. Each of the 36 labels must occur on at least 120 distinct admissible primitive rays. -/
import D5.S3.Geometry.AngularReadouts.BoundedSlotPermanent

namespace D5.S3.Geometry.AngularReadouts.SlotBoxIncidence
open BlueprintRayAddress ProjectiveRayTerminal PrimitiveGateReduction IntervalBlueprintSlots
open IntervalSlotReader FreeSlotPolynomial IntervalTape MvPolynomial RunCoefficientWitness
open SharedSlotPermanentBarrier SlotPaletteProjection SaturatedSlotMultiplicity SaturatedWindowObstruction BoundedSlotPermanent
set_option autoImplicit false
variable {v : ℕ}

def labels (gs : List Gate) := gs.map (fun g => name (slot g))

/-- Use the same digit decoder and gate offset as the box polynomial. The test
    can ignore windows, so every matching it excludes is absent for any windows. -/
def readLabels (c : Fin 3) (p : Ray) : Option (List Name) :=
  ((primitiveRead 18 p).bind (unpack c)).map labels

private theorem read_address (c : Fin 3) (a : WordIndex 5) :
    readLabels c (address c (gatesOf a))=some (labels (gatesOf a)) := by
  let w := word (SortedRayRecords.blocksFor c (gatesOf a))
  have read : primitiveRead 18 (address c (gatesOf a))=some w := (primitive_iff ..).mpr
    ⟨by simp [w,SortedRayRecords.size,gatesOf],rfl⟩
  simp [readLabels,read,unpack,w,SortedRayRecords.parse_word,SortedRayRecords.gates_blocksFor]

private theorem occurrences (f : (Fin 1 × Name) ≃ Cell 6) (gs : List Gate) (s : Name) :
    hist f (gs.map (fun g => (0,g,1))) (f (0,s))=(labels gs).count s := by
  induction gs with
  | nil => simp [hist,labels]
  | cons g gs ih =>
    simp only [List.map_cons,hist,one_smul,Finsupp.add_apply,ih,List.count_cons,labels]
    by_cases h : name (slot g)=s
    · simp [h,Nat.add_comm]
    · simp [h,show (name (slot g)).val≠s.val from fun he => h (Subtype.ext he)]

private theorem nonempty_fiber {κ : Type} (pool : Finset κ) (runs : κ → Scheduled 1)
    (f : Fin 1 × Name → Cell 6) (m : Cell 6 →₀ ℕ) (h : 0<count pool runs f m) :
    ∃ a ∈ pool, hist f (runs a)=m := by
  simpa only [count,Finset.card_pos,Finset.Nonempty,Finset.mem_filter,exists_prop] using h

private theorem fits_box {cap N : ℕ} {c : Fin 3} {ws : List Window} {a : WordIndex N}
    (h : a∈kept cap N c ws) : address c (gatesOf a)≤((cap,cap,cap) : Ray) := (Finset.mem_filter.mp h).2

theorem kept_iff {cap N : ℕ} {c : Fin 3} {ws : List Window} {a : WordIndex N} :
    a∈kept cap N c ws ↔ SlotCompletion.tests (gatesOf a) ws ∧ address c (gatesOf a)≤((cap,cap,cap) : Ray) := by
  classical
  unfold kept
  rw [Finset.mem_filter]
  unfold records
  rw [Finset.mem_filter]
  simp only [Finset.mem_univ,true_and,gatesOf]

private theorem nodup_from_matching {N : ℕ} (f : (Fin 1 × Name) ≃ Cell 6) (a : WordIndex N)
    (h : ∃ π, hist f (oneTable a)=matching π) : (labels (gatesOf a)).Nodup := by
  obtain ⟨π,hπ⟩ := h
  apply List.nodup_iff_count_le_one.mpr
  intro s
  rw [← occurrences f,← oneTable_gates,hπ]
  obtain ⟨i,j⟩ := f (0,s)
  rw [entry]; split <;> decide

private theorem all_nodup {N : ℕ} (pool : Finset (WordIndex N)) (f : (Fin 1 × Name) ≃ Cell 6)
    (all : ∀ a ∈ pool, ∃ π, hist f (oneTable a)=matching π) :
    ∀ a ∈ pool, (labels (gatesOf a)).Nodup := fun a ha => nodup_from_matching f a (all a ha)

theorem matching_records (cap : ℕ) (c : Fin 3) (ws : List Window) (row : Slot → Entry v)
    (e : Fin v → Cell 6 →₀ ℕ) (q : Fin v → ℚ)
    (eq : aeval (fun j => monomial (e j) (q j)) (BoxCoefficientTickets.polynomial cap 18 c ws row)=
      Statement.perm ℚ 6) :
    ∃ f : (Fin 1 × Name) ≃ Cell 6,
      (∀ π, ∃ a ∈ kept cap 5 c ws, hist f (oneTable a)=matching π) ∧
      ∀ a ∈ kept cap 5 c ws, (labels (gatesOf a)).Nodup := by
  classical
  rw [show 18=3*(5+1) by decide,box_records] at eq
  obtain ⟨f,normal,all⟩ := saturated (fun _ : Fin 1 => row) e q (kept cap 5 c ws) oneTable
    (by decide) (by decide) eq
  have pick (π : Equiv.Perm (Fin 6)) : ∃ a ∈ kept cap 5 c ws, hist f (oneTable a)=matching π := by
    have norm := normal π
    have pos : 0<count (kept cap 5 c ws) oneTable f (matching π) := by
      by_contra! h
      simp [Nat.eq_zero_of_le_zero h] at norm
    exact nonempty_fiber _ _ _ _ pos
  exact ⟨f,pick,all_nodup _ f all⟩

/-- A single labeling of the 36 cells works for every permutation. Distinct
    permutations have distinct coordinate witnesses even after discarding windows. -/
theorem representatives (cap : ℕ) (c : Fin 3) (ws : List Window) (row : Slot → Entry v)
    (e : Fin v → Cell 6 →₀ ℕ) (q : Fin v → ℚ)
    (eq : aeval (fun j => monomial (e j) (q j)) (BoxCoefficientTickets.polynomial cap 18 c ws row)=
      Statement.perm ℚ 6) :
    ∃ f : (Fin 1 × Name) ≃ Cell 6, ∃ p : Equiv.Perm (Fin 6) ↪ Ray,
      ∀ π, p π≤(cap,cap,cap) ∧ ∃ ls, readLabels c (p π)=some ls ∧ ls.Nodup ∧
        ∀ s, ls.count s=matching π (f (0,s)) := by
  classical
  obtain ⟨f,pick,_⟩ := matching_records cap c ws row e q eq
  choose a inBox matchingEq using pick
  let p := fun π => address c (gatesOf (a π))
  let ls := fun π => labels (gatesOf (a π))
  have counts (π) (s) : (ls π).count s=matching π (f (0,s)) := by
    rw [← matchingEq,oneTable_gates,occurrences]
  have read (π) : readLabels c (p π)=some (ls π) := read_address c (a π)
  have inj : Function.Injective p := by
    intro π σ h
    have same : ls π=ls σ := Option.some.inj ((read π).symm.trans (h ▸ read σ))
    apply matching_injective
    ext u
    obtain ⟨⟨i,s⟩,rfl⟩ := f.surjective u
    obtain rfl : i=0 := Subsingleton.elim _ _
    rw [← counts,← counts,same]
  have boxed (π : Equiv.Perm (Fin 6)) : p π≤((cap,cap,cap) : Ray) := by
    apply fits_box (cap:=cap) (N:=5) (c:=c) (ws:=ws) (a:=a π)
    with_reducible exact inBox π
  refine ⟨f,⟨p,inj⟩,fun π => ⟨boxed π,ls π,read π,?_,counts π⟩⟩
  apply List.nodup_iff_count_le_one.mpr
  intro s
  rw [counts]
  obtain ⟨i,j⟩ := f (0,s)
  rw [entry]; split <;> decide

/-- Keep exactly the primitive reads with six different slots passing the extra test. -/
def eligible (c : Fin 3) (test : List Name → Bool) (p : Ray) :=
  (readLabels c p).any (fun ls => decide ls.Nodup && test ls)

def rays (cap : ℕ) (c : Fin 3) (test : List Name → Bool) :=
  (Finset.Iic ((cap,cap,cap) : Ray)).filter (fun p => eligible c test p)

theorem monotone (a b : ℕ) (le : a≤b) (c : Fin 3) (test : List Name → Bool) :
    rays a c test ⊆ rays b c test :=
  Finset.filter_subset_filter _ (Finset.Iic_subset_Iic.mpr ⟨le,le,le⟩)

private def through (u : Cell 6) (σ : Equiv.Perm (Fin 5)) : Equiv.Perm (Fin 6) :=
  (Equiv.swap u.2 0).trans (Equiv.Perm.decomposeFin.symm (u.1,σ))

private theorem through_injective (u : Cell 6) : Function.Injective (through u) := by
  intro a b eq
  have same : Equiv.Perm.decomposeFin.symm (u.1,a)=Equiv.Perm.decomposeFin.symm (u.1,b) := by
    apply Equiv.ext
    intro i
    obtain ⟨j,rfl⟩ := (Equiv.swap u.2 0).surjective i
    exact DFunLike.congr_fun eq j
  exact congrArg Prod.snd (Equiv.Perm.decomposeFin.symm.injective same)

/-- Any pool covering the accepted rays through one slot needs at least 120
    distinct elements, even after removing records that windows cannot isolate. -/
theorem required_pool (cap : ℕ) (c : Fin 3) (ws : List Window) (row : Slot → Entry v)
    (e : Fin v → Cell 6 →₀ ℕ) (q : Fin v → ℚ)
    (eq : aeval (fun j => monomial (e j) (q j)) (BoxCoefficientTickets.polynomial cap 18 c ws row)=
      Statement.perm ℚ 6) (s : Name) (pool : Finset Ray)
    (cover : ∀ a ∈ kept cap 5 c ws, s ∈ labels (gatesOf a) → address c (gatesOf a)∈pool) :
    120≤pool.card := by
  classical
  obtain ⟨f,pick,_⟩ := matching_records cap c ws row e q eq
  choose a inside matchEq using pick
  let p := fun π => address c (gatesOf (a π))
  have counts (π) (j : Name) : (labels (gatesOf (a π))).count j=matching π (f (0,j)) := by
    rw [← matchEq,oneTable_gates,occurrences]
  have inj : Function.Injective p := by
    intro π σ h
    have same := congrArg (readLabels c) h
    change readLabels c (address c (gatesOf (a π)))=readLabels c (address c (gatesOf (a σ))) at same
    rw [read_address,read_address,Option.some.injEq] at same
    apply matching_injective
    ext u
    obtain ⟨⟨i,j⟩,rfl⟩ := f.surjective u
    obtain rfl : i=0 := Subsingleton.elim _ _
    rw [← counts,← counts,same]
  let u := f (0,s)
  have mem (σ : Equiv.Perm (Fin 5)) : p (through u σ)∈pool := by
    apply cover (a (through u σ))
    · with_reducible exact inside _
    have hit := counts (through u σ) s
    change _=matching (through u σ) (u.1,u.2) at hit
    rw [entry,ite_eq_left (show through u σ u.2=u.1 by simp [through])] at hit
    exact List.count_pos_iff.mp (by rw [hit]; decide)
  have bound := Finset.card_le_card_of_injOn (p ∘ through u) (s:=Finset.univ) (t:=pool)
    (fun σ _ => mem σ) (inj.comp (through_injective u)).injOn
  simpa [Fintype.card_perm,Nat.factorial] using bound

theorem required (cap : ℕ) (c : Fin 3) (ws : List Window) (row : Slot → Entry v)
    (e : Fin v → Cell 6 →₀ ℕ) (q : Fin v → ℚ)
    (eq : aeval (fun j => monomial (e j) (q j)) (BoxCoefficientTickets.polynomial cap 18 c ws row)=
      Statement.perm ℚ 6) :
    720≤(rays cap c (fun _ => true)).card ∧ ∀ s : Name, 120≤(rays cap c (fun ls => ls.contains s)).card := by
  obtain ⟨f,p,witness⟩ := representatives cap c ws row e q eq
  have mem (π) (test : List Name → Bool) (pass : ∀ ls, readLabels c (p π)=some ls → test ls=true) :
      p π ∈ rays cap c test := by
    obtain ⟨box,ls,read,distinct,_⟩ := witness π
    exact Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr box,by simp [eligible,read,distinct,pass ls read]⟩
  constructor
  · have bound := Finset.card_le_card_of_injOn p
      (s:=Finset.univ) (t:=rays cap c (fun _ => true)) (fun π _ => mem π _ (by simp)) p.injective.injOn
    simpa [Fintype.card_perm,Nat.factorial] using bound
  · intro s
    let u := f (0,s)
    have bound := Finset.card_le_card_of_injOn (p ∘ through u) (s:=Finset.univ)
      (t:=rays cap c (fun ls => ls.contains s)) (fun σ _ => mem (through u σ) _ (by
        intro ls read
        obtain ⟨_,ls',read',_,counts⟩ := witness (through u σ)
        obtain rfl := Option.some.inj (read'.symm.trans read)
        have hit := counts s
        change ls'.count s=matching (through u σ) (u.1,u.2) at hit
        rw [entry,ite_eq_left (show through u σ u.2=u.1 by simp [through])] at hit
        exact List.contains_iff_mem.mpr (List.count_pos_iff.mp (by omega : 0<ls'.count s))))
      (p.injective.comp (through_injective u)).injOn
    simpa [Fintype.card_perm,Nat.factorial] using bound

/-- At cap eleven even accepting every successful primitive read provides
    only 682 addresses for the 720 required matching records. -/
theorem small_box (cap : ℕ) (c : Fin 3) (ws : List Window) (row : Slot → Entry v)
    (e : Fin v → Cell 6 →₀ ℕ) (q : Fin v → ℚ) (small : cap≤11) :
    aeval (fun j => monomial (e j) (q j)) (BoxCoefficientTickets.polynomial cap 18 c ws row)≠
      Statement.perm ℚ 6 := by
  intro eq
  let pool := (Finset.Iic ((11,11,11) : Ray)).filter (fun p => (primitiveRead 18 p).isSome)
  have size : pool.card=682 := by decide +kernel
  have cover : rays cap c (fun _ => true) ⊆ pool := by
    intro p hp
    obtain ⟨box,kept⟩ := Finset.mem_filter.mp ((monotone _ 11 small c _ hp))
    refine Finset.mem_filter.mpr ⟨box,?_⟩
    cases h : primitiveRead 18 p with
    | none => simp [eligible,readLabels,h] at kept
    | some w => rfl
  have lower := (required cap c ws row e q eq).1
  have upper := Finset.card_le_card cover
  omega

end D5.S3.Geometry.AngularReadouts.SlotBoxIncidence
