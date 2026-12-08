/- GID: D5/S3/Geometry/AngularReadouts/PartnerSlotIncidence
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/PartnerSlotIncidence
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Every slot in a six by six single-table permanent projection has 25 distinct partners each sharing at least 24 different viable six-gate tapes. -/
import D5.S3.Geometry.AngularReadouts.DiagonalGateBarrier

namespace D5.S3.Geometry.AngularReadouts.PartnerSlotIncidence
open BlueprintRayAddress IntervalTape IntervalSlotReader FreeSlotPolynomial SlotCompletion
open BoundedSlotPermanent TernaryBoxPermanent SlotBoxIncidence SaturatedWindowObstruction
open SaturatedSlotMultiplicity SharedSlotPermanentBarrier RunCoefficientWitness TernaryWindowWitness MvPolynomial
set_option autoImplicit false
variable {v : ℕ}
attribute [local irreducible] kept records gatesFor

/-- A record's half-open interval of viable caps intersects [0,274]. -/
def viable (a : WordIndex 5) : Prop :=
  let gs := gatesOf a
  (labels gs).Nodup ∧ cost 0 gs≤274 ∧ cost 0 gs<cost 0 (List.ofFn (gatesFor (shadow gs)))

instance (a : WordIndex 5) : Decidable (viable a) := by unfold viable; infer_instance

attribute [local irreducible] viable

def pairPool (s t : Name) : Finset (WordIndex 5) :=
  Finset.univ.filter fun a => viable a ∧ s∈labels (gatesOf a) ∧ t∈labels (gatesOf a)

def partners (s : Name) : Finset Name :=
  Finset.univ.filter fun t => t≠s ∧ 24≤(pairPool s t).card

private theorem pair_mem {a : WordIndex 5} {s t : Name} (ok : viable a)
    (hs : s∈labels (gatesOf a)) (ht : t∈labels (gatesOf a)) : a∈pairPool s t := by
  simp only [pairPool,Finset.mem_filter,Finset.mem_univ,true_and]
  exact ⟨ok,hs,ht⟩

attribute [local irreducible] pairPool

private def align (x y : Fin 6) : Equiv.Perm (Fin 6) :=
  let base := Equiv.swap 0 x
  base.trans (Equiv.swap (base 1) y)

private theorem align_ok : ∀ x y : Fin 6, x≠y → align x y 0=x ∧ align x y 1=y := by decide

private def fixed (σ : Equiv.Perm (Fin 4)) : Equiv.Perm (Fin 6) :=
  Equiv.Perm.decomposeFin.symm (0,Equiv.Perm.decomposeFin.symm (0,σ))

private theorem fixed_injective : Function.Injective fixed := by
  intro σ τ h
  have eq := Equiv.Perm.decomposeFin.symm.injective h
  exact congrArg Prod.snd (Equiv.Perm.decomposeFin.symm.injective (congrArg Prod.snd eq))

private theorem permutations (u z : Cell 6) (hx : z.1≠u.1) (hy : z.2≠u.2) :
    ∃ k : Equiv.Perm (Fin 4) ↪ Equiv.Perm (Fin 6), ∀ σ,
      matching (k σ) u=1 ∧ matching (k σ) z=1 := by
  let r := align u.1 z.1
  let c := align u.2 z.2
  obtain ⟨r₀,r₁⟩ := align_ok _ _ (Ne.symm hx)
  obtain ⟨c₀,c₁⟩ := align_ok _ _ (Ne.symm hy)
  let k := fun σ => c.symm.trans ((fixed σ).trans r)
  have inj : Function.Injective k := by
    intro σ τ h
    apply fixed_injective
    apply Equiv.ext
    intro i
    have h' := DFunLike.congr_fun h (c i)
    exact r.injective (by simpa only [k,Equiv.trans_apply,Equiv.symm_apply_apply] using h')
  refine ⟨⟨k,inj⟩,fun σ => ?_⟩
  change matching (k σ) (u.1,u.2)=1 ∧ matching (k σ) (z.1,z.2)=1
  rw [entry,entry]
  have atZero : fixed σ 0=0 := by simp [fixed]
  have atOne : fixed σ 1=1 := by simp [fixed]
  have p₀ : k σ u.2=u.1 := by
    change r (fixed σ (c.symm u.2))=_
    rw [show c.symm u.2=0 from c.symm_apply_eq.mpr c₀.symm,atZero]; exact r₀
  have p₁ : k σ z.2=z.1 := by
    change r (fixed σ (c.symm z.2))=_
    rw [show c.symm z.2=1 from c.symm_apply_eq.mpr c₁.symm,atOne]; exact r₁
  simp [p₀,p₁]

/-- Every off-row and off-column partner is counted for a single labeling
    of all matrix cells. Distinct permutations need distinct gate tapes. -/
theorem required (cap N : ℕ) (c : Fin 3) (ws : List Window) (row : Slot → Entry v)
    (e : Fin v → Cell 6 →₀ ℕ) (q : Fin v → ℚ)
    (eq : aeval (fun j => monomial (e j) (q j)) (BoxCoefficientTickets.polynomial cap (3*(N+1)) c ws row)=
      Statement.perm ℚ 6) (s : Name) : 25≤(partners s).card := by
  classical
  have bound := DiagonalGateBarrier.cap_lt_275 cap N c ws row e q eq
  have depth := (cap_bound cap N c ws row e q eq).1
  obtain rfl : N=5 := by omega
  obtain ⟨f,pick,clean⟩ := matching_records cap c ws row e q eq
  choose a inside histEq using pick
  let u := f (0,s)
  let far := fun u : Cell 6 => Finset.univ.filter (fun z : Cell 6 => z.1≠u.1 ∧ z.2≠u.2)
  have size : ∀ w : Cell 6, (far w).card=25 := by decide
  have ainj : Function.Injective a := by
    intro π σ same
    exact matching_injective ((histEq π).symm.trans (same ▸ histEq σ))
  have mem (π : Equiv.Perm (Fin 6)) (j : Name) (h : matching π (f (0,j))=1) :
      j∈labels (gatesOf (a π)) := by
    have cnt : (labels (gatesOf (a π))).count j=1 := by rw [← occurrences f,← oneTable_gates,histEq,h]
    exact List.count_pos_iff.mp (by omega)
  have live (π : Equiv.Perm (Fin 6)) : viable (a π) := by
    let gs := gatesOf (a π)
    have uniform (xs : List Gate) : cost c xs=cost 0 xs := GateOffsetRotation.max_eq xs c
    have inBox := (kept_iff (cap:=cap) (N:=5) (c:=c) (ws:=ws) (a:=a π)).mp (by with_reducible exact inside π)
    have lo : cost c gs≤cap := (max_le_iff.mpr ⟨inBox.2.1,max_le_iff.mpr inBox.2.2⟩)
    have hi := before_repeat cap c ws row e q eq (a π) (by with_reducible exact inside π)
    rw [uniform] at hi lo
    unfold viable
    exact ⟨clean _ (by with_reducible exact inside π),lo.trans (Nat.le_of_lt_succ bound),lo.trans_lt hi⟩
  let lab := fun z : Cell 6 => (f.symm z).2
  have recover (z : Cell 6) : f (0,lab z)=z := by
    have fst : (0 : Fin 1)=(f.symm z).1 := Subsingleton.elim _ _
    simpa only [lab,fst,Prod.mk.eta] using f.apply_symm_apply z
  have into (z : Cell 6) (hz : z∈far u) : lab z∈partners s := by
    obtain ⟨hx,hy⟩ := (Finset.mem_filter.mp hz).2
    obtain ⟨k,ok⟩ := permutations u z hx hy
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_,?_⟩
    · intro h
      have same : z=u := (recover z).symm.trans (by rw [h])
      exact hx (congrArg Prod.fst same)
    · have mapped (σ : Equiv.Perm (Fin 4)) (_ : σ∈Finset.univ) : a (k σ)∈pairPool s (lab z) := by
        exact pair_mem (live _) (mem _ _ (ok σ).1) (mem _ _ (by rw [recover]; exact (ok σ).2))
      have h := Finset.card_le_card_of_injOn (s:=Finset.univ) (t:=pairPool s (lab z)) (a ∘ k) mapped (ainj.comp k.injective).injOn
      simpa [Fintype.card_perm,Nat.factorial] using h
  rw [← size u]
  apply Finset.card_le_card_of_injOn lab into
  intro z _ y _ same
  rw [← recover z,← recover y,same]

end D5.S3.Geometry.AngularReadouts.PartnerSlotIncidence
