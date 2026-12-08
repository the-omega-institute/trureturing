/- GID: D5/S3/Geometry/AngularReadouts/SingleFrameImages
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/SingleFrameImages
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A single unfiltered frame in the 24 cube realizes any prescribed sum of 36 rational monomials, including every generic permanent through order four. -/
import D5.S3.Geometry.AngularReadouts.BoundedSlotPermanent

namespace D5.S3.Geometry.AngularReadouts.SingleFrameImages
open IntervalSlotReader RunCoefficientWitness FreeSlotPolynomial MvPolynomial
open BoundedSlotPermanent SharedSlotPermanentBarrier
set_option autoImplicit false

private noncomputable def label := Fintype.equivFin Name
private abbrev V := Fintype.card Name
noncomputable def row (s : Slot) : Entry V := (1,fun j => if label (name s)=j then 1 else 0)
private def hits (s : Name) := (Finset.univ.filter (fun g : Gate => name (slot g)=s)).card
private theorem positive : ∀ s : Name, 0<hits s := by decide +kernel

/-- Assign an arbitrary rational monomial to each slot. Dividing by the
    number of ordered gates at that slot cancels its native multiplicity. -/
theorem realizes {τ : Type} (c : Fin 3) (e : Name → τ →₀ ℕ) (q : Name → ℚ) :
    ∃ (exp : Fin V → τ →₀ ℕ) (coef : Fin V → ℚ),
      aeval (fun j => monomial (exp j) (coef j)) (BoxCoefficientTickets.polynomial 24 3 c [] row)=
        ∑ s, monomial (e s) (q s) := by
  classical
  let value (s : Name) := monomial (e s) (q s/(hits s : ℚ))
  refine ⟨fun j => e (label.symm j),fun j => q (label.symm j)/(hits (label.symm j) : ℚ),?_⟩
  rw [one_frame,map_sum]
  have key (s : Slot) : index (row s).2=Finsupp.single (label (name s)) 1 := by
    ext j
    simp [index,row,Finsupp.single_apply]
  change (∑ g : Gate, aeval (fun j => value (label.symm j)) (monomial (index (row (slot g)).2) 1))=_
  have var (j : Fin V) : monomial (Finsupp.single j 1) (1 : ℚ)=X j := rfl
  simp only [key,var,aeval_X,Equiv.symm_apply_apply]
  rw [← Finset.sum_fiberwise_of_maps_to' (s:=Finset.univ) (t:=Finset.univ) (g:=fun g : Gate => name (slot g))
    (fun _ _ => Finset.mem_univ _) value]
  apply Finset.sum_congr rfl
  intro s _
  change (∑ _g ∈ Finset.univ.filter (fun g : Gate => name (slot g)=s),value s)=_
  rw [Finset.sum_const,show (Finset.univ.filter (fun g : Gate => name (slot g)=s)).card=hits s by rfl]
  simp only [value,smul_monomial,nsmul_eq_mul]
  have nz : (hits s : ℚ)≠0 := by exact_mod_cast (positive s).ne'
  congr 1
  field_simp

theorem permanent (n : ℕ) (small : n≤4) (c : Fin 3) :
    ∃ (e : Fin V → (Fin n × Fin n) →₀ ℕ) (q : Fin V → ℚ),
      aeval (fun j => monomial (e j) (q j)) (BoxCoefficientTickets.polynomial 24 3 c [] row)=
        Statement.perm ℚ n := by
  classical
  have bound : Fintype.card (Equiv.Perm (Fin n))≤Fintype.card Name := by
    rw [Fintype.card_perm,Fintype.card_fin,names]
    exact (Nat.factorial_le small).trans (by decide)
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le bound
  let mark := Finset.univ.map f
  let exp := Function.extend f matching (fun _ => 0)
  let q (s : Name) : ℚ := if s∈mark then 1 else 0
  obtain ⟨vars,coef,eq⟩ := realizes c exp q
  refine ⟨vars,coef,eq.trans ?_⟩
  rw [permanent_sum,← Finset.sum_subset (Finset.subset_univ mark)
    (f:=fun s => monomial (exp s) (q s)) (fun s _ hs => by simp [q,hs]),Finset.sum_map]
  apply Finset.sum_congr rfl
  intro π _
  simp [exp,f.injective.extend_apply,q,mark]

end D5.S3.Geometry.AngularReadouts.SingleFrameImages
