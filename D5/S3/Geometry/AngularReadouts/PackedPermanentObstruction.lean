/- GID: D5/S3/Geometry/AngularReadouts/PackedPermanentObstruction
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/PackedPermanentObstruction
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A complete native box cannot produce the order-five permanent from the standard 35 exponent labels and one additional arbitrary monomial, even with signed rational coefficients. -/
import D5.S3.Geometry.AngularReadouts.FullBoxGradient
import D5.S3.Geometry.AngularReadouts.FourFramePacking

namespace D5.S3.Geometry.AngularReadouts.PackedPermanentObstruction
open FullBoxGradient FourFramePacking SharedSlotPermanentBarrier SaturatedSlotMultiplicity
open MvPolynomial IntervalTape IntervalSlotReader FreeSlotPolynomial FullBoxResidues
set_option autoImplicit false
open scoped Classical

private noncomputable def eraseCell (z : Cell 5) : Poly 5 →ₐ[ℚ] Poly 5 :=
  aeval (fun u => if u=z then 0 else X u)

private theorem erase_term (z : Cell 5) (e : Cell 5 →₀ ℕ) (b : ℚ) :
    eraseCell z (monomial e b) = if e z=0 then monomial e b else 0 := by
  classical
  rw [eraseCell,aeval_monomial,algebraMap_eq]
  by_cases none : e z=0
  · rw [ite_eq_left none,monomial_eq]
    congr 1
    unfold Finsupp.prod
    apply Finset.prod_congr rfl
    intro i hi
    have ne : i≠z := by rintro rfl; exact Finsupp.mem_support_iff.mp hi none
    simp [ne]
  · rw [ite_eq_right none,Finsupp.prod,Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr none)]
    · simp
    · simp [zero_pow none]

private def allowed (z : Cell 5) := Finset.univ.filter (fun π : Equiv.Perm (Fin 5) => π z.2≠z.1)

private theorem erase_permanent (z : Cell 5) : eraseCell z (Statement.perm ℚ 5)=partialSum (allowed z) := by
  rw [permanent_sum,map_sum,partialSum,allowed,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro π _
  rw [erase_term,show matching π z=(if π z.2=z.1 then 1 else 0) from entry ..]
  by_cases hit : π z.2=z.1 <;> simp [hit]

private abbrev Remaining (z : Cell 5) := {u : Cell 5 // 2≤u.2.val ∧ u≠z}

private theorem cover (z : Cell 5) (u : Remaining z) :
    ∃ π∈allowed z, π u.val.2=u.val.1 := by
  let π := Equiv.swap u.val.2 u.val.1
  have hit : π u.val.2=u.val.1 := Equiv.swap_apply_left ..
  by_cases avoid : π z.2=z.1
  · have cols : z.2≠u.val.2 := by
      intro eq
      exact u.property.2 (Prod.ext (hit.symm.trans ((congrArg π eq.symm).trans avoid)) eq.symm)
    have third : ∀ x y : Fin 5, ∃ k : Fin 5, k≠x ∧ k≠y := by decide
    obtain ⟨k,kz,ku⟩ := third z.2 u.val.2
    refine ⟨(Equiv.swap z.2 k).trans π,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,?_⟩
    · simpa only [Equiv.trans_apply,Equiv.swap_apply_left,←avoid] using π.injective.ne kz
    · simpa only [Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne cols.symm ku.symm] using hit
  · exact ⟨π,Finset.mem_filter.mpr ⟨Finset.mem_univ _,avoid⟩,hit⟩

private theorem label_derivative (z : Cell 5) (u : Remaining z) (l : Label) (b : ℚ) :
    ∃ a : ℚ, pderiv u.val (monomial (exponent l) b)=C a := by
  classical
  cases l with
  | inl p =>
    have col := u.property.1
    have ne (i : Fin 5) (j : Fin 5) (h : j.val<2) : (i,j)≠u.val := by
      intro eq
      have same := congrArg (fun v : Cell 5 => v.2.val) eq
      change j.val=u.val.2.val at same
      omega
    refine ⟨0,?_⟩
    simp [pderiv_monomial,exponent,ne _ 0 (by decide),ne _ 1 (by decide)]
  | inr s =>
    let v : Cell 5 := (s.2,⟨s.1.val+2,by have := s.1.isLt; omega⟩)
    change ∃ a : ℚ, pderiv u.val (monomial (Finsupp.single v 1) b)=C a
    by_cases eq : v=u.val
    · rw [eq]; exact ⟨b,by simp⟩
    · exact ⟨0,by simp [pderiv_monomial,eq]⟩

theorem specialize_filtered (T : ℕ) (ws : List Window) (weights : Name → Poly 5)
    (keep : (Fin T → Gate) → Prop) (extra : Cell 5 →₀ ℕ)
    (table : ∀ s, ∃ (e : Cell 5 →₀ ℕ) (b : ℚ), weights s=monomial e b ∧
      (e=extra ∨ ∃ l : Label, e=exponent l))
    (equality : (∑ gs : Fin T → Gate, if keep gs ∧ SlotCompletion.tests (List.ofFn gs) ws then
      ∏ j, weights (name (slot (gs j))) else 0)=Statement.perm ℚ 5) :
    ∃ (I : Type) (_ : Fintype I) (cell : I ↪ Cell 5), 13<Fintype.card I ∧
      ∃ (w : Name → Poly 5) (target : Poly 5), LinearIndependent ℚ (fun i => pderiv (cell i) target) ∧
      (∀ i s, ∃ a : ℚ, pderiv (cell i) (w s)=C a) ∧
      (∑ gs : Fin T → Gate, if keep gs ∧ SlotCompletion.tests (List.ofFn gs) ws then
        ∏ j, w (name (slot (gs j))) else 0)=target := by
  classical
  obtain ⟨z,hz⟩ : ∃ z : Cell 5, extra=0 ∨ extra z≠0 := by
    by_cases h : extra=0
    · exact ⟨(0,0),Or.inl h⟩
    · obtain ⟨z,hz⟩ := Finsupp.support_nonempty_iff.mpr h
      exact ⟨z,Or.inr (Finsupp.mem_support_iff.mp hz)⟩
  let cell : Remaining z ↪ Cell 5 := Function.Embedding.subtype _
  have size : ∀ z : Cell 5, 13<Fintype.card (Remaining z) := by decide
  have indep := partial_independent cell (allowed z) (cover z)
  refine ⟨Remaining z,inferInstance,cell,size z,fun s => eraseCell z (weights s),partialSum (allowed z),indep,?_,?_⟩
  · intro i s
    obtain ⟨e,b,row,hex⟩ := table s
    change ∃ a : ℚ, pderiv (cell i) (eraseCell z (weights s))=C a
    rw [row,erase_term]
    split
    · rcases hex with rfl|⟨l,rfl⟩
      · rcases hz with rfl|nz
        · exact ⟨0,by simp [←C_apply]⟩
        · contradiction
      · exact label_derivative z i l b
    · exact ⟨0,by simp⟩
  · rw [←erase_permanent,←equality,map_sum]
    apply Finset.sum_congr rfl
    intro gs _
    split <;> simp

/-- The exponent of the spare slot can use any of the 25 variables with
    arbitrary powers. Slots may be reused and all scalars may have either sign. -/
theorem excludes_filtered (T : ℕ) (ws : List Window) (weights : Name → Poly 5) (extra : Cell 5 →₀ ℕ)
    (keep : (Fin T → Gate) → Prop) (K : Finset Name) (small : K.card≤8)
    (outside : ∀ gs, ¬keep gs → ∀ j, name (slot (gs j))∈K)
    (table : ∀ s, ∃ (e : Cell 5 →₀ ℕ) (b : ℚ), weights s=monomial e b ∧
      (e=extra ∨ ∃ l : Label, e=exponent l)) :
    (∑ gs : Fin T → Gate, if keep gs ∧ SlotCompletion.tests (List.ofFn gs) ws then
      ∏ j, weights (name (slot (gs j))) else 0)≠Statement.perm ℚ 5 := by
  classical
  intro eq
  obtain ⟨I,inst,cell,large,w,target,indep,linear,same⟩ := specialize_filtered T ws weights keep extra table eq
  exact truncated cell K (by omega) target indep T ws w keep outside linear same

theorem excludes (T : ℕ) (ws : List Window) (weights : Name → Poly 5) (extra : Cell 5 →₀ ℕ)
    (table : ∀ s, ∃ (e : Cell 5 →₀ ℕ) (b : ℚ), weights s=monomial e b ∧
      (e=extra ∨ ∃ l : Label, e=exponent l)) :
    (∑ gs : Fin T → Gate, if SlotCompletion.tests (List.ofFn gs) ws then
      ∏ j, weights (name (slot (gs j))) else 0)≠Statement.perm ℚ 5 := by
  classical
  simpa only [true_and] using excludes_filtered T ws weights extra (fun _ => True) ∅ (by decide)
    (fun _ h => (h trivial).elim) table

open PrimitiveGateReduction BlueprintRayAddress RunCoefficientWitness in
theorem native_cut {v : ℕ} (B T : ℕ) (c : Fin 3) (ws : List Window) (row : Slot → Entry v)
    (f : Fin v → Poly 5) (extra : Cell 5 →₀ ℕ)
    (K : Finset Name) (small : K.card≤8)
    (outside : ∀ gs : Fin T → Gate, ¬address c (List.ofFn gs)≤((B,B,B) : Ray) →
      ∀ j, name (slot (gs j))∈K)
    (table : ∀ s : Name, ∃ (e : Cell 5 →₀ ℕ) (b : ℚ),
      aeval f (monomial (index (row (readName s)).2) ((row (readName s)).1 : ℚ))=monomial e b ∧
      (e=extra ∨ ∃ l : Label, e=exponent l)) :
    aeval f (BoxCoefficientTickets.polynomial B (3*T) c ws row)≠Statement.perm ℚ 5 := by
  classical
  rw [BoundedSlotPermanent.frame_sum,map_sum]
  apply ne_of_eq_of_ne _ (excludes_filtered T ws _ extra _ K small outside table)
  apply Finset.sum_congr rfl
  intro gs _
  simp only [native]
  split <;> simp

open PrimitiveGateReduction BlueprintRayAddress RunCoefficientWitness in
theorem native_box {v : ℕ} (B T : ℕ) (c : Fin 3) (ws : List Window) (row : Slot → Entry v)
    (f : Fin v → Poly 5) (extra : Cell 5 →₀ ℕ)
    (fit : ∀ gs : Fin T → Gate, address c (List.ofFn gs)≤((B,B,B) : Ray))
    (table : ∀ s : Name, ∃ (e : Cell 5 →₀ ℕ) (b : ℚ),
      aeval f (monomial (index (row (readName s)).2) ((row (readName s)).1 : ℚ))=monomial e b ∧
      (e=extra ∨ ∃ l : Label, e=exponent l)) :
    aeval f (BoxCoefficientTickets.polynomial B (3*T) c ws row)≠Statement.perm ℚ 5 := by
  exact native_cut B T c ws row f extra ∅ (by decide) (fun gs h => (h (fit gs)).elim) table

end D5.S3.Geometry.AngularReadouts.PackedPermanentObstruction
