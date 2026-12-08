/- GID: D5/S3/Geometry/AngularReadouts/FrameMatchingBudget
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/FrameMatchingBudget
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A fixed frame count bounds how many matching columns must be grouped in shared slot exponents. A rational monomial projection of a single table to the five by five permanent requires at least four frames. -/
import D5.S3.Geometry.AngularReadouts.BoundedSlotPermanent

namespace D5.S3.Geometry.AngularReadouts.FrameMatchingBudget
open BoundedSlotPermanent FreeSlotPolynomial IntervalSlotReader IntervalTape RunCoefficientWitness
open SaturatedSlotMultiplicity PermutationGeneratorCount SharedSlotPermanentBarrier MvPolynomial
open scoped Classical
set_option autoImplicit false
variable {n T v : ℕ} {I : Type} [Fintype I]

/-- Each matching of nonzero final coefficient has a retained source tape whose
    T entries sum exactly to its exponent. This also allows cancellation. -/
theorem represents (B T : ℕ) (c : Fin 3) (ws : List Window) (row : Slot → Entry v)
    (e : Fin v → Cell n →₀ ℕ) (q : Fin v → ℚ)
    (eq : aeval (fun j => monomial (e j) (q j)) (BoxCoefficientTickets.polynomial B (3*T) c ws row)=
      Statement.perm ℚ n) (π : Equiv.Perm (Fin n)) :
    ∃ f : Fin T → Name, matching π=∑ i, dest e (index (row (readName (f i))).2) := by
  classical
  have nz := matching_coeff π
  rw [←eq,frame_sum,map_sum,coeff_sum] at nz
  obtain ⟨a,_,term⟩ := Finset.exists_ne_zero_of_sum_ne_zero (ne_zero_of_eq_one nz)
  split at term
  · rw [map_prod] at term
    simp only [substituted_term,prod_terms,coeff_monomial] at term
    split at term
    · rename_i eqM
      exact ⟨fun i => name (slot (a i)),by simpa only [native] using eqM.symm⟩
    · contradiction
  · simp at term

/-- If a frame covers k columns of a permutation, it saves at most k-1
    frames relative to one frame per column. Count this saving only once
    for each distinct slot used in the matching. -/
theorem savings (g : I → Cell n →₀ ℕ)
    (represent : ∀ π : Equiv.Perm (Fin n), ∃ f : Fin T → I, matching π=∑ i, g (f i)) :
    n.factorial*(n-T) ≤ ∑ s, ((cols (g s)).card-1)*(Finset.univ.filter (fits (g s))).card := by
  classical
  let credit (π : Equiv.Perm (Fin n)) (s : I) := if fits (g s) π then (cols (g s)).card-1 else 0
  have per (π : Equiv.Perm (Fin n)) : n-T≤∑ s, credit π s := by
    obtain ⟨f,repr⟩ := represent π
    let used := Finset.univ.image f
    have equation (u : Cell n) : matching π u=∑ i, g (f i) u := by
      simpa using congrArg (fun m : Cell n →₀ ℕ => m u) repr
    have valid (s : I) (hs : s∈used) : fits (g s) π := by
      obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hs
      intro i j pos
      have bound := Finset.single_le_sum (f:=fun k => g (f k) (i,j)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)
      rw [←equation,entry] at bound
      by_contra diff
      simp [diff] at bound
      omega
    have cover : Finset.univ ⊆ used.biUnion (fun s => cols (g s)) := by
      intro j _
      have h := equation (π j,j)
      rw [entry,ite_eq_left rfl] at h
      obtain ⟨t,_,hit⟩ := Finset.exists_ne_zero_of_sum_ne_zero (ne_zero_of_eq_one h.symm)
      exact Finset.mem_biUnion.mpr ⟨f t,Finset.mem_image_of_mem _ (Finset.mem_univ _),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,_,Nat.pos_of_ne_zero hit⟩⟩
    have cells : n≤∑ s ∈ used, (cols (g s)).card := by
      simpa only [Finset.card_univ,Fintype.card_fin] using (Finset.card_le_card cover).trans Finset.card_biUnion_le
    have lim : used.card≤T := Finset.card_image_le.trans_eq (by simp)
    have localBound := Finset.sum_le_sum (s:=used) (f:=fun s => (cols (g s)).card)
      (g:=fun s => 1+credit π s) (fun s hs => by simp only [credit,ite_eq_left (valid s hs)]; omega)
    rw [Finset.sum_add_distrib] at localBound
    simp only [Finset.sum_const,smul_eq_mul,mul_one] at localBound
    have whole : (∑ s ∈ used, credit π s)≤∑ s, credit π s :=
      Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    omega
  have total := Finset.sum_le_sum (s:=Finset.univ) (fun π _ => per π)
  rw [Finset.sum_comm] at total
  have bank (s : I) : (∑ π, credit π s)=((cols (g s)).card-1)*(Finset.univ.filter (fits (g s))).card := by
    rw [Nat.mul_comm,← Finset.sum_const_nat (m := (cols (g s)).card-1)
      (s := Finset.univ.filter (fits (g s))) (f := fun _ => (cols (g s)).card-1) (by simp),Finset.sum_filter]
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id,bank] using total

/-- Column coverage and frame savings together consume at most 24 units
    per slot in dimension five. Four frames therefore require 35 distinct
    available slots; three would require at least 45. -/
theorem five_budget (g : I → Cell 5 →₀ ℕ)
    (represent : ∀ π : Equiv.Perm (Fin 5), ∃ f : Fin T → I, matching π=∑ i, g (f i)) :
    600+240*(5-T)≤24*Fintype.card I := by
  classical
  have generate : Generates g := by
    intro π
    obtain ⟨f,eq⟩ := represent π
    refine ⟨fun s => (Finset.univ.filter (fun i => f i=s)).card,fun u => ?_⟩
    have per := congrArg (fun m : Cell 5 →₀ ℕ => m u) eq
    simp only [Finsupp.finsetSum_apply] at per
    rw [per,← Finset.sum_fiberwise_of_maps_to' (s:=Finset.univ) (t:=Finset.univ) (g:=f)
      (fun _ _ => Finset.mem_univ _) (fun s => g s u)]
    simp
  let k := fun s => (cols (g s)).card
  let hits := fun s => (Finset.univ.filter (fits (g s))).card
  have coverageBound : 600≤∑ s, k s*hits s := coverage g generate
  have savingsBound : 120*(5-T)≤∑ s, (k s-1)*hits s := savings g represent
  have both := Nat.add_le_add coverageBound (Nat.mul_le_mul_left 2 savingsBound)
  rw [Finset.mul_sum,←Finset.sum_add_distrib] at both
  have cap (s : I) : k s*hits s+2*((k s-1)*hits s)≤24 := by
    have le : k s≤5 := (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
    have numeric : ∀ z : Fin 6, (z.val+2*(z.val-1))*(5-z.val).factorial≤24 := by decide
    rw [←Nat.mul_assoc,←Nat.add_mul]
    exact (Nat.mul_le_mul_left _ (completions (g s))).trans (numeric ⟨k s,by omega⟩)
  have endBound := both.trans (Finset.sum_le_sum (s:=Finset.univ) (fun s _ => cap s))
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id] at endBound
  omega

theorem four_frames (B T : ℕ) (c : Fin 3) (ws : List Window) (row : Slot → Entry v)
    (e : Fin v → Cell 5 →₀ ℕ) (q : Fin v → ℚ)
    (eq : aeval (fun j => monomial (e j) (q j)) (BoxCoefficientTickets.polynomial B (3*T) c ws row)=
      Statement.perm ℚ 5) : 4≤T := by
  have bound := five_budget (fun s : Name => dest e (index (row (readName s)).2)) (represents B T c ws row e q eq)
  rw [names] at bound
  omega

theorem necessary_depth (B depth : ℕ) (c : Fin 3) (ws : List Window) (row : Slot → Entry v)
    (e : Fin v → Cell 5 →₀ ℕ) (q : Fin v → ℚ)
    (eq : aeval (fun j => monomial (e j) (q j)) (BoxCoefficientTickets.polynomial B depth c ws row)=
      Statement.perm ℚ 5) : ∃ T, depth=3*T ∧ 4≤T := by
  obtain ⟨N,rfl⟩ := parsed_frames (0 : Fin 5) B depth c ws row _ eq
  exact ⟨N+1,rfl,four_frames B _ c ws row e q eq⟩

end D5.S3.Geometry.AngularReadouts.FrameMatchingBudget
