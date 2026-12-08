/- GID: D5/S3/Geometry/AngularReadouts/SerialGateCircuitClasses
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/SerialGateCircuitClasses
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Both serialized board families satisfy the imported rational circuit lower bound and have polynomial-size Boolean-sum witnesses in the same circuit model. -/
import D5.S3.Geometry.AngularReadouts.GuardedGateProjection
import D5.S3.Geometry.AngularReadouts.FreeSlotBooleanWitness
import D5.S3.Geometry.AngularReadouts.SlotCircuitVNP
import D5.S3.Combinatorics.AlgebraicComplexity.Matching.Projection

namespace D5.S3.Geometry.AngularReadouts.SerialGateCircuitClasses
open NativeGatePermanent ThreeLiteralPositiveRook SerialNativeReduction FreeSlotBooleanWitness
open FreeSlotPrefixSum FreeSlotPolynomial IntervalSlotReader IntervalTape MvPolynomial
set_option autoImplicit false

inductive Readout | ordered | visible
abbrev T (k : ℕ) := Frames (Vars k) (Count k)
abbrev board (k : ℕ) := checks (Vars k+Count k+9) (Count k*6+9)
def frames : Readout → ℕ → ℕ
  | .ordered,k => T k
  | .visible,k => 3*T k
def windows : Readout → ℕ → List Window
  | .ordered,k => board k
  | .visible,k => SlotVisibleFrame.compile (T k) (board k)
noncomputable def poly (r : Readout) (k : ℕ) : MvPolynomial (Fin (frames r k) × Name) ℚ :=
  match r with
  | .ordered => NativeGatePermanent.polynomial (T k) (board k)
  | .visible => unrestricted (3*T k) (windows .visible k)
noncomputable def family (r : Readout) : Statement.Family ℚ where
  vars k := Fin (frames r k) × Name
  poly := poly r

private theorem transfer_size {V : Type} {k s : ℕ} {p : MvPolynomial V ℚ}
    (σ : V → MvPolynomial (Fin k × Fin k) ℚ) (q : ℚ)
    (h : ∀ i, σ i=0 ∨ σ i=1 ∨ σ i=C q ∨ ∃ ij, σ i=X ij)
    (eq : aeval σ p = Statement.perm ℚ k) (c : Statement.Computes p s) :
    Statement.Computes (Statement.perm ℚ k) s := by
  classical
  have choices (i : V) : ∃ a : (Fin k × Fin k) ⊕ ℚ, OmegaMatching.leaf a=σ i := by
    rcases h i with z|u|v|⟨j,hj⟩
    · exact ⟨.inr 0,by simp [OmegaMatching.leaf,z]⟩
    · exact ⟨.inr 1,by simp [OmegaMatching.leaf,u]⟩
    · exact ⟨.inr q,v.symm⟩
    · exact ⟨.inl j,hj.symm⟩
  choose ρ hρ using choices
  have proj := OmegaMatching.computes_project ρ c
  rwa [show OmegaMatching.leaf ∘ ρ = σ from funext hρ,← aeval_eq_bind₁,eq] at proj

theorem lower_bound : ∃ k₀, ∀ k ≥ k₀, ∀ r s, Statement.Computes ((family r).poly k) s →
    Statement.Beyond (1 / 1600^2) k s := by
  obtain ⟨k₀,h⟩ := OmegaMatching.rationalPermanentFixed
  refine ⟨k₀,?_⟩
  intro k hk r s c
  apply h k hk
  cases r with
  | ordered =>
    obtain ⟨allowed,eq⟩ := generic_projection k
    exact transfer_size _ _ allowed eq c
  | visible =>
    obtain ⟨allowed,eq⟩ := GuardedGateProjection.visible_permanent k
    exact transfer_size _ _ allowed eq c

theorem not_vp (r : Readout) : family r ∉ Statement.VP ℚ := by
  rintro ⟨d,hd⟩
  obtain ⟨k₀,h⟩ := lower_bound
  obtain ⟨k,hk,small⟩ := Paper.exists_beyond_poly (c := (1:ℝ)/1600^2) (by norm_num) k₀ d
  exact small (h k hk r _ (hd k).2.2)

private theorem sum_readout (r : Readout) (k : ℕ) :
    (family r).poly k = ∑ b : Bits (frames r k) → Bool,
      (verifier (frames r k) (windows r k)).eval C (inputs b) := by
  cases r with
  | visible => exact boolean_sum _ _
  | ordered =>
    change NativeGatePermanent.polynomial (T k) (board k) = _
    rw [← path_sum,transfer,NativeGatePermanent.polynomial]
    apply Finset.sum_congr rfl
    intro a _
    split <;> split <;> first | rfl | contradiction

private noncomputable def relabel (n : ℕ) :=
  Sum.map (id : Fin n × Name → _) (Fintype.equivFin (Bits n))
private noncomputable def witness (r : Readout) (k : ℕ) :=
  (verifier (frames r k) (windows r k)).eval (C (R:=ℚ)) (X ∘ relabel (frames r k))

private theorem sum_fin (r : Readout) (k : ℕ) :
    (family r).poly k = ∑ e : Fin (Fintype.card (Bits (frames r k))) → Bool,
      aeval (Sum.elim X (fun i => if e i then 1 else 0)) (witness r k) := by
  rw [sum_readout]
  let q := Fintype.equivFin (Bits (frames r k))
  apply Fintype.sum_equiv (q.arrowCongr (Equiv.refl Bool))
  intro b
  rw [witness,SlotCircuitVNP.formula_subst]
  apply congrArg ((verifier _ _).eval C)
  funext u
  cases u with
  | inl => rfl
  | inr i =>
    change (if b i then _ else _) = (if b (q.symm (q i)) then _ else _)
    rw [q.symm_apply_apply]

private theorem length (r : Readout) (k : ℕ) : (windows r k).length=frames r k+1 := by
  have h : (board k).length=T k+1 := SerialEdgeWindows.length _ _
  cases r with
  | ordered => exact h
  | visible => simp only [windows,frames,SlotVisibleFrame.window_count,h]; omega

private theorem board_size (r : Readout) (k : ℕ) :
    80000*(frames r k+1) ≤ 10^12*(k+1)^6 := by
  cases r <;> simp only [frames,T,Frames,Vars,Count,Cuts,ThreeLiteralRookClauses.Area,
    ThreeLiteralRookClauses.Clauses,ThreeLiteralRookClauses.Half] <;> ring_nf <;> gcongr <;> norm_num

private theorem absorb (k : ℕ) : 10^12*(k+1)^6 ≤ k^(10^15)+10^15 := by
  by_cases small : k≤1
  · have h := Nat.pow_le_pow_left (show k+1≤2 by omega) 6
    omega
  · have h := Nat.pow_le_pow_left (show k+1≤2*k by omega) 6
    rw [mul_pow] at h
    have hk := Nat.pow_le_pow_left (show 2≤k by omega) 48
    have factor : 10^12*2^6 ≤ k^48 := by omega
    have cover := Nat.mul_le_mul_right (k^6) factor
    rw [← pow_add] at cover
    have high := Nat.pow_le_pow_right (n:=k) (show 0<k by omega) (show 48+6≤10^15 by decide)
    exact (Nat.mul_le_mul_left _ h).trans (by
      rw [← Nat.mul_assoc]
      exact (cover.trans high).trans (Nat.le_add_right ..))

theorem member (r : Readout) : family r ∈ Statement.VNP ℚ := by
  refine ⟨fun k => Fintype.card (Bits (frames r k)),witness r,⟨10^15,?_⟩,sum_fin r⟩
  intro k
  have limit := (board_size r k).trans (absorb k)
  have cost := FreeSlotBooleanWitness.cost (frames r k) (windows r k)
  rw [length] at cost
  have sz := SlotCircuitVNP.formula_size (verifier (frames r k) (windows r k)) (relabel (frames r k))
  refine ⟨?_,sz.2.trans (by omega),sz.1.mono (by omega)⟩
  change Fintype.card ((Fin (frames r k) × Name) ⊕ Fin (Fintype.card (Bits (frames r k)))) ≤ _
  simp only [Fintype.card_sum,Fintype.card_fin,Fintype.card_prod,FreeSlotPolynomial.names]
  omega

theorem classification (r : Readout) : family r ∈ Statement.VNP ℚ \ Statement.VP ℚ :=
  ⟨member r,not_vp r⟩

end D5.S3.Geometry.AngularReadouts.SerialGateCircuitClasses
