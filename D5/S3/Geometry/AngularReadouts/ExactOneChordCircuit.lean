/- GID: D5/S3/Geometry/AngularReadouts/ExactOneChordCircuit
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/ExactOneChordCircuit
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Chord strings index the full weighted matching coordinate. Logarithmic cycle rank on the used bipartite support places rationally weighted families in VP. -/
import D5.S3.Geometry.AngularReadouts.ExactOneChordDecoder
import D5.S3.Geometry.AngularReadouts.ExactOneComponentVP

namespace D5.S3.Geometry.AngularReadouts.ExactOneChordCircuit
open ExactOneMatchingChordCode ExactOneChordDecoder ExactOneMatchingSupport ExactOneMatchingWeights
open ExactOneMatchingEdges SignedMatchingIsolation Finset MvPolynomial
set_option autoImplicit false
variable {n : ℕ}

def summand {R : Type*} [CommSemiring R] (E : Edges n) (A : Matrix (Fin n) (Fin n) R)
    (b : Fin (rank E) → Bool) : R :=
  (decode E b).elim 0 (fun f => ∏ j, A (f j) j)

theorem expansion {R : Type*} [CommSemiring R] (E : Edges n) (A : Matrix (Fin n) (Fin n) R) :
    total E A=∑ b, summand E A b := by
  classical
  let := ExactOneMatchingWeights.supportedType E
  let emb : {p : Perm n // Supported E p} ↪ (Fin (rank E) → Bool) :=
    ⟨fun p => encode E p.val,injective E⟩
  rw [terms]
  calc
    _ = ∑ p, summand E A (emb p) := by
      apply sum_congr rfl
      intro p _
      have yes := (decode_iff E (emb p) p.val).mpr ⟨p.val,p.property,rfl,rfl⟩
      simp [summand,yes]
    _ = ∑ b ∈ univ.map emb, summand E A b := (sum_map ..).symm
    _ = _ := by
      apply sum_subset (subset_univ _)
      intro b _ outside
      cases h : decode E b with
      | none => simp [summand,h]
      | some f =>
        obtain ⟨p,ok,_,eq⟩ := (decode_iff E b f).mp h
        exact False.elim (outside (mem_map.mpr ⟨⟨p,ok⟩,mem_univ _,eq⟩))

theorem size {V : Type} (E : Edges n) (A : Matrix (Fin n) (Fin n) (MvPolynomial V ℚ))
    (s : ℕ) (input : ∀ i j, Nc.CSize (A i j) s 1) :
    Nc.CSize (total E A) (2^rank E*(n*(s+1)+2)+1) n := by
  rw [expansion]
  have term (b : Fin (rank E) → Bool) : Nc.CSize (summand E A b) (n*(s+1)+1) n := by
    cases h : decode E b with
    | none =>
      simpa [summand,h] using (Nc.CSize.const (X:=V) (0:ℚ)).mono (s':=n*(s+1)+1) (d':=n) (by omega) (by omega)
    | some f =>
      simpa [summand,h] using Nc.CSize.prod univ (fun j _ => input (f j) j)
  simpa [Fintype.card_fun,Nat.add_assoc] using Nc.CSize.sum univ (fun b _ => term b)

theorem polynomial_budget (n m c : ℕ) (small : m≤(n+1)^c) :
    m*(n*(3+1)+2)+1 ≤ n^(2*c+16*2^c+16)+(2*c+16*2^c+16) := by
  by_cases h : n<2
  · have tiny : m≤2^c := small.trans (Nat.pow_le_pow_left (by omega) c)
    have lim : m*(n*(3+1)+2) ≤ 2^c*6 := Nat.mul_le_mul tiny (by omega)
    omega
  · have big : 2≤n := by omega
    have sq : n+1≤n^2 := by nlinarith
    have poly : (n*4+2)+1≤n^5 := by
      have cube : 8≤n^3 := by nlinarith [Nat.pow_le_pow_left big 3]
      nlinarith [Nat.mul_le_mul_left (n^2) cube]
    have pos : 1≤(n+1)^c := Nat.one_le_pow c _ (by omega)
    calc
      _ ≤ (n+1)^c*(n*4+2)+1 := Nat.add_le_add_right (Nat.mul_le_mul_right _ small) 1
      _ ≤ (n+1)^c*(n*4+2+1) := by rw [Nat.mul_add ((n+1)^c) (n*4+2) 1,Nat.mul_one]; omega
      _ ≤ (n^2)^c*n^5 := Nat.mul_le_mul (Nat.pow_le_pow_left sq c) poly
      _ = n^(2*c+5) := by rw [←pow_mul,←pow_add]
      _ ≤ _ := (Nat.pow_le_pow_right (by omega) (show 2*c+5≤2*c+16*2^c+16 by omega)).trans (Nat.le_add_right _ _)

private theorem budget (n r c : ℕ) (bounded : r≤(n+1).log2*c) :
    2^r*(n*(3+1)+2)+1 ≤ n^(2*c+16*2^c+16)+(2*c+16*2^c+16) := by
  apply polynomial_budget
  calc
    2^r ≤ 2^((n+1).log2*c) := Nat.pow_le_pow_right (by decide) bounded
    _ = _ := pow_mul ..
    _ ≤ _ := Nat.pow_le_pow_left (Nat.log2_self_le (by omega)) c

/-- Only the cycle rank of the pruned graph matters; infeasible masks yield zero. -/
theorem member (E : ∀ n, Edges n) (a : ∀ n, Matrix (Fin n) (Fin n) ℚ) (c : ℕ)
    (width : ∀ n (p : Perm n), Supported (E n) p → rank (prune (E n) p)≤(n+1).log2*c) :
    ExactOneComponentVP.family E a ∈ Statement.VP ℚ := by
  classical
  let d := 2*c+16*2^c+16
  refine ⟨d,?_⟩
  intro n
  have varBound : n^2≤n^d+d := by
    rcases Nat.eq_zero_or_pos n with rfl|hn
    · simp [d]
    · exact (Nat.pow_le_pow_right hn (show 2≤d by dsimp [d]; omega)).trans (Nat.le_add_right _ _)
  refine ⟨?_,?_⟩
  · change Fintype.card (Fin n × Fin n)≤_
    simpa only [Fintype.card_prod,Fintype.card_fin,pow_two] using varBound
  let A : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) ℚ) := fun i j => C (a n i j)*X (i,j)
  change (total (E n) A).totalDegree≤_ ∧ Statement.Computes (total (E n) A) _
  by_cases feasible : ∃ p, Supported (E n) p
  · obtain ⟨p,ok⟩ := feasible
    rw [←total_prune (E n) p ok A]
    have h := size (prune (E n) p) A 3 (fun i j => (Nc.CSize.const _).mul (Nc.CSize.var _))
    exact ⟨h.2.trans ((Nat.le_self_pow (by decide : 2≠0) n).trans varBound),h.1.mono (budget _ _ _ (width n p ok))⟩
  · have empty : total (E n) A=0 := by
      let : IsEmpty {p : Perm n // Supported (E n) p} := ⟨fun p => feasible ⟨p.val,p.property⟩⟩
      rw [terms]; simp
    rw [empty]
    have h := Nc.CSize.const (X:=Fin n × Fin n) (0:ℚ)
    rw [map_zero] at h
    exact ⟨h.2.trans (Nat.zero_le _),h.1.mono (show 1≤n^d+d by dsimp [d]; omega)⟩

end D5.S3.Geometry.AngularReadouts.ExactOneChordCircuit
