/- GID: D5/S3/Geometry/AngularReadouts/ExactOneComponentVP
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/ExactOneComponentVP
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Rationally weighted matching-coordinate families with logarithmically bounded strongly connected components are in VP, including masks with no perfect matching. -/
import D5.S3.Geometry.AngularReadouts.ExactOneComponentCircuit
import D5.S3.Combinatorics.AlgebraicComplexity.Statement

namespace D5.S3.Geometry.AngularReadouts.ExactOneComponentVP
open ExactOneMatchingComponents ExactOneMatchingSupport ExactOneMatchingWeights SignedMatchingIsolation
open ExactOneComponentCircuit MvPolynomial
set_option autoImplicit false

noncomputable def family (E : ∀ n, Edges n) (a : ∀ n, Matrix (Fin n) (Fin n) ℚ) : Statement.Family ℚ where
  vars n := Fin n × Fin n
  poly n := total (E n) (fun i j => C (a n i j)*X (i,j))

private theorem budget (n w c : ℕ) (small : w≤n) (logarithmic : w≤(n+1).log2*c) :
    n*(blockCost w 3+1)+1 ≤ n^(2*c+64)+(2*c+64) := by
  have exp : 2^w≤(n+1)^c := calc
    _ ≤ 2^((n+1).log2*c) := Nat.pow_le_pow_right (by decide) logarithmic
    _ = (2^(n+1).log2)^c := pow_mul ..
    _ ≤ _ := Nat.pow_le_pow_left (Nat.log2_self_le (by omega)) c
  rcases Nat.lt_or_ge n 2 with tiny|large
  · have few : w≤1 := by omega
    have lim : n*(blockCost w 3+1)+1 ≤ 1*(blockCost 1 3+1)+1 := by
      unfold blockCost
      gcongr
      omega
    rw [show 1*(blockCost 1 3+1)+1=23 by decide] at lim
    omega
  have mpos : 1≤(n+1)^c := Nat.one_le_pow c _ (by omega)
  calc
    _ ≤ n*((n+1)^c*(n*(n*(3+1)+2)+4)+1+1)+1 := by unfold blockCost; gcongr
    _ ≤ 40*(n+1)^3*(n+1)^c := by
      generalize hm : (n+1)^c=m at mpos ⊢
      obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le mpos
      ring_nf
      omega
    _ ≤ n^6*(n^2)^3*(n^2)^c := by
      have h : n+1≤n^2 := by nlinarith
      gcongr
      calc 40 ≤ 2^6 := by decide
           _ ≤ n^6 := Nat.pow_le_pow_left large 6
    _ = n^(2*c+12) := by rw [←pow_mul,←pow_mul,←pow_add,←pow_add]; congr 1; omega
    _ ≤ _ := (Nat.pow_le_pow_right (by omega) (show 2*c+12≤2*c+64 by omega)).trans (Nat.le_add_right _ _)

/-- The bound is on components of feasible masks. Empty support gives the zero polynomial. -/
theorem member (E : ∀ n, Edges n) (a : ∀ n, Matrix (Fin n) (Fin n) ℚ) (c : ℕ)
    (width : ∀ n (p : Perm n), Supported (E n) p → ∀ b, Fintype.card (Block (E n) p b)≤(n+1).log2*c) :
    family E a ∈ Statement.VP ℚ := by
  classical
  refine ⟨2*c+64,?_⟩
  intro n
  let limit := n^(2*c+64)+(2*c+64)
  have vlim : n^2 ≤ limit := by
    rcases Nat.eq_zero_or_pos n with rfl|h
    · simp [limit]
    · exact (Nat.pow_le_pow_right h (show 2≤2*c+64 by omega)).trans (Nat.le_add_right _ _)
  have dlim : n ≤ limit := (Nat.le_self_pow (by decide : 2≠0) n).trans vlim
  refine ⟨?_,?_⟩
  · change Fintype.card (Fin n × Fin n) ≤ limit
    simpa only [Fintype.card_prod,Fintype.card_fin,pow_two] using vlim
  let A : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) ℚ) := fun i j => C (a n i j)*X (i,j)
  change (total (E n) A).totalDegree ≤ limit ∧ Statement.Computes (total (E n) A) limit
  by_cases feasible : ∃ p, Supported (E n) p
  · obtain ⟨p,ok⟩ := feasible
    let w := min n ((n+1).log2*c)
    have cap (b) : Fintype.card (Block (E n) p b)≤w :=
      le_min (by simpa using Fintype.card_subtype_le (fun x => tag (E n) p x=b)) (width n p ok b)
    have h := size p ok A 3 w (by decide) (fun i j => (Nc.CSize.const _).mul (Nc.CSize.var _)) cap
    exact ⟨h.2.trans dlim,h.1.mono (budget n w c (min_le_left ..) (min_le_right ..))⟩
  · have empty : total (E n) A=0 := by
      let : IsEmpty {p : Perm n // Supported (E n) p} := ⟨fun p => feasible ⟨p.val,p.property⟩⟩
      rw [terms]; simp
    rw [empty]
    have h := Nc.CSize.const (X:=Fin n × Fin n) (0:ℚ)
    rw [map_zero] at h
    exact ⟨h.2.trans (Nat.zero_le limit),h.1.mono (show 1≤limit by dsimp [limit]; omega)⟩

end D5.S3.Geometry.AngularReadouts.ExactOneComponentVP
