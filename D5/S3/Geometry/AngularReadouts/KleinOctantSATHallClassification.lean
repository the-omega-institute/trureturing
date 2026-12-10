/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATHallClassification
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATHallClassification
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The full Hall family belongs to rational VNP outside VP. Its nonmembership transfers the imported quantitative permanent lower bound through nonadaptive affine evaluations of the doubled Hall polynomial. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATHallCircuitTransfer
import D5.S3.Combinatorics.AlgebraicComplexity.Matching.Projection

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATHallClassification
set_option autoImplicit false

open KleinOctantSATHallVNP KleinOctantSATHallCircuitTransfer KleinOctantSATHallThreshold

theorem quantitative : ∃ n₀ : ℕ, ∀ n≥n₀, ∀ s,
    Statement.Computes (family.poly (n+n)) s → Statement.Beyond (1/1600^2) n (gates n s) := by
  obtain ⟨n₀,lower⟩ := OmegaMatching.rationalPermanentFixed
  exact ⟨n₀,fun n hn s hs => lower n hn _ (transfer hs)⟩

private theorem budget (a n : ℕ) (large : a+32≤n) :
    gates n ((n+n)^a+a) ≤ n^(2*a+8) := by
  have sq : n+n≤n^2 := by nlinarith
  have step := Nat.add_le_add (Nat.pow_le_pow_left sq a) (show a≤n by omega)
  calc
    gates n ((n+n)^a+a) ≤ gates n ((n^2)^a+n) := by unfold gates; gcongr
    _ ≤ n^(2*a+8) := by
      rw [pow_add,pow_mul]
      have pos : 0 < (n^2)^a := by
        have hn : 0<n := by omega
        positivity
      obtain ⟨v,hv⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
      obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show 32≤n by omega)
      rw [hv,hk,gates,Nat.succ_eq_add_one]
      ring_nf
      omega

theorem classification : family ∈ Statement.VNP ℚ ∧ family ∉ Statement.VP ℚ := by
  refine ⟨member,?_⟩
  rintro ⟨a,poly⟩
  obtain ⟨n₀,lower⟩ := OmegaMatching.rationalPermanentFixed
  obtain ⟨n,hn,small⟩ := Paper.exists_beyond_poly (c:=(1:ℝ)/1600^2) (by norm_num) (n₀+a+32) (2*a+8)
  have circ := transfer (n:=n) ((poly (n+n)).2.2)
  exact small (lower n (by omega) _ (circ.mono ((budget a n (by omega)).trans (Nat.le_add_right ..))))


end D5.S3.Geometry.AngularReadouts.KleinOctantSATHallClassification
