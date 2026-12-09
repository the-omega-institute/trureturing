/- GID: D5/S3/Geometry/AngularReadouts/ExactOnePermanentClasses
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/ExactOnePermanentClasses
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The coordinate polynomial family with disjoint selection cells belongs to rational VNP via a linear-size exact-one witness. The permanent projection transfers the imported rational circuit lower bound. -/
import D5.S3.Geometry.AngularReadouts.ExactOnePermanentProjection
import D5.S3.Geometry.AngularReadouts.GuardedPaletteWitness

namespace D5.S3.Geometry.AngularReadouts.ExactOnePermanentClasses
open ExactOneRookBlocks (Formula)
open ExactOnePermutationFormula ExactOnePermanentProjection ExactOneDisjointWeights MvPolynomial
set_option autoImplicit false

noncomputable def witness {v m : ℕ} (F : Formula v m) : MvPolynomial (Fin v ⊕ Fin v) ℚ :=
  summand F (fun x => X (.inr x)) (fun x => X (.inl x))

theorem witness_sum {v m : ℕ} (F : Formula v m) :
    coordinateSum F (fun x => X (R:=ℚ) x) =
      ∑ a : Fin v → Bool, aeval (Sum.elim X (fun x => if a x then 1 else 0)) (witness F) := by
  rw [symbolic]
  apply Finset.sum_congr rfl
  intro a _
  simp [witness,summand,one,bit,map_prod]

theorem witness_size {v m : ℕ} (F : Formula v m) :
    Nc.CSize (witness F) (42*m+10*v+3) (3*m+2*v) := by
  let Y (i : Fin v) := (X (Sum.inr (α:=Fin v) i) : MvPolynomial _ ℚ)
  let W (i : Fin v) := (X (Sum.inl (β:=Fin v) i) : MvPolynomial _ ℚ)
  have y (i) : Nc.CSize (Y i) 1 1 := Nc.CSize.var _
  have w (i) : Nc.CSize (W i) 1 1 := Nc.CSize.var _
  have neg (i) : Nc.CSize (1-Y i) 5 1 := by
    have unit := (Nc.CSize.const (X:=Fin v ⊕ Fin v) (1:ℚ)).mono (s':=1) (d':=1) le_rfl (by decide)
    simpa [sub_eq_add_neg] using unit.add ((Nc.CSize.const (-1:ℚ)).mul (y i))
  have gate (i j k) : Nc.CSize (one (Y i) (Y j) (Y k)) 41 3 :=
    (((y i).mul (neg j)).mul (neg k)).add (((neg i).mul (y j)).mul (neg k))
      |>.add (((neg i).mul (neg j)).mul (y k))
  have weight (i) : Nc.CSize (1-Y i + Y i*W i) 9 2 :=
    ((neg i).mono le_rfl (by decide)).add ((y i).mul (w i))
  have a := Nc.CSize.prod Finset.univ (fun c _ => gate (F c 0) (F c 1) (F c 2))
  have b := Nc.CSize.prod Finset.univ (fun i _ => weight i)
  apply (a.mul b).mono
  · simp only [Finset.card_univ,Fintype.card_fin]; omega
  · simp [Nat.mul_comm]

theorem member : family ∈ Statement.VNP ℚ := by
  refine ⟨varCount,fun n => witness (formula n),⟨10^10,?_⟩,fun n => witness_sum _⟩
  intro n
  have lim := GuardedPaletteWitness.cubic_bound n
  have ⟨hv,hm,_⟩ := resources n
  have h := witness_size (formula n)
  have major : 42*clauses n+10*varCount n+3 ≤ 10^9*(n+1)^3 := by
    rw [hv,hm]; ring_nf; omega
  have degree : 3*clauses n+2*varCount n ≤ 42*clauses n+10*varCount n+3 := by omega
  refine ⟨?_,h.2.trans (degree.trans (major.trans lim)),
    h.1.mono (major.trans lim)⟩
  change Fintype.card (Fin (varCount n) ⊕ Fin (varCount n)) ≤ _
  simp only [Fintype.card_sum,Fintype.card_fin]
  omega

theorem classification : family ∈ Statement.VNP ℚ ∧ family ∉ Statement.VP ℚ := by
  refine ⟨member,?_⟩
  rintro ⟨d,hd⟩
  obtain ⟨n₀,bound⟩ := lower_bound
  obtain ⟨n,hn,small⟩ := Paper.exists_beyond_poly (c:=(1:ℝ)/1600^2) (by norm_num) n₀ d
  exact small (bound n hn _ (hd n).2.2)

end D5.S3.Geometry.AngularReadouts.ExactOnePermanentClasses
