/- GID: D5/S3/Geometry/AngularReadouts/SaturatedSlotMultiplicity
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/SaturatedSlotMultiplicity
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Once table entries project bijectively to matrix cells, a coefficient is the record count times a single edge-weight product; permanent fibers obey the resulting multiplicative identities. -/
import D5.S3.Geometry.AngularReadouts.PermutationGeneratorRigidity

namespace D5.S3.Geometry.AngularReadouts.SaturatedSlotMultiplicity
open SharedSlotPermanentBarrier SlotPaletteProjection MvPolynomial
open IntervalSlotReader FreeSlotPolynomial PackedSlotQueries RunCoefficientWitness
set_option autoImplicit false
variable {n t v : ℕ} {κ : Type}
abbrev Cell (n : ℕ) := Fin n × Fin n

noncomputable def hist (f : Fin t × Name → Cell n) : Scheduled t → Cell n →₀ ℕ
  | [] => 0
  | (a,g,k)::rs => k • Finsupp.single (f (a,name (slot g))) 1 + hist f rs

def factor (w : Cell n → ℚ) (h : Cell n →₀ ℕ) := ∏ u, (w u)^(h u)

private theorem factor_add (w : Cell n → ℚ) (a b : Cell n →₀ ℕ) :
    factor w (a+b)=factor w a*factor w b := by simp [factor,pow_add,Finset.prod_mul_distrib]

private theorem factor_cell (w : Cell n → ℚ) (u : Cell n) (k : ℕ) :
    factor w (k • Finsupp.single u 1)=(w u)^k := by
  unfold factor
  rw [Finset.prod_eq_single u]
  · simp
  · intro j _ ne; simp [Ne.symm ne]
  · simp

noncomputable def cellWeight (rows : Fin t → Slot → Entry v) (q : Fin v → ℚ)
    (f : (Fin t × Name) ≃ Cell n) (u : Cell n) : ℚ :=
  let a := f.symm u
  let z := rows a.1 (readName a.2)
  (z.1 : ℚ)*∏ j, (q j)^(z.2 j)

theorem term (rows : Fin t → Slot → Entry v) (e : Fin v → Cell n →₀ ℕ) (q : Fin v → ℚ)
    (f : (Fin t × Name) ≃ Cell n)
    (unit : ∀ s, projected (fun u : Fin t × Name => (rows u.1 (readName u.2)).2) e s=Finsupp.single (f s) 1)
    (rs : Scheduled t) :
    aeval (fun j => monomial (e j) (q j)) (runProduct (asRows (input rows rs))) =
      monomial (hist f rs) (factor (cellWeight rows q f) (hist f rs)) := by
  induction rs with
  | nil => simp [input,asRows,runProduct,hist,factor]
  | cons r rs ih =>
    obtain ⟨a,g,k⟩ := r
    change aeval _ ((monomial (index (rows a (slot g)).2) ((rows a (slot g)).1 : ℚ))^k *
      runProduct (asRows (input rows rs)))=_
    have h := unit (a,name (slot g))
    simp only [projected,native] at h
    rw [map_mul,map_pow,substituted_term,ih,monomial_pow,monomial_mul_monomial,hist,factor_add,factor_cell]
    have idx (a : Fin v → ℕ) (j : Fin v) : index a j=a j := rfl
    simp only [dest,idx]
    simp [cellWeight,h,native]

noncomputable def count (s : Finset κ) (runs : κ → Scheduled t) (f : Fin t × Name → Cell n) (m : Cell n →₀ ℕ) :=
  (s.filter (fun i => hist f (runs i)=m)).card

theorem coefficient (rows : Fin t → Slot → Entry v) (e : Fin v → Cell n →₀ ℕ) (q : Fin v → ℚ)
    (f : (Fin t × Name) ≃ Cell n)
    (unit : ∀ s, projected (fun u : Fin t × Name => (rows u.1 (readName u.2)).2) e s=Finsupp.single (f s) 1)
    (s : Finset κ) (runs : κ → Scheduled t) (m : Cell n →₀ ℕ) :
    (aeval (fun j => monomial (e j) (q j))
      (RayWitnessDegree.witnessSum s (fun i => asRows (input rows (runs i))))).coeff m =
        (count s runs f m : ℚ)*factor (cellWeight rows q f) m := by
  classical
  simp only [RayWitnessDegree.witnessSum,map_sum,coeff_sum,term rows e q f unit,coeff_monomial]
  calc
    _ = ∑ i ∈ s, if hist f (runs i)=m then factor (cellWeight rows q f) m else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      split <;> simp_all
    _ = _ := by rw [← Finset.sum_filter]; simp [count]

/-- All surviving permutations must simultaneously normalize to coefficient one.
    A nonmatching record would also have a nonzero coefficient, even with
    signed rational scalar substitutions. -/
theorem saturated (rows : Fin t → Slot → Entry v) (e : Fin v → Cell n →₀ ℕ) (q : Fin v → ℚ)
    (s : Finset κ) (runs : κ → Scheduled t) (large : 4≤n) (sat : 36*t=n*n)
    (eq : aeval (fun j => monomial (e j) (q j))
      (RayWitnessDegree.witnessSum s (fun i => asRows (input rows (runs i))))=Statement.perm ℚ n) :
    ∃ f : (Fin t × Name) ≃ Cell n,
      (∀ π : Equiv.Perm (Fin n), (count s runs f (matching π) : ℚ)*
        factor (cellWeight rows q f) (matching π)=1) ∧
      ∀ i ∈ s, ∃ π, hist f (runs i)=matching π := by
  classical
  obtain ⟨f,unit⟩ := PermutationGeneratorRigidity.saturated_tables _ rows
    (scheduled_generated rows s runs) e q large sat eq
  let w := cellWeight rows q f
  have coeff (m) := coefficient rows e q f unit s runs m
  simp only [eq] at coeff
  have normal (π : Equiv.Perm (Fin n)) :
      (count s runs f (matching π) : ℚ)*factor w (matching π)=1 :=
    (coeff _).symm.trans (matching_coeff π)
  have nonzero (u : Cell n) : w u≠0 := by
    rintro z
    let π := Equiv.swap u.2 u.1
    have hit : matching π u=1 := by
      obtain ⟨i,j⟩ := u
      rw [entry,ite_eq_left (Equiv.swap_apply_left ..)]
    have off : factor w (matching π)=0 := Finset.prod_eq_zero (Finset.mem_univ u) (by rw [hit,z,zero_pow (by decide : 1≠0)])
    have h := normal π
    simp [off] at h
  refine ⟨f,normal,?_⟩
  intro i hi
  let m := hist f (runs i)
  have countPos : 0<count s runs f m :=
    Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨hi,rfl⟩⟩
  have termNz : factor w m≠0 := Finset.prod_ne_zero_iff.mpr (fun u _ => pow_ne_zero _ (nonzero u))
  have mem : m ∈ (Statement.perm ℚ n).support :=
    mem_support_iff.mpr (by rw [coeff]; exact mul_ne_zero (by exact_mod_cast countPos.ne') termNz)
  rw [permanent_support] at mem
  obtain ⟨π,_,h⟩ := Finset.mem_image.mp mem
  exact ⟨π,h.symm⟩

/-- The counts of two pairs of matchings covering the same multiset of cells
    have equal products whenever their coefficients all normalize to one. -/
theorem count_relation (C : (Cell n →₀ ℕ) → ℕ) (w : Cell n → ℚ)
    (normalized : ∀ π : Equiv.Perm (Fin n), (C (matching π) : ℚ)*factor w (matching π)=1)
    (a b c d : Equiv.Perm (Fin n)) (equal : matching a+matching b=matching c+matching d) :
    C (matching a)*C (matching b)=C (matching c)*C (matching d) := by
  have prod (x y : Equiv.Perm (Fin n)) :
      ((C (matching x)*C (matching y) : ℕ) : ℚ)*factor w (matching x+matching y)=1 := by
    rw [Nat.cast_mul,factor_add]
    calc
      _ = ((C (matching x) : ℚ)*factor w (matching x))*((C (matching y) : ℚ)*factor w (matching y)) := by ring
      _ = 1 := by rw [normalized x,normalized y,mul_one]
  have p := prod a b
  rw [equal] at p
  have nz : factor w (matching c+matching d)≠0 := fun h => by simp [h] at p
  exact_mod_cast mul_right_cancel₀ nz (p.trans (prod c d).symm)

end D5.S3.Geometry.AngularReadouts.SaturatedSlotMultiplicity
