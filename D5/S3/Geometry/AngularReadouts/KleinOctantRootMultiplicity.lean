/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantRootMultiplicity
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantRootMultiplicity
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Weight every represented rational configuration by its root bits. An interval scan propagates a multiplicity polynomial under translation, allowing different roots to have different numbers of extensions. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantChainRootWeights

namespace D5.S3.Geometry.AngularReadouts.KleinOctantRootMultiplicity
set_option autoImplicit false

open KleinOctantChainRootWeights
variable {R : Type*} [CommRing R]

-- The input polynomial is evaluated through its translates. Both returned functions keep its degree bound.
def scan (W : ℕ → Bool → R) (P : R → R) : ℕ → ℕ → (R → R) × (R → R)
  | 0,b => (P,if b=0 then fun _ => 0 else P)
  | n+1,b =>
    let h := 2^n
    let (t,s) := scan W P n (if b≤h then b else b-h)
    (fun x => W n false*t x+W n true*t (x+h),
     if b≤h then fun x => W n false*s x else fun x => W n false*t x+W n true*s (x+h))

def initialSum (W : ℕ → Bool → R) (P : R → R) (n b : ℕ) (x : R) :=
  ∑ k ∈ Finset.range b, term W n k*P (x+k)

private theorem low (W : ℕ → Bool → R) (P : R → R) (n b : ℕ) (x : R) (le : b≤2^n) :
    initialSum W P (n+1) b x=W n false*initialSum W P n b x := by
  unfold initialSum; rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk; simp [term,lt_of_lt_of_le (Finset.mem_range.mp hk) le,mul_assoc]

private theorem split_at (W : ℕ → Bool → R) (P : R → R) (n b : ℕ) (x : R) :
    initialSum W P (n+1) (2^n+b) x=W n false*initialSum W P n (2^n) x+W n true*initialSum W P n b (x+2^n) := by
  unfold initialSum; rw [Finset.sum_range_add]
  have a := low W P n (2^n) x le_rfl
  unfold initialSum at a; rw [a]
  congr 1; rw [Finset.mul_sum]; apply Finset.sum_congr rfl
  intro k _; simp [term,add_assoc,mul_assoc]

theorem scan_correct (W : ℕ → Bool → R) (P : R → R) (n b : ℕ) (lim : b≤2^n) :
    scan W P n b=(initialSum W P n (2^n),initialSum W P n b) := by
  induction n generalizing b with
  | zero =>
    have h : b≤1 := by simpa using lim
    interval_cases b <;> apply Prod.ext <;> funext x <;> simp [scan,initialSum,term]
  | succ n ih =>
    have bound : b≤2^n+2^n := by simpa [pow_succ,Nat.mul_two] using lim
    have full (x : R) := split_at W P n (2^n) x
    have ff : 2^n+2^n=2^(n+1) := by omega
    by_cases left : b≤2^n
    · simp only [scan,ite_eq_left left,ih _ left,Nat.cast_pow,Nat.cast_ofNat]
      apply Prod.ext <;> funext x
      · simpa only [ff] using (full x).symm
      · exact (low _ _ _ _ _ left).symm
    · have sub : b-2^n≤2^n := by omega
      simp only [scan,ite_eq_right left,ih _ sub,Nat.cast_pow,Nat.cast_ofNat]
      apply Prod.ext <;> funext x
      · simpa only [ff] using (full x).symm
      · simpa only [Nat.add_sub_of_le (by omega : 2^n≤b)] using (split_at W P n (b-2^n) x).symm

theorem interval_weight (W : ℕ → Bool → R) (P : R → R) (n l h : ℕ) (ordered : l≤h) (fits : h≤2^n) :
    (∑ k ∈ Finset.Ico l h, term W n k*P k)=(scan W P n h).2 0-(scan W P n l).2 0 := by
  rw [scan_correct _ _ _ _ fits,scan_correct _ _ _ _ (ordered.trans fits)]
  simp only [initialSum,zero_add]
  exact eq_sub_of_add_eq (by simpa [add_comm] using
    (Finset.sum_range_add_sum_Ico (fun k => term W n k*P k) ordered))


end D5.S3.Geometry.AngularReadouts.KleinOctantRootMultiplicity
