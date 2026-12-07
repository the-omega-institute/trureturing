/- GID: D5/S3/Geometry/AngularReadouts/ThreeLiteralCompactComparison
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/ThreeLiteralCompactComparison
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Capping the excess free-variable exponent preserves all three count comparisons and yields a decoded angular comparison file bounded by clause counts. -/
import D5.S3.Geometry.AngularReadouts.ThreeLiteralActiveVariables

namespace D5.S3.Geometry.AngularReadouts.ThreeLiteralCompactComparison
set_option autoImplicit false

/-- Above the cutoff both scaled counts exceed the other count whenever a is positive. -/
private theorem above (a b d r : ℕ) (ha : 0 < a) (hb : b ≤ 2^r) (hd : r+1 ≤ d) :
    b < 2^d*a := calc
  b ≤ 2^r := hb
  _ < 2^(r+1) := Nat.pow_lt_pow_right (by decide) (by omega)
  _ ≤ 2^d := Nat.pow_le_pow_right (by decide) hd
  _ ≤ 2^d*a := by simpa using Nat.mul_le_mul_left (2^d) ha

private theorem cap_orders (a b d r : ℕ) (hb : b ≤ 2^r) :
    (2^(min d (r+1))*a ≤ b ↔ 2^d*a ≤ b) ∧
    (2^(min d (r+1))*a < b ↔ 2^d*a < b) := by
  by_cases h : d ≤ r+1
  · simp [Nat.min_eq_left h]
  rw [Nat.min_eq_right (by omega)]
  by_cases hz : a=0
  · simp [hz]
  have h₁ := above a b (r+1) r (by omega) hb le_rfl
  have h₂ := above a b d r (by omega) hb (by omega)
  omega

open ThreeLiteralActiveVariables ThreeLiteralAngularComparison ThreeLiteralWireContraction

private theorem small_count {n m : Nat} (F : Formula n m) : satCount F ≤ 2^n := by
  classical
  simpa [satCount,Assignment,Fintype.card_fun] using
    Fintype.card_subtype_le (fun a : Assignment n => (toCNF F).eval a = true)

def free {n m : Nat} (F : Formula n m) := n-(active F).card

theorem compare_compact {n m k l : Nat} (F : Formula n m) (G : Formula k l)
    (h : free G ≤ free F) :
    let c := min (free F-free G) ((active G).card+1)
    (satCount F ≤ satCount G ↔ 2^c*satCount (compact F) ≤ satCount (compact G)) ∧
    (satCount F < satCount G ↔ 2^c*satCount (compact F) < satCount (compact G)) := by
  dsimp only
  have eq : free F = free F-free G+free G := by omega
  have hf : satCount F = 2^(free G) * (2^(free F-free G) * satCount (compact F)) := calc
    _ = satCount (compact F)*2^(free F) := count_compact F
    _ = _ := by conv_lhs => rw [eq,pow_add]
                ac_rfl
  have hg : satCount G = 2^(free G)*satCount (compact G) := by
    simpa [free,Nat.mul_comm] using count_compact G
  have nz : 0 < 2^(free G) := Nat.two_pow_pos _
  rw [hf,hg,Nat.mul_le_mul_left_iff nz,Nat.mul_lt_mul_left nz]
  have hcap := cap_orders (satCount (compact F)) _ (free F-free G) _ (small_count (compact G))
  exact ⟨hcap.1.symm,hcap.2.symm⟩

open OneRowBinaryInstance OneRowEncodingBounds

private theorem scale_bits (c j t : ℕ) (hj : j≤t) :
    Fits (c+4*t+3) ((2 : ℚ)^c*12^j) := by
  refine ⟨2^c*12^j,1,by decide,?_,by simp,by simp⟩
  calc
    (2:ℕ)^c*12^j ≤ 2^c*(2^4)^j := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
    _ = 2^(c+4*j) := by rw [pow_add,pow_mul]
    _ < 2^(c+4*t+3) := Nat.pow_lt_pow_right (by decide) (by omega)

/-- When F has at least as many free variables as G, the sign of a file of clause-bounded
    size distinguishes all three comparisons. Swap F and G for the opposite order. -/
theorem capped_files {n m k l : Nat} (F : Formula n m) (G : Formula k l) (h : free G ≤ free F) :
    ∃ (s w : ℕ) (P : Payload s w),
      2*s ≤ 2+orderBound (10*m)+orderBound (10*l) ∧
      w ≤ 3*l+1+4*max m l+3+max (10*m) (10*l)+2 ∧
      readFile P.file = some ⟨s,w,P⟩ ∧
      (value P ≤ 0 ↔ satCount F ≤ satCount G) ∧ (value P < 0 ↔ satCount F < satCount G) := by
  let c := min (free F-free G) ((active G).card+1)
  let t := max m l
  let b := c+4*t+3
  let u : ℚ := 2^c*12^l
  let v : ℚ := 12^m
  have hF := active_bound F
  have hG := active_bound G
  have hdF : (active F).card + 7*m ≤ 10*m := by omega
  have hdG : (active G).card + 7*l ≤ 10*l := by omega
  have hb : 3 ≤ b := by dsimp [b]; omega
  have hu : Fits b u := scale_bits _ _ _ (Nat.le_max_right _ _)
  have h0 := scale_bits 0 m t (Nat.le_max_left _ _)
  have hv : Fits b v := (show Fits (4*t+3) v by simpa [v] using h0).mono (by dsimp [b]; omega)
  obtain ⟨s,P,K,size,_,read,pos,eq⟩ :=
    encoded_comparison (source (compact F)) (source (compact G)) u v
      (fun i j => (source_fits _ i j).mono hb) (fun i j => (source_fits _ i j).mono hb) hu hv
  have hf' : orderBound ((active F).card+7*m) ≤ orderBound (10*m) := by unfold orderBound; gcongr
  have hg' : orderBound ((active G).card+7*l) ≤ orderBound (10*l) := by unfold orderBound; gcongr
  change 2*s ≤ 2+orderBound ((active F).card+7*m)+orderBound ((active G).card+7*l) at size
  refine ⟨s,_,P,by omega,?_,read,?_⟩
  · dsimp [b,c,t]
    omega
  change value P = _ at eq
  rw [source_count,source_count] at eq
  have e : value P = (K*12^l*12^m) *
      ((2:ℚ)^c*(satCount (compact F):ℚ) - satCount (compact G)) := by
    rw [eq]; dsimp [u,v]; ring
  have hp : 0 < K*12^l*12^m := by positivity
  have ⟨le,lt⟩ := compare_compact F G h
  simp only [e,mul_nonpos_iff,mul_neg_iff,hp,hp.le,not_le_of_gt hp,not_lt_of_ge hp.le,
    true_and,false_and,or_false,sub_nonpos,sub_neg]
  constructor
  · exact_mod_cast le.symm
  · exact_mod_cast lt.symm

end D5.S3.Geometry.AngularReadouts.ThreeLiteralCompactComparison
