/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATHallMovingThreshold
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATHallMovingThreshold
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Rational strict comparisons at movable thresholds recover each exact padded Hall response by bisection. The algorithm uses only the input denominator and a public magnitude bound, with a verified logarithmic query budget. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATHallOracleEncoding
import D5.S3.Geometry.AngularReadouts.BinaryBoxMinimum

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATHallMovingThreshold
set_option autoImplicit false

open Finset MvPolynomial KleinOctantSATBalancedCellPacking KleinOctantSATHallPaddedRectangles
open KleinOctantSATHallPaddedQueries KleinOctantSATHallOracleEncoding KleinOctantSATHallThreshold
open BinaryBoxMinimum

/-- Given the actual Hall value H, H > cut j iff the shifted integer D(1-H)+K is at most j. -/
def cut (D K j : ℕ) : ℚ := 1-((j:ℚ)-K+1)/D

def decode (ask : ℚ → Bool) (D K : ℕ) : ℚ × List ℚ :=
  let out := bisect (fun j => ask (cut D K j)) (2*K).size 0
  (((out.1:ℚ)-K)/D, out.2.map (cut D K))

theorem bisection (H : ℚ) (D K : ℕ) (pos : 0<D) (N : ℤ)
    (grid : (D:ℚ)*(1-H)=(N:ℚ)) (bound : N.natAbs≤K)
    (ask : ℚ → Bool) (oracle : ∀ t, ask t=true ↔ t<H) :
    let out := decode ask D K
    out.1=1-H ∧ out.2.length=(2*K).size ∧
      ∀ t∈out.2, ∃ j : ℕ, j.size≤(2*K).size ∧ t=cut D K j := by
  let v := (N+(K:ℤ)).toNat
  have interval : -(K:ℤ)≤N ∧ N≤(K:ℤ) := by
    cases N <;> simp_all
    omega
  have val : (v:ℤ)=N+K := Int.toNat_of_nonneg (by omega)
  have fit : v≤2*K := by omega
  have dp : 0<(D:ℚ) := by exact_mod_cast pos
  have spec (j : ℕ) : ask (cut D K j)=true ↔ v≤j := by
    rw [oracle,cut]
    have eq : 1-((j:ℚ)-K+1)/D<H ↔ (N:ℚ)<(j:ℚ)-K+1 := by
      rw [show 1-((j:ℚ)-K+1)/D<H ↔ 1-H<((j:ℚ)-K+1)/D by constructor <;> intro h <;> linarith,
        lt_div_iff₀ dp,mul_comm,grid]
    rw [eq]
    have cmp : (N:ℚ)<(j:ℚ)-K+1 ↔ N<(j:ℤ)-K+1 := by exact_mod_cast Iff.rfl
    rw [cmp]
    omega
  obtain ⟨found,count,range⟩ := recover (fun j => ask (cut D K j)) v (2*K).size 0
    (Nat.zero_le _) (by simpa using fit.trans_lt (Nat.lt_size_self _)) (fun j _ _ => spec j)
  dsimp only [decode]
  rw [found,List.length_map,count]
  have vq : (v:ℚ)=(N:ℚ)+K := by exact_mod_cast val
  refine ⟨?_,rfl,?_⟩
  · rw [vq,add_sub_cancel_right,div_eq_iff dp.ne',mul_comm,grid]
  · intro t mem
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp mem
    exact ⟨j,Nat.size_le.mpr (by simpa using (range j hj).2),rfl⟩

/-- This decoder queries only strict comparisons with the full polynomial on the same padded matrix. -/
theorem padded {n : ℕ} (p : Num n) (q : Den n) (B u : ℕ) (F : Mask n)
    (hp : ∀ c,(p c).natAbs≤B) (hq : ∀ c,q c≤B) (positive : ∀ c,0<q c)
    (ask : ℚ → Bool) (oracle : ∀ t, ask t=true ↔
      t < aeval (entry (input p q) u F) (polynomial (bank (n+n) n))) :
    let K := 2^(4*n)*(B*(u+1))^(n*n)
    let out := decode ask (denom q) K
    out.1=answer (input p q) u F ∧ out.2.length=(2*K).size ∧
      ∀ t∈out.2, ∃ j : ℕ, j.size≤(2*K).size ∧ t=cut (denom q) K j := by
  have dp : 0<denom q := Finset.prod_pos (fun c _ => positive c)
  exact bisection _ _ _ dp (numer p q u F) (clear p q positive u F)
    (magnitude p q B u F hp hq).2 ask oracle

/-- Substitute every adaptive comparison decoder into the nonadaptive exact-value formula. -/
theorem permanent {n : ℕ} (p : Num n) (q : Den n) (B : ℕ)
    (hp : ∀ c,(p c).natAbs≤B) (hq : ∀ c,q c≤B) (positive : ∀ c,0<q c)
    (ask : Fin (n*n+1) → Fin (2*n) → ℚ → Bool)
    (oracle : ∀ j d t, ask j d t=true ↔ t <
      aeval (entry (input p q) (j.val:ℚ) (free n (d.val+1))) (polynomial (bank (n+n) n))) :
    (input p q).permanent = ∑ j : Fin (n*n+1), KleinOctantSATHallSieveInterpolation.multiplier j *
      (1-∑ d : Fin (2*n), (InterpolationBinaryWeights.weight (Fin.succ d):ℚ) *
        (decode (ask j d) (denom q) (2^(4*n)*(B*(j.val+1))^(n*n))).1) := by
  rw [KleinOctantSATHallOracleReduction.reduction]
  apply sum_congr rfl
  intro j _
  congr 2
  apply sum_congr rfl
  intro d _
  rw [(padded p q B j.val (free n (d.val+1)) hp hq positive (ask j d) (oracle j d)).1]
  rfl


end D5.S3.Geometry.AngularReadouts.KleinOctantSATHallMovingThreshold
