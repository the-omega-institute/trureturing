/- GID: D5/S3/Quantum/Dynamics/ClosedBusLowFrequency
   generality: G
   mirror-B: D5/B/S3/Quantum/Dynamics/ClosedBusLowFrequency
   mirror-E: none(waiver:arbitrary-finite-bandwidth)
   anchors: []
   utility: none
   digest: Two endpoint-closed sine responses of a low-frequency oscillator satisfy a uniform bound on the force–displacement cross phase. -/
import Mathlib

noncomputable section
open scoped BigOperators Topology
open Filter
namespace D5.S3.Quantum.Dynamics.ClosedBusLowFrequency

/-- One real displacement coefficient for each sine harmonic, split into odd and even series. -/
abbrev Response := Bool → ℕ → ℝ

def harmonic (even : Bool) (k : ℕ) : ℝ := (if even then 2 else 1) + 2*(k:ℝ)

/-- Initial and final zero velocity for a sine displacement are equivalent
to a vanishing weighted sum within each parity. Endpoint positions already vanish. -/
def Closed (N : ℕ) (a : Response) : Prop :=
  ∀ e, ∑ k ∈ Finset.range (N+1), harmonic e k * a e k = 0

/-- Dimensionless external force of the mode, with r=(ωT/π)². -/
def force (r : ℝ) (a : Response) (e : Bool) (k : ℕ) : ℝ :=
  (r-(harmonic e k)^2)*a e k

/-- Sum of squared force coefficients in orthonormal sine coordinates. -/
def energy (N : ℕ) (r : ℝ) (a : Response) : ℝ :=
  ∑ e, ∑ k ∈ Finset.range (N+1), (force r a e k)^2

/-- Sine-coefficient inner product of the first force and second displacement.
The diagonal force multiplier also makes this the symmetrized cross phase. -/
def crossPhase (N : ℕ) (r : ℝ) (a b : Response) : ℝ :=
  ∑ e, ∑ k ∈ Finset.range (N+1), force r a e k * b e k

private def signed (r i s : ℝ) := (i^2-r)*(i^2-r+s)

/-- A telescoping majorant for the tail cost of eliminating the leading coefficient. -/
private def budget (even plus : Bool) (k : ℕ) : ℝ :=
  let n := harmonic even (k+1)
  if even then 6/(n^2-1) else if plus then 4/(n^2-1) else 3/(n^2-4)

private def remainder (even plus : Bool) (k : ℕ) : ℝ :=
  let n := harmonic even (k+1)
  if even then 3/(n-1) else if plus then 2/(n-1) else
    (3/4)*(1/(n-2)+1/n)

private theorem budget_pos (e s : Bool) (k : ℕ) : 0 < budget e s k := by
  cases e <;> cases s <;> dsimp [budget,harmonic] <;> push_cast <;> apply div_pos (by norm_num) <;> nlinarith [Nat.cast_nonneg (α:=ℝ) k,sq_nonneg (k:ℝ)]

private theorem budget_total (e s : Bool) (N : ℕ) : ∑ k ∈ Finset.range N, budget e s k ≤ 1 := by
  have step (k : ℕ) : budget e s k = remainder e s k - remainder e s (k+1) := by
    cases e <;> cases s <;> dsimp [budget,remainder,harmonic] <;> push_cast <;>
      field_simp (disch := nlinarith [sq_nonneg (k:ℝ),Nat.cast_nonneg (α:=ℝ) k]) <;> ring
  have tel : ∑ k ∈ Finset.range N, budget e s k = remainder e s 0 - remainder e s N := by
    induction N with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ,ih,step]; ring
  have init : remainder e s 0 = 1 := by cases e <;> cases s <;> norm_num [remainder,harmonic]
  have pos : 0 ≤ remainder e s N := by
    cases e <;> cases s <;> dsimp [remainder,harmonic] <;> push_cast <;> ring_nf <;> positivity
  rw [tel,init]; linarith

private theorem tail_cost (e s : Bool) (r : ℝ) (hr : 0 ≤ r) (hr' : r ≤ 9/4) (k : ℕ) :
    let i := harmonic e 0
    let n := harmonic e (k+1)
    let u := if s then (4:ℝ) else -4
    (-signed r i u)*n^2 ≤ i^2 * budget e s k * signed r n u := by
  dsimp only
  have hn : (0:ℝ) ≤ k := by positivity
  have h0 : harmonic e 0 = (if e then 2 else 1) := by simp [harmonic]
  rw [h0]
  cases e <;> cases s
  · let n := harmonic false (k+1)
    have h : 9 ≤ n^2 := by dsimp [n,harmonic]; push_cast; nlinarith [sq_nonneg (k:ℝ)]
    change -(signed r 1 (-4))*n^2 ≤ 1^2 * (3/(n^2-4)) * signed r n (-4)
    field_simp [show 0 < n^2-4 by linarith]
    unfold signed
    nlinarith [mul_nonneg hr (mul_nonneg (show 0 ≤ n^2-9 by linarith)
      (show 0 ≤ (2+r)*n^2+4*r+4 by positivity)),mul_nonneg hr (sq_nonneg (n^2-9)),
      mul_nonneg (sq_nonneg r) (mul_nonneg (show 0 ≤ n^2-4 by linarith) (sq_nonneg n))]
  · let n := harmonic false (k+1)
    have h : 9 ≤ n^2 := by dsimp [n,harmonic]; push_cast; nlinarith [sq_nonneg (k:ℝ)]
    change -(signed r 1 4)*n^2 ≤ 1^2 * (4/(n^2-1)) * signed r n 4
    have hc : -signed r 1 4 ≤ 55/16 := by unfold signed; nlinarith [mul_nonneg (sub_nonneg.mpr hr') (show 0 ≤ 15/4-r by linarith)]
    calc
      _ ≤ (55/16)*n^2 := mul_le_mul_of_nonneg_right hc (sq_nonneg _)
      _ ≤ _ := by
        have hprod : (n^2-9/4)*(n^2-9/4+4) ≤ signed r n 4 :=
          mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
        field_simp [show 0 < n^2-1 by linarith]
        nlinarith [mul_nonneg (show 0 ≤ n^2-9 by linarith) (show 0 ≤ n^2+9 by positivity)]
  · let n := harmonic true (k+1)
    have h : 16 ≤ n^2 := by dsimp [n,harmonic]; push_cast; nlinarith [sq_nonneg (k:ℝ)]
    change -(signed r 2 (-4))*n^2 ≤ 2^2 * (6/(n^2-1)) * signed r n (-4)
    have hc : -signed r 2 (-4) ≤ 4 := by unfold signed; nlinarith [sq_nonneg (r-2)]
    calc
      _ ≤ 4*n^2 := mul_le_mul_of_nonneg_right hc (sq_nonneg _)
      _ ≤ _ := by
        have hprod : (n^2-9/4)*(n^2-9/4-4) ≤ signed r n (-4) :=
          mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
        field_simp [show 0 < n^2-1 by linarith]
        nlinarith [mul_nonneg (show 0 ≤ n^2-16 by linarith) (show 0 ≤ n^2+16 by positivity)]
  · let n := harmonic true (k+1)
    have h : 16 ≤ n^2 := by dsimp [n,harmonic]; push_cast; nlinarith [sq_nonneg (k:ℝ)]
    change -(signed r 2 4)*n^2 ≤ 2^2 * (6/(n^2-1)) * signed r n 4
    have hbase : 0 ≤ signed r 2 4 := mul_nonneg (by norm_num;linarith) (by norm_num;linarith)
    have htail : 0 ≤ signed r n 4 := mul_nonneg (by linarith) (by linarith)
    exact le_trans (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hbase) (sq_nonneg _))
      (mul_nonneg (mul_nonneg (sq_nonneg _) (div_nonneg (by norm_num) (by linarith))) htail)

private theorem parity_pos (N : ℕ) (r : ℝ) (hr : 0 ≤ r) (hr' : r ≤ 9/4) (a : Response)
    (ha : Closed N a) (e s : Bool) :
    0 ≤ ∑ k ∈ Finset.range (N+1), signed r (harmonic e k) (if s then 4 else -4) * (a e k)^2 := by
  let i := harmonic e 0
  let n (k : ℕ) := harmonic e (k+1)
  let u : ℝ := if s then 4 else -4
  let B := signed r i u
  let C (k : ℕ) := signed r (n k) u
  let c (k : ℕ) := a e (k+1)
  have hi : 0 < i := by cases e <;> norm_num [i,harmonic]
  have hC (k : ℕ) : 0 ≤ C k := by
    have hn : 9 ≤ (n k)^2 := by cases e <;> simp [n,harmonic] <;> nlinarith [sq_nonneg (k:ℝ),Nat.cast_nonneg (α:=ℝ) k]
    cases s <;> exact mul_nonneg (by linarith) (by dsimp [u]; linarith)
  have hcl := ha e
  rw [Finset.sum_range_succ'] at hcl ⊢
  change (∑ k ∈ Finset.range N, n k * c k) + i*a e 0 = 0 at hcl
  change 0 ≤ (∑ k ∈ Finset.range N, C k*(c k)^2) + B*(a e 0)^2
  have hsum : 0 ≤ ∑ k ∈ Finset.range N, C k*(c k)^2 :=
    Finset.sum_nonneg fun k _ => mul_nonneg (hC k) (sq_nonneg _)
  by_cases hb : 0 ≤ B
  · exact add_nonneg hsum (mul_nonneg hb (sq_nonneg _))
  · let w := budget e s
    have hcs := Finset.sq_sum_div_le_sum_sq_div (Finset.range N)
      (fun k => n k * c k) (g := w) (fun k _ => budget_pos e s k)
    have hs : (∑ k ∈ Finset.range N, n k*c k)^2 ≤ ∑ k ∈ Finset.range N, (n k*c k)^2/w k := by
      by_cases hn : N=0
      · subst N; simp
      · have hw : 0 < ∑ k ∈ Finset.range N, w k := Finset.sum_pos
          (fun k _ => budget_pos e s k) (by simpa using hn)
        have hh := (div_le_iff₀ hw).mp hcs
        exact hh.trans (mul_le_of_le_one_right (Finset.sum_nonneg fun k _ =>
          div_nonneg (sq_nonneg _) (budget_pos e s k).le) (budget_total e s N))
    have step (k : ℕ) : -B*((n k*c k)^2/w k) ≤ i^2*(C k*c k^2) := by
      rw [← mul_div_assoc,div_le_iff₀ (budget_pos e s k)]
      have h := mul_le_mul_of_nonneg_right (tail_cost e s r hr hr' k) (sq_nonneg (c k))
      change -B*(n k)^2 * (c k)^2 ≤ i^2*w k*C k*(c k)^2 at h
      nlinarith only [h]
    have last := (mul_le_mul_of_nonneg_left hs (neg_nonneg.mpr (le_of_not_ge hb))).trans
      (by simpa only [Finset.mul_sum] using Finset.sum_le_sum (fun k (_ : k∈Finset.range N) => step k))
    rw [show (∑ k ∈ Finset.range N,n k*c k) = -(i*a e 0) by linarith] at last
    rw [← Finset.mul_sum] at last
    have hpos : 0 ≤ i^2 * ((∑ k ∈ Finset.range N,C k*c k^2)+B*(a e 0)^2) := by nlinarith only [last]
    exact nonneg_of_mul_nonneg_right hpos (sq_pos_of_pos hi)

private theorem self_bound (N : ℕ) (r : ℝ) (hr : 0 ≤ r) (hr' : r ≤ 9/4) (a : Response)
    (ha : Closed N a) : |4*crossPhase N r a a| ≤ energy N r a := by
  apply abs_le.mpr
  have h (s : Bool) := Finset.sum_nonneg (s := (Finset.univ : Finset Bool))
    (fun e _ => parity_pos N r hr hr' a ha e s)
  have eq (s : Bool) : energy N r a - (if s then 4 else -4)*crossPhase N r a a =
      ∑ e, ∑ k ∈ Finset.range (N+1), signed r (harmonic e k) (if s then 4 else -4)*(a e k)^2 := by
    unfold energy crossPhase force signed
    simp only [Finset.mul_sum,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro e _
    apply Finset.sum_congr rfl; intro k _
    ring
  have hp := h true
  have hm := h false
  rw [← eq] at hp hm
  simp at hp hm
  constructor <;> linarith

private theorem pair_bound (N : ℕ) (r : ℝ) (hr : 0 ≤ r) (hr' : r ≤ 9/4) (a b : Response)
    (ha : Closed N a) (hb : Closed N b) :
    |8*crossPhase N r a b| ≤ energy N r a + energy N r b := by
  let u : Response := fun e k => a e k + b e k
  let v : Response := fun e k => a e k - b e k
  have hu : Closed N u := by intro e; simp [u,mul_add,Finset.sum_add_distrib,ha e,hb e]
  have hv : Closed N v := by intro e; simp [v,mul_sub,Finset.sum_sub_distrib,ha e,hb e]
  have Eu : energy N r u + energy N r v = 2*(energy N r a+energy N r b) := by
    unfold energy force
    simp only [mul_add,Finset.mul_sum,← Finset.sum_add_distrib,u,v]
    apply Finset.sum_congr rfl; intro e _
    apply Finset.sum_congr rfl; intro k _
    ring
  have eq : crossPhase N r u u - crossPhase N r v v = 4*crossPhase N r a b := by
    unfold crossPhase force
    simp only [u,v,Finset.mul_sum,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro e _
    apply Finset.sum_congr rfl; intro k _
    ring
  have hp := abs_le.mp (self_bound N r hr hr' u hu)
  have hm := abs_le.mp (self_bound N r hr hr' v hv)
  apply abs_le.mpr
  constructor <;> linarith
/-- Truncated odd and even velocity sums, measured before the endpoint correction. -/
def velocity (N : ℕ) (a : Response) (e : Bool) :=
  ∑ k ∈ Finset.range (N+1), harmonic e k * a e k

private def correct (N : ℕ) (a : Response) : Response := fun e k =>
  if k=0 then a e 0 - velocity N a e / harmonic e 0 else a e k

private theorem correction_closes (N : ℕ) (a : Response) : Closed N (correct N a) := by
  intro e
  have hi : harmonic e 0 ≠ 0 := by cases e <;> norm_num [harmonic]
  rw [Finset.sum_range_succ']
  simp only [correct,Nat.succ_ne_zero,ite_false,ite_true,velocity,Finset.sum_range_succ']
  field_simp
  ring

private theorem corrected_limit (a : Response) (e : Bool)
    (h : Tendsto (fun N => velocity N a e) atTop (𝓝 0)) :
    Tendsto (fun N => correct N a e 0) atTop (𝓝 (a e 0)) := by
  simpa [correct] using (tendsto_const_nhds (x := a e 0)).sub (h.div_const (harmonic e 0))

private def headChange (N : ℕ) (r : ℝ) (a b : Response) (e : Bool) :=
  (r-(harmonic e 0)^2)*(correct N a e 0 * correct N b e 0 - a e 0*b e 0)

private theorem corrected_cross (N : ℕ) (r : ℝ) (a b : Response) :
    crossPhase N r (correct N a) (correct N b) =
      crossPhase N r a b + ∑ e, headChange N r a b e := by
  unfold crossPhase
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro e _
  rw [Finset.sum_range_succ',Finset.sum_range_succ']
  simp only [force,correct,Nat.succ_ne_zero,ite_false,ite_true,headChange]
  ring

private theorem corrected_energy (N : ℕ) (r : ℝ) (a : Response) :
    energy N r (correct N a) = energy N r a +
      ∑ e, (r-(harmonic e 0)^2) * headChange N r a a e := by
  unfold energy
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro e _
  rw [Finset.sum_range_succ',Finset.sum_range_succ']
  simp only [force,correct,Nat.succ_ne_zero,ite_false,ite_true,headChange]
  ring

private theorem head_tends (r : ℝ) (a b : Response) (e : Bool)
    (ha : Tendsto (fun N => velocity N a e) atTop (𝓝 0))
    (hb : Tendsto (fun N => velocity N b e) atTop (𝓝 0)) :
    Tendsto (fun N => headChange N r a b e) atTop (𝓝 0) := by
  have h := ((corrected_limit a e ha).mul (corrected_limit b e hb)).sub_const (a e 0*b e 0)
  simpa [headChange] using h.const_mul (r-(harmonic e 0)^2)

/-- For two sine responses closed at both endpoints in the series limit,
convergent force energies and the physical symmetric phase obey the low-frequency bound.
No finite truncation needs to close on its own. -/
private theorem limit_bound (r : ℝ) (hr : 0 ≤ r) (hr' : r ≤ 9/4) (a b : Response)
    (ha : ∀ e, Tendsto (fun N => velocity N a e) atTop (𝓝 0))
    (hb : ∀ e, Tendsto (fun N => velocity N b e) atTop (𝓝 0))
    (A B P : ℝ) (hA : Tendsto (fun N => energy N r a) atTop (𝓝 A))
    (hB : Tendsto (fun N => energy N r b) atTop (𝓝 B))
    (hP : Tendsto (fun N => crossPhase N r a b) atTop (𝓝 P)) :
    |8*P| ≤ A+B := by
  have en (v : Response) (E : ℝ) (he : Tendsto (fun N => energy N r v) atTop (𝓝 E))
      (hv : ∀ e, Tendsto (fun N => velocity N v e) atTop (𝓝 0)) :
      Tendsto (fun N => energy N r (correct N v)) atTop (𝓝 E) := by
    have hd (e : Bool) := (head_tends r v v e (hv e) (hv e)).const_mul (r-(harmonic e 0)^2)
    simpa [corrected_energy] using he.add
      (tendsto_finsetSum Finset.univ (fun e _ => hd e))
  have hPt : Tendsto (fun N => crossPhase N r (correct N a) (correct N b)) atTop (𝓝 P) := by
    simpa [corrected_cross] using hP.add
      (tendsto_finsetSum Finset.univ (fun e _ => head_tends r a b e (ha e) (hb e)))
  exact le_of_tendsto_of_tendsto' (hPt.const_mul 8).abs ((en a A hA ha).add (en b B hB hb))
    (fun N => pair_bound N r hr hr' _ _ (correction_closes N a) (correction_closes N b))

/-- Geometric-mean form of the force budget, including vanishing force energies. -/
theorem closed_cross_phase (r : ℝ) (hr : 0 ≤ r) (hr' : r ≤ 9/4) (a b : Response)
    (ha : ∀ e, Tendsto (fun N => velocity N a e) atTop (𝓝 0))
    (hb : ∀ e, Tendsto (fun N => velocity N b e) atTop (𝓝 0))
    (A B P : ℝ) (hA : Tendsto (fun N => energy N r a) atTop (𝓝 A))
    (hB : Tendsto (fun N => energy N r b) atTop (𝓝 B))
    (hP : Tendsto (fun N => crossPhase N r a b) atTop (𝓝 P)) :
    16*P^2 ≤ A*B := by
  have hq (t : ℝ) : 0 ≤ A*(t*t)+(-8*P)*t+B := by
    let v : Response := fun e k => t*a e k
    have vel (e : Bool) (N : ℕ) : velocity N v e = t*velocity N a e := by
      simp only [velocity,v,Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _; ring
    have en (N : ℕ) : energy N r v = t^2*energy N r a := by
      simp only [energy,force,v,Finset.mul_sum]
      apply Finset.sum_congr rfl; intro e _
      apply Finset.sum_congr rfl; intro k _; ring
    have ph (N : ℕ) : crossPhase N r v b = t*crossPhase N r a b := by
      simp only [crossPhase,force,v,Finset.mul_sum]
      apply Finset.sum_congr rfl; intro e _
      apply Finset.sum_congr rfl; intro k _; ring
    have h := limit_bound r hr hr' v b (fun e => by simpa [vel] using (ha e).const_mul t) hb
      (t^2*A) B (t*P) (by simpa [en] using hA.const_mul (t^2)) hB
      (by simpa [ph] using hP.const_mul t)
    nlinarith only [(abs_le.mp h).2]
  have h := discrim_le_zero hq
  unfold discrim at h
  nlinarith only [h]

end D5.S3.Quantum.Dynamics.ClosedBusLowFrequency
