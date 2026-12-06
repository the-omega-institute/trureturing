/- GID: D5/S3/Entropy/Thermodynamics/ThreeBinUnitaryWork
   generality: G
   mirror-B: D5/B/S3/Entropy/Thermodynamics/ThreeBinUnitaryWork
   mirror-E: none(waiver:infinite-oscillator-levels)
   anchors: []
   utility: none
   digest: Three unconditional thermal jump frequencies bound the interference of two actual oscillator output rows. -/
import Mathlib

noncomputable section
open scoped InnerProductSpace ENNReal
namespace D5.S3.Entropy.Thermodynamics.ThreeBinUnitaryWork
abbrev H := lp (fun _ : ℕ => ℂ) 2
def axis (n : ℕ) (z : ℂ) : H := lp.single 2 n z

/-- A complete orthonormal family of outgoing number states. Its representation is
the inverse of the unitary from the input number basis to those output states. -/
abbrev Drive := HilbertBasis ℕ ℂ H

def Drive.output (U : Drive) (n : ℕ) : H := U n

private theorem Drive.ortho (U : Drive) : Orthonormal ℂ U.output := U.orthonormal

def entry (U : Drive) (n m : ℕ) := ‖U.output n m‖^2

private theorem axis_inner (n : ℕ) (z : ℂ) (v : H) :
    inner ℂ (axis n z) v = star z * v n := by
  rw [axis,lp.inner_single_left]
  simp [RCLike.inner_apply, mul_comm]

private theorem Drive.cols (U : Drive) (m : ℕ) : HasSum (fun n => ‖U.output n m‖^2) 1 := by
  let v := axis m 1
  have h := lp.hasSum_norm (p:=(2:ℝ≥0∞)) (by norm_num) (U.repr v)
  have eqv (i : ℕ) : ‖U.repr v i‖=‖U.output i m‖ := by
    rw [U.repr_apply_apply, ← inner_conj_symm, RCLike.norm_conj]
    simp [v,axis_inner,Drive.output]
  have hn : ‖v‖=1 := by simp [v,axis]
  simpa [eqv, U.repr.norm_map, hn] using h

private theorem strip (v : H) (n : ℕ) :
    ‖v-axis n (v n)‖^2 = ‖v‖^2-‖v n‖^2 := by
  rw [@norm_sub_sq ℂ]
  have he := inner_conj_symm (𝕜:=ℂ) v (axis n (v n))
  rw [axis_inner] at he
  have hn : ‖axis n (v n)‖=‖v n‖ := by simp [axis]
  rw [hn,← he]
  simp [Complex.sq_norm,Complex.normSq_apply]
  ring

private theorem rows (U : Drive) (n : ℕ) : HasSum (entry U n) 1 := by
  have h := lp.hasSum_norm (p:=(2:ℝ≥0∞)) (by norm_num) (U.output n)
  change HasSum (fun m => ‖U.output n m‖^2) 1
  simpa [U.ortho.norm_eq_one] using h

private theorem overlap (U : Drive) : entry U 0 0 * entry U 2 0 ≤
    (Real.sqrt (1-entry U 0 0-entry U 0 1) + ‖U.output 2 1‖)^2 := by
  let v := U.output 0
  let w := U.output 2
  let rem := v-axis 0 (v 0)-axis 1 (v 1)
  have h0 : v 1 = (v-axis 0 (v 0)) 1 := by simp [axis,lp.single_apply]
  have hrem : ‖rem‖^2=1-entry U 0 0-entry U 0 1 := by
    change ‖v-axis 0 (v 0)-axis 1 (v 1)‖^2=_
    conv_lhs => enter [1,1,2,2]; rw [h0]
    rw [strip, strip, ← h0, U.ortho.norm_eq_one]
    simp [v,entry]
  have hw : ‖w‖ = 1 := U.ortho.norm_eq_one _
  have ho : inner ℂ v w=0 := U.ortho.inner_eq_zero (by decide : (0:ℕ)≠2)
  have hsum : star (v 0)*w 0=-(inner ℂ rem w +star (v 1)*w 1) := by
    simp [rem,axis_inner,ho]
  have he1 : ‖v 1‖ ≤ 1 := by
    have := (rows U 0).summable.le_tsum 1 (fun n _ => sq_nonneg _)
    rw [(rows U 0).tsum_eq] at this
    change ‖v 1‖^2 ≤ 1 at this
    nlinarith [norm_nonneg (v 1)]
  have hle := norm_add_le (inner ℂ rem w) (star (v 1)*w 1)
  rw [← norm_neg, ← hsum, norm_mul, norm_star] at hle
  rw [norm_mul,norm_star] at hle
  have hcs := norm_inner_le_norm (𝕜:=ℂ) rem w
  rw [hw,mul_one] at hcs
  have hr : Real.sqrt (1-entry U 0 0-entry U 0 1)=‖rem‖ := by
    rw [← hrem, Real.sqrt_sq (norm_nonneg _)]
  rw [hr]
  have hfin : ‖v 0‖*‖w 0‖ ≤ ‖rem‖ + ‖w 1‖ := by
    linarith [mul_le_mul_of_nonneg_right he1 (norm_nonneg (w 1))]
  change ‖v 0‖^2 * ‖w 0‖^2 ≤ (‖rem‖+‖w 1‖)^2
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by positivity) hfin 2

private theorem enc_le (U : Drive) (n m : ℕ) : entry U n m ≤ 1 := by
  rw [← (rows U n).tsum_eq]
  exact (rows U n).summable.le_tsum m (fun _ _ => sq_nonneg _)

private theorem subset_le {f : ℕ → ℝ} (h : HasSum f 1) (hn : ∀ n, 0≤f n) (s : Finset ℕ) :
    ∑ i ∈ s, f i ≤ 1 := by
  rw [← h.tsum_eq]
  exact h.summable.sum_le_tsum _ (fun i _ => hn i)

private def good (n : ℕ) : Finset ℕ := {n,n+1} ∪ (if n<2 then ∅ else {n-2})
private def pre (m : ℕ) : Finset ℕ := {m,m+2} ∪ (if m=0 then ∅ else {m-1})

structure Gibbs where
  q : ℝ
  pos : 0 < q
  lt_one : q < 1

variable (g : Gibbs)
private def p (n : ℕ) : ℝ := (1-g.q)*g.q^n
private theorem p_pos (n : ℕ) : 0 < p g n :=
  mul_pos (sub_pos.mpr g.lt_one) (pow_pos g.pos _)

private theorem prob : HasSum (p g) 1 := by
  convert (hasSum_geometric_of_lt_one g.pos.le g.lt_one).mul_left (1-g.q) using 1
  · rfl
  · field_simp [sub_ne_zero.mpr g.lt_one.ne']

private def diag (U : Drive) (n : ℕ) := p g n * entry U n n
private def step (U : Drive) (n : ℕ) := p g n * entry U n (n+1)
private def back (U : Drive) (n : ℕ) := p g (n+2) * entry U (n+2) n

/-- The three probabilities for a zero, one-quantum upward and two-quantum downward jump. -/
def bins (U : Drive) : ℝ × ℝ × ℝ := (∑' n, diag g U n, ∑' n, step g U n, ∑' n, back g U n)

private theorem sc (U : Drive) (i j : ℕ → ℕ) :
    Summable (fun n => p g n * entry U (i n) (j n)) := by
  apply Summable.of_nonneg_of_le (fun n => mul_nonneg (p_pos _ _).le (sq_nonneg _)) _ (prob g).summable
  intro n
  exact mul_le_of_le_one_right (p_pos _ _).le (enc_le U _ _)

private theorem deltas (U : Drive) (n : ℕ) :
    (∑ j ∈ good n, entry U n j) = entry U n n + entry U n (n+1) +
      (if n<2 then 0 else entry U n (n-2)) := by
  by_cases h : n<2
  · simp [good,h]
  · simp [good,h,Finset.union_singleton, show n-2≠n by omega,
      show n-2≠n+1 by omega]; ring

private theorem priors (U : Drive) (n : ℕ) :
    (∑ i ∈ pre n, entry U i n) = entry U n n + entry U (n+2) n +
      (if n=0 then 0 else entry U (n-1) n) := by
  by_cases h : n=0
  · subst n; norm_num [pre]
  · simp [pre,h,Finset.union_singleton,show n-1≠n by omega,
      show n-1≠n+2 by omega]; ring

private theorem gshift (n k : ℕ) : p g (n+k) = p g n * g.q^k := by
  simp [p,pow_add]; ring

private theorem pushed {f g : ℕ → ℝ} {a : ℝ} (k : ℕ) (h : HasSum f a)
    (hz : ∀ n, n<k → g n=0) (hs : ∀ n, g (n+k)=f n) : HasSum g a := by
  have ht : HasSum (fun n => g (n+k)) a := by simpa only [hs] using h
  apply (hasSum_nat_add_iff' k).mp
  simpa [Finset.sum_eq_zero (fun i hi => hz i (Finset.mem_range.mp hi))] using ht

private theorem losses (U : Drive) :
    let (x,y,z) := bins g U
    HasSum (fun n => p g n*(1-∑ m ∈ good n, entry U n m)) (1-x-y-z) ∧
    HasSum (fun m => p g m*(1-∑ n ∈ pre m, entry U n m)) (1-x-g.q*y-z/g.q^2) := by
  dsimp only [bins]
  have d := (sc g U id id).hasSum
  change HasSum (diag g U) _ at d
  have e := (sc g U id (fun n => n+1)).hasSum
  change HasSum (step g U) _ at e
  have ebb : Summable (back g U) := by
    convert (sc g U (fun n => n+2) id).mul_left (g.q^2) using 1
    funext n; simp [back,gshift]; ring
  have b := ebb.hasSum
  have shiftb := pushed (g:=fun n => p g n*(if n<2 then 0 else entry U n (n-2))) 2 b
    (by intro n hn; simp [hn]) (by intro n; simp [back])
  have shifte := pushed (g:=fun n => p g n*(if n=0 then 0 else entry U (n-1) n)) 1 (e.mul_left g.q)
    (by intro n hn
        have hn0 : n=0 := by omega
        simp [hn0])
    (by intro n; simp [step,gshift]; ring)
  constructor
  · convert (((prob g).sub d).sub e).sub shiftb using 1
    · funext n; by_cases h:n<2 <;> simp [deltas,diag,step,h] <;> ring
    · rfl
  · convert (((prob g).sub d).sub shifte).sub (b.div_const (g.q^2)) using 1
    · funext n
      simp only [priors,diag,back,gshift]
      field_simp [g.pos.ne']
      ring
    · rfl

private theorem diag_bound (U : Drive) :
    (bins g U).1 ≤ p g 0 * entry U 0 0 + p g 1 * entry U 1 1 + p g 2 * entry U 2 2 + g.q^3 := by
  have hs : Summable (diag g U) := sc g U id id
  have ht := hs.sum_add_tsum_nat_add 3
  have ss := (summable_nat_add_iff 3).mpr hs
  have h := ss.tsum_le_tsum (g:=fun n => p g n*g.q^3)
    (fun n => by
      dsimp [diag]
      rw [gshift]
      exact mul_le_of_le_one_right (mul_nonneg (p_pos _ _).le (pow_nonneg g.pos.le _)) (enc_le U _ _))
    ((prob g).summable.mul_right _)
  rw [((prob g).mul_right _).tsum_eq, one_mul] at h
  change (∑' n, diag g U n) ≤ _
  rw [← ht]
  simpa only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,diag] using add_le_add_right h
    (p g 0*entry U 0 0+p g 1*entry U 1 1+p g 2*entry U 2 2)

private theorem colpair (U : Drive) : entry U 0 1 + entry U 1 1 ≤ 1 := by
  have h := subset_le (U.cols 1) (fun _ => sq_nonneg _) {0,1}
  simpa [entry] using h

private theorem rowpair (U : Drive) : entry U 2 0 + entry U 2 2 ≤ 1 := by
  simpa using subset_le (rows U 2) (fun _ => sq_nonneg _) {0,2}

private theorem local_probes (U : Drive) :
    let (x,y,z) := bins g U
    let q := g.q
    let L := 1-x-y-z
    let R := 1-x-q*y-z/q^2
    let a := entry U 0 0
    let c := entry U 2 0
    (1-q)*q^2*(a*c)≤(1+q^2)*L ∧ (1-q)*a≤x ∧ 1-q-R-(1-q)*a≤(1-q)*c ∧
      x≤q^3+(1-q^3)*a+q*L+q^2*R := by
  obtain ⟨hf,hr⟩ := losses g U
  let x := (bins g U).1
  let y := (bins g U).2.1
  let z := (bins g U).2.2
  let q := g.q
  let L := 1-x-y-z
  let R := 1-x-q*y-z/q^2
  let a := entry U 0 0
  let c := entry U 2 0
  have hq : 0<q := g.pos
  have hp : 0≤1-q := (sub_pos.mpr g.lt_one).le
  have fn n : 0 ≤ p g n*(1-∑ m ∈ good n, entry U n m) :=
    mul_nonneg (p_pos _ _).le (sub_nonneg.mpr (subset_le (rows U n) (fun _ => sq_nonneg _) _))
  have rn n : 0 ≤ p g n*(1-∑ m ∈ pre n, entry U m n) :=
    mul_nonneg (p_pos _ _).le (sub_nonneg.mpr (subset_le (U.cols n) (fun _ => sq_nonneg _) _))
  have f0 := le_hasSum hf 0 (fun n _ => fn n)
  have r0 := le_hasSum hr 0 (fun n _ => rn n)
  have ff := hf.summable.sum_le_tsum {0,2} (fun n _ => fn n)
  rw [hf.tsum_eq] at ff
  change p g 0* _ ≤ L at f0
  change p g 0* _ ≤ R at r0
  change _ ≤ L at ff
  norm_num [good,p,pre] at f0 r0 ff
  change (1-q)*(1-(a+entry U 0 1))≤L at f0
  change (1-q)*(1-(a+c))≤R at r0
  let b := entry U 0 1
  let s := Real.sqrt (1-a-b)
  let v := ‖U.output 2 1‖
  have f20 : v^2 ≤ 1-(entry U 2 2+(entry U 2 3+c)) := by
    have hh := subset_le (rows U 2) (fun _ => sq_nonneg _) {0,1,2,3}
    norm_num at hh
    change entry U 2 1 ≤ 1-(entry U 2 2+(entry U 2 3+entry U 2 0))
    linarith
  have s2 : s^2=1-a-b := by
    apply Real.sq_sqrt
    have hh := subset_le (rows U 0) (fun _ => sq_nonneg _) {0,1}
    norm_num at hh
    dsimp [a,b]; linarith
  have ff' : (1-q)*(s^2+q^2*v^2) ≤ L := by
    have sub := mul_le_mul_of_nonneg_left f20 (mul_nonneg hp (sq_nonneg q))
    change (1-q)*(1-(a+b))+((1-q)*q^2)*(1-(entry U 2 2+(entry U 2 3+c))) ≤ L at ff
    rw [s2]; nlinarith only [sub,ff]
  have ov : a*c≤(s+v)^2 := overlap U
  have loc : (1-q)*q^2*(a*c)≤(1+q^2)*L := by
    have cs : q^2*(s+v)^2≤(1+q^2)*(s^2+q^2*v^2) := by nlinarith only [sq_nonneg (s-q^2*v)]
    have A := mul_le_mul_of_nonneg_left ov (mul_nonneg hp (sq_nonneg q))
    have B := mul_le_mul_of_nonneg_left cs hp
    have C := mul_le_mul_of_nonneg_left ff' (show 0≤1+q^2 by positivity)
    nlinarith only [A,B,C]
  have ax : (1-q)*a ≤ x := by
    have h := (sc g U id id).le_tsum 0 (fun _ _ => mul_nonneg (p_pos _ _).le (sq_nonneg _))
    change p g 0*a ≤ x at h
    simpa [p,q] using h
  have bx : (1-q)*entry U 1 1 ≤ (1-q)*a+L := by
    have hh := mul_le_mul_of_nonneg_left (colpair U) hp
    nlinarith only [hh,f0]
  have cx : (1-q)*entry U 2 2 ≤ (1-q)*a+R := by
    have hh := mul_le_mul_of_nonneg_left (rowpair U) hp
    change (1-q)*(c+_)≤_ at hh
    nlinarith only [hh,r0]
  have dx := diag_bound g U
  change x≤(1-q)*q^0*a+(1-q)*q^1*entry U 1 1+(1-q)*q^2*entry U 2 2+q^3 at dx
  refine ⟨loc,ax,?_,?_⟩
  · change 1-q-R-(1-q)*a≤(1-q)*c
    linarith only [r0]
  · change x≤q^3+(1-q^3)*a+q*L+q^2*R
    nlinarith only [dx,mul_le_mul_of_nonneg_left bx hq.le,mul_le_mul_of_nonneg_left cx (sq_nonneg q)]

/-- A necessary consistency check on measured unconditional frequencies. -/
def Consistent (t : ℝ × ℝ × ℝ) : Prop :=
    let (x,y,z) := t
    let q := g.q
    let L := 1-x-y-z
    let R := 1-x-q*y-z/q^2
    q^2 * (max 0 (x-q^3-q*L-q^2*R) * max 0 (1-q-R-x)) ≤ (1-q^3)*(1+q^2)*L

/-- Every three-bin readout produced by one oscillator unitary satisfies the consistency check. -/
theorem three_bin_bound (t : ℝ × ℝ × ℝ) (realized : ∃ U : Drive, bins g U = t) :
    Consistent g t := by
  obtain ⟨U,rfl⟩ := realized
  let x := (bins g U).1
  let y := (bins g U).2.1
  let z := (bins g U).2.2
  let q := g.q
  let L := 1-x-y-z
  let R := 1-x-q*y-z/q^2
  let a := entry U 0 0
  let c := entry U 2 0
  obtain ⟨ac,ax,cl,xu⟩ := local_probes g U
  change (1-q)*q^2*(a*c)≤(1+q^2)*L at ac
  change (1-q)*a≤x at ax
  change 1-q-R-(1-q)*a≤(1-q)*c at cl
  change x≤q^3+(1-q^3)*a+q*L+q^2*R at xu
  change q^2 * (max 0 (x-q^3-q*L-q^2*R)*max 0 (1-q-R-x)) ≤ (1-q^3)*(1+q^2)*L
  have hp : 0≤1-q^3 := sub_nonneg.mpr (pow_le_one₀ g.pos.le g.lt_one.le)
  have ha := mul_nonneg hp (show 0≤a from sq_nonneg _)
  have h1 : max 0 (x-q^3-q*L-q^2*R)≤(1-q^3)*a := max_le ha (by linarith only [xu])
  have h2 : max 0 (1-q-R-x)≤(1-q)*c :=
    max_le (mul_nonneg (sub_nonneg.mpr g.lt_one.le) (sq_nonneg _)) (by linarith only [ax,cl])
  have h := mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (le_max_left _ _) ha) (sq_nonneg q)
  nlinarith only [h,mul_le_mul_of_nonneg_left ac hp]

end D5.S3.Entropy.Thermodynamics.ThreeBinUnitaryWork
