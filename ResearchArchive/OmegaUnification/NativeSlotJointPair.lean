import NativeSlotLocalOpt
namespace NativeSlotJointPair
open Real Filter NativeSlotEighteen NativeSlotScalarCode NativeSlotDirectional
open NativeSlotIsolatedHit NativeSlotCycle NativeSlotProjectedCorner NativeSlotDecoder
open NativeSlotFiniteProbe NativeSlotHeightLaw NativeSlotRobustHit
open scoped Topology
noncomputable section
set_option maxHeartbeats 4000000

def M := floorSignal (log 2)
def A (k : Fin 18) : ℤ := (-1:ℤ)^k.val * k.val
def C (k : Fin 18) : ℤ := (-1:ℤ)^k.val * (17-k.val)

theorem spacing : ∀ i j : Fin 18, i ≠ j →
    2 ≤ |A i-A j| ∨ 2 ≤ |C i-C j| := by decide
theorem emptyGap : ∀ i : Fin 18, 2 ≤ |A i| ∨ 2 ≤ |C i| := by decide

def close (x : ℝ) (i : ℤ) := |x-M/18*i| < M/18
def decode (x z : ℝ) (k : Fin 18) := close x (A k) ∧ close z (C k)

theorem gap {x : ℝ} {i j : ℤ} (a : close x i) (b : close x j) : |i-j| < 2 := by
  have p : 0 < M/18 := by unfold M floorSignal; positivity
  have l : |(i:ℝ)-j| < 2 := by
    unfold close at a b
    rw [abs_lt] at a b ⊢
    constructor <;> apply lt_of_mul_lt_mul_left _ p.le <;> linarith
  exact_mod_cast l

theorem onlyTwo (y h B : ℝ) (v : Valid B y h) (cap : B < log 3)
    (i : Fin 18) (hit : Hit y h i) : y+i.val*h = log 2 := by
  obtain ⟨m,e,_⟩ := hit
  have j : (i.val:ℝ) ≤ 17 := by exact_mod_cast (show i.val ≤ 17 by omega)
  have a : 1 < exp (y+i.val*h) := one_lt_exp_iff.mpr (by
    have := v.1
    have := v.2.1
    positivity)
  have b : exp (y+i.val*h) < 3 := by
    rw [← lt_log_iff_exp_lt (by norm_num : (0:ℝ)<3)]
    nlinarith [v.2.1,v.2.2]
  rw [e] at a b
  have l : 1 < m := by exact_mod_cast a
  have u : m < 3 := by exact_mod_cast b
  rw [show m = 2 by omega] at e
  rw [← log_exp (y+i.val*h),e]
  norm_num

theorem code (y h B : ℝ) (v : Valid B y h) (cap : B < log 3)
    (i : Fin 18) (hit : Hit y h i) :
    readings y h 0 = M/18*A i ∧ readings y h 17 = M/18*C i := by
  have l (j : Fin 18) (ne : j ≠ i) : atom (y+j.val*h) = 0 := by
    by_contra nz
    have eq := (onlyTwo y h B v cap j ((support y h j).mp nz)).trans
      (onlyTwo y h B v cap i hit).symm
    apply ne
    apply Fin.ext
    exact_mod_cast mul_right_cancel₀ v.2.1.ne' (add_left_cancel eq)
  have f (t : ℝ) : scan y h t = M*|(i.val:ℝ)-t| * alt i/18 := by
    unfold scan
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _) (fun j _ n => by rw [l j n]; ring),
      onlyTwo y h B v cap i hit,show atom (log 2) = M by simpa [M,floorSignal] using dyadic 0]
  have j : (i.val:ℝ) ≤ 17 := by exact_mod_cast (show i.val ≤ 17 by omega)
  norm_num [readings,f,A,C,alt,abs_of_nonpos (sub_nonpos.mpr j)]
  constructor <;> ring

theorem correct (y h B x z : ℝ) (v : Valid B y h) (cap : B < log 3)
    (a : |x-readings y h 0| < M/18) (b : |z-readings y h 17| < M/18)
    (k : Fin 18) : decode x z k ↔ Hit y h k := by
  constructor
  · rintro ⟨l,r⟩
    by_cases h0 : ∃ i, Hit y h i
    · obtain ⟨i,hi⟩ := h0
      obtain ⟨u,w⟩ := code y h B v cap i hi
      rw [u] at a
      rw [w] at b
      by_contra n
      rcases spacing k i (by rintro rfl; contradiction) with s|s
      · exact (gap l a).not_ge s
      exact (gap r b).not_ge s
    have empty (i : Fin 18) : atom (y+i.val*h) = 0 := by
      by_contra n
      exact h0 ⟨i,(support y h i).mp n⟩
    have zero : readings y h = 0 := by funext i; simp [readings,scan,empty]
    rw [zero] at a b
    have u := gap l (show close x 0 by simpa [close] using a)
    have w := gap r (show close z 0 by simpa [close] using b)
    simp only [sub_zero] at u w
    exact False.elim ((emptyGap k).elim u.not_ge w.not_ge)
  intro t
  obtain ⟨l,r⟩ := code y h B v cap k t
  rw [l] at a
  rw [r] at b
  exact ⟨a,b⟩

theorem recover (rh : RiemannHypothesis) (B y h r : ℝ) (v : Valid B y h)
    (cap : B < log 3) (q : 0 ≤ r) (m : r < M/72) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ (c : ℝ) (u w : Vec), |c-full y h| ≤ r*t →
      (∀ i, |u i-traceAt y h i t| ≤ r*t) → (∀ i, |w i-traceAt y h i (-t)| ≤ r*t) →
      ∀ k, decode (NativeSlotRawProbe.raw t c u w 0) (NativeSlotRawProbe.raw t c u w 17) k ↔
        Hit y h k := by
  filter_upwards [Metric.tendsto_nhds.mp (limit rh y h v.1 v.2.1) (M/18-4*r)
    (by linarith),self_mem_nhdsWithin] with t ht pt
  change 0 < t at pt
  intro c u w a b d
  have l := NativeSlotRawProbe.bound y h t c (r*t) u w pt (by positivity) a b d
  rw [← mul_assoc,mul_div_cancel_right₀ _ pt.ne'] at l
  have tri := dist_triangle (NativeSlotRawProbe.raw t c u w) (probe y h t) (readings y h)
  simp only [dist_eq_norm] at ht tri
  have j (i : Fin 18) : |NativeSlotRawProbe.raw t c u w i-readings y h i| < M/18 := by
    have f := norm_le_pi_norm (NativeSlotRawProbe.raw t c u w - readings y h) i
    rw [Pi.sub_apply,Real.norm_eq_abs] at f
    linarith
  exact correct y h B _ _ v cap (j 0) (j 17)

theorem five (rh : RiemannHypothesis) (B y h r : ℝ) (v : Valid B y h)
    (cap : B < log 3) (q : 0 ≤ r) (m : r < M/72) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ c a b d e : ℝ, |c-full y h| ≤ r*t →
      |a-traceAt y h 0 t| ≤ r*t → |b-traceAt y h 0 (-t)| ≤ r*t →
      |d-traceAt y h 17 t| ≤ r*t → |e-traceAt y h 17 (-t)| ≤ r*t →
      ∀ k, decode ((a+b-2*c)/t) ((d+e-2*c)/t) k ↔ Hit y h k := by
  filter_upwards [recover rh B y h r v cap q m,self_mem_nhdsWithin] with t ok pt
  intro c a b d e hc ha hb hd he
  let fill (s l u : ℝ) : Vec := fun i =>
    if i = 0 then l else if i = 17 then u else traceAt y h i s
  have bound (s l u : ℝ) (p : |l-traceAt y h 0 s| ≤ r*t)
      (w : |u-traceAt y h 17 s| ≤ r*t) (i : Fin 18) :
      |fill s l u i-traceAt y h i s| ≤ r*t := by
    unfold fill
    split_ifs with z z
    · subst i; exact p
    · subst i; exact w
    · simpa using mul_nonneg q (le_of_lt (show 0 < t from pt))
  simpa [NativeSlotRawProbe.raw,fill] using
    ok c (fill t a d) (fill (-t) b e) hc (bound _ _ _ ha hd) (bound _ _ _ hb he)

theorem localBarrier (rh : RiemannHypothesis) (B r : ℝ) (lo : log 2 < B)
    (big : M/144 < r) : ¬∃ D, NativeSlotLocalOpt.Good B r D := by
  rintro ⟨D,g⟩
  have p : 0 < M := by unfold M floorSignal; positivity
  have h := NativeSlotLocalOpt.upper rh B r 0 (by simpa [NativeSlotDyadicRule.base])
    (by linarith) D g
  exact big.not_ge (by simpa [M,NativeSlotDyadicRule.base] using h)

#print axioms five
#print axioms localBarrier
end
end NativeSlotJointPair
