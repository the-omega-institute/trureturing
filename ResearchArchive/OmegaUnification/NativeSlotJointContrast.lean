import NativeSlotJointPair
namespace NativeSlotJointContrast
open Real Filter NativeSlotEighteen NativeSlotScalarCode NativeSlotDirectional
open NativeSlotIsolatedHit NativeSlotProjectedCorner NativeSlotDecoder
open NativeSlotFiniteProbe NativeSlotHeightLaw NativeSlotRobustHit
open NativeSlotJointPair (A C M code)
open scoped Topology
noncomputable section
set_option maxHeartbeats 4000000

def S (i : Fin 18) := A i + C i
def D (i : Fin 18) := A i - C i

theorem spacing : ∀ i j : Fin 18, i ≠ j →
    8 ≤ |S i-S j| ∨ 4 ≤ |D i-D j| := by decide
theorem emptyGap : ∀ i : Fin 18, 8 ≤ |S i| := by decide

def near (x : ℝ) (i : ℤ) (r : ℝ) := |x-M/18*i| < M/18*r
def decode (x z : ℝ) (k : Fin 18) := near (x+z) (S k) 4 ∧ near (x-z) (D k) 2

theorem gap {x : ℝ} {i j r : ℤ} (a : near x i r) (b : near x j r) :
    |i-j| < 2*r := by
  have p : 0 < M/18 := by unfold M floorSignal; positivity
  have l : |(i:ℝ)-j| < 2*r := by
    unfold near at a b
    rw [abs_lt] at a b ⊢
    constructor <;> apply lt_of_mul_lt_mul_left _ p.le <;> linarith
  exact_mod_cast l

theorem correct (y h B x z : ℝ) (v : Valid B y h) (cap : B < log 3)
    (a : |x+z-(readings y h 0+readings y h 17)| < M/18*4)
    (b : |x-z-(readings y h 0-readings y h 17)| < M/18*2)
    (k : Fin 18) : decode x z k ↔ Hit y h k := by
  have yes (i : Fin 18) (hi : Hit y h i) : decode x z i := by
    obtain ⟨u,w⟩ := code y h B v cap i hi
    rw [u,w,← mul_add] at a
    rw [u,w,← mul_sub] at b
    simpa [decode,near,S,D] using And.intro a b
  refine ⟨?_,yes k⟩
  rintro ⟨l,r⟩
  by_cases h0 : ∃ i, Hit y h i
  · obtain ⟨i,hi⟩ := h0
    obtain ⟨u,w⟩ := yes i hi
    by_contra n
    rcases spacing k i (by rintro rfl; contradiction) with s|s
    · exact (gap (r := 4) l u).not_ge s
    exact (gap (r := 2) r w).not_ge s
  have empty (i : Fin 18) : atom (y+i.val*h) = 0 := by
    by_contra n
    exact h0 ⟨i,(support y h i).mp n⟩
  have zero : readings y h = 0 := by funext i; simp [readings,scan,empty]
  rw [zero] at a
  have u := gap (r := 4) l (show near (x+z) 0 4 by simpa [near] using a)
  rw [sub_zero] at u
  exact False.elim (u.not_ge (emptyGap k))
theorem recover (rh : RiemannHypothesis) (B y h r : ℝ) (v : Valid B y h)
    (cap : B < log 3) (q : 0 ≤ r) (m : r < M/36) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ (c : ℝ) (u w : Vec), |c-full y h| ≤ r*t →
      (∀ i, |u i-traceAt y h i t| ≤ r*t) → (∀ i, |w i-traceAt y h i (-t)| ≤ r*t) →
      ∀ k, decode (NativeSlotRawProbe.raw t c u w 0) (NativeSlotRawProbe.raw t c u w 17) k ↔
        Hit y h k := by
  filter_upwards [Metric.tendsto_nhds.mp (limit rh y h v.1 v.2.1) (M/18-2*r)
    (by linarith),self_mem_nhdsWithin] with t ht pt
  change 0 < t at pt
  intro c u w a b d
  let z := NativeSlotRawProbe.raw t (full y h) u w
  let K := 2*(full y h-c)/t
  have eq (i) : NativeSlotRawProbe.raw t c u w i = z i+K := by
    unfold z K NativeSlotRawProbe.raw
    ring
  have hc : |K| ≤ 2*r := by
    unfold K
    rw [abs_div,abs_of_pos pt,div_le_iff₀ pt,abs_le]
    constructor <;> linarith [abs_le.mp a]
  have l : ‖z-probe y h t‖ ≤ 2*r := by
    rw [pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ 2*r)]
    intro i
    rw [Pi.sub_apply,Real.norm_eq_abs,NativeSlotRawProbe.identity]
    unfold z NativeSlotRawProbe.raw
    rw [← sub_div,abs_div,abs_of_pos pt,div_le_iff₀ pt,abs_le]
    constructor <;> linarith [abs_le.mp (b i),abs_le.mp (d i)]
  have tri := dist_triangle z (probe y h t) (readings y h)
  simp only [dist_eq_norm] at ht tri
  have j (i : Fin 18) : |z i-readings y h i| < M/18 := by
    have f := norm_le_pi_norm (z-readings y h) i
    rw [Pi.sub_apply,Real.norm_eq_abs] at f
    linarith
  rw [eq,eq]
  apply correct y h B _ _ v cap
  all_goals rw [abs_lt]; constructor <;> linarith [abs_lt.mp (j 0),abs_lt.mp (j 17),abs_le.mp hc]

theorem five (rh : RiemannHypothesis) (B y h r : ℝ) (v : Valid B y h)
    (cap : B < log 3) (q : 0 ≤ r) (m : r < M/36) :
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

#print axioms five
end
end NativeSlotJointContrast
