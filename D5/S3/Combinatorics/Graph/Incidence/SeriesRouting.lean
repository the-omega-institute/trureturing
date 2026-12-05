/- GID: D5/S3/Combinatorics/Graph/Incidence/SeriesRouting
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Incidence/SeriesRouting
   mirror-E: none(waiver:symbolic-eligible-series-routing)
   anchors: []
   utility: none
   digest: Eligibility-preserving class consolidation and degree-two subdivision preserve absolute-row routing. -/

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Push
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

open scoped BigOperators

namespace D5.S3.Combinatorics.Graph.Incidence.SeriesRouting

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {I X : Type*} [Fintype I] [DecidableEq I] [Fintype X]

omit [DecidableEq I] in
/-- The score is convex under joint mixtures, not merely under independent column choices. -/
theorem absScore_mix {J : Type*} [Fintype J] (p : J → K)
    (hp : ∀ j, 0 ≤ p j) (v : J → I → X → K) :
    (∑ i, ∑ x, |∑ j, p j * v j i x|) ≤ ∑ j, p j * ∑ i, ∑ x, |v j i x| := by
  calc
    _ ≤ ∑ i, ∑ x, ∑ j, p j * |v j i x| := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun x _ => ?_
      calc
        _ ≤ ∑ j, |p j * v j i x| := Finset.abs_sum_le_sum_abs _ _
        _ = _ := by simp [abs_mul, abs_of_nonneg (hp _)]
    _ = _ := by
      simp only [Finset.mul_sum]
      calc
        (∑ i, ∑ x, ∑ j, p j * |v j i x|) = ∑ i, ∑ j, ∑ x, p j * |v j i x| :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = _ := Finset.sum_comm

def score (b : I → X → K) (c : X → K) (a : I → K) : K :=
  ∑ i, ∑ x, |b i x + a i * c x|

def extreme (W : K) (j i : I) : K := if j = i then W else 0

/-- Consolidation preserves support: the chosen record already had positive allocation.
The all-zero class is handled separately by equality of its rows. -/
theorem choose_whole_class (b : I → X → K) (c : X → K) (a : I → K)
    (ha : ∀ i, 0 ≤ a i) (hW : 0 < ∑ i, a i) :
    ∃ j, 0 < a j ∧ score b c a ≤ score b c (extreme (∑ i, a i) j) := by
  classical
  let W := ∑ i, a i
  let p : I → K := fun i => a i / W
  have hp (i : I) : 0 ≤ p i := div_nonneg (ha i) hW.le
  have hp1 : ∑ i, p i = 1 := by
    change (∑ i, a i / W) = 1
    simp only [div_eq_mul_inv, ← Finset.sum_mul]
    exact mul_inv_cancel₀ hW.ne'
  let v : I → I → X → K := fun j i x => b i x + extreme W j i * c x
  have hv (i : I) (x : X) : (∑ j, p j * v j i x) = b i x + a i * c x := by
    simp only [v, extreme, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
    rw [hp1, one_mul]
    congr 1
    rw [Finset.sum_eq_single i]
    · rw [ite_eq_left rfl]
      change a i / W * (W * c x) = _
      rw [← mul_assoc, div_mul_cancel₀ _ hW.ne']
    · intro j hj hji
      simp [hji]
    · simp
  have h := absScore_mix p hp v
  simp only [hv] at h
  change score b c a ≤ ∑ j, p j * score b c (extreme W j) at h
  by_contra! hn
  have hs : ∃ j ∈ (Finset.univ : Finset I), 0 < p j := by
    by_contra! hz
    have hz' : (∑ j, p j) ≤ 0 := by simpa using (Finset.sum_nonpos hz)
    rw [hp1] at hz'
    exact (not_le_of_gt zero_lt_one) hz'
  obtain ⟨j, hj, hjp⟩ := hs
  have hlt (i : I) (hi : 0 < p i) :
      p i * score b c (extreme W i) < p i * score b c a := by
    have hai : 0 < a i := by
      by_contra! hneg
      exact (not_le_of_gt hi) (div_nonpos_of_nonpos_of_nonneg hneg hW.le)
    exact mul_lt_mul_of_pos_left (hn i hai) hi
  have h' : (∑ i, p i * score b c (extreme W i)) < ∑ i, p i * score b c a := by
    apply Finset.sum_lt_sum
    · intro i _
      rcases (hp i).eq_or_lt with hzero | hpos
      · simp [← hzero]
      · exact (hlt i hpos).le
    · exact ⟨j, hj, hlt j hjp⟩
  rw [← Finset.sum_mul, hp1, one_mul] at h'
  exact (not_lt_of_ge h) h'

section AllClasses

variable {A : Type*} [Fintype A] [DecidableEq A]

def fullScore (b : I → X → K) (c : A → X → K) (a : A → I → K) : K :=
  ∑ i, ∑ x, |b i x + ∑ k, a k i * c k x|

private def residual (k : A) (b : I → X → K) (c : A → X → K) (a : A → I → K) :
    I → X → K :=
  fun i x => b i x + ∑ l ∈ Finset.univ.erase k, a l i * c l x

omit [IsStrictOrderedRing K] [DecidableEq I] in
private theorem update_score (k : A) (b : I → X → K) (c : A → X → K)
    (a : A → I → K) (d : I → K) :
    fullScore b c (Function.update a k d) = score (residual k b c a) (c k) d := by
  unfold fullScore score residual
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => ?_
  congr 1
  rw [add_assoc]
  congr 1
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ k), Function.update_self]
  congr 1
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [Function.update_of_ne (Finset.mem_erase.mp hl).1]

/-- Consolidate all positive classes simultaneously, choosing a record in each initial
support. This yields the comparison to a feasible deterministic quotient-router. -/
theorem deterministic_classes (b : I → X → K) (c : A → X → K) (a : A → I → K)
    (h : ∀ k i, 0 ≤ a k i) (hw : ∀ k, 0 < ∑ i, a k i) :
    ∃ j : A → I, (∀ k, 0 < a k (j k)) ∧
      fullScore b c a ≤ fullScore b c (fun k => extreme (∑ i, a k i) (j k)) := by
  have step (S : Finset A) :
      ∃ d : A → I → K, fullScore b c a ≤ fullScore b c d ∧
        (∀ k ∉ S, d k = a k) ∧
        (∀ k ∈ S, ∃ j, 0 < a k j ∧ d k = extreme (∑ i, a k i) j) := by
    induction S using Finset.induction_on with
    | empty =>
      exact ⟨a, le_rfl, by simp, by simp⟩
    | @insert k S hk ih =>
      obtain ⟨d, hd, hout, hin⟩ := ih
      have hdk : d k = a k := hout k hk
      obtain ⟨j, hp, hsc⟩ := choose_whole_class (residual k b c d) (c k) (a k) (h k) (hw k)
      let w := extreme (∑ i, a k i) j
      have h_eq : Function.update d k (a k) = d := by
        rw [← hdk, Function.update_eq_self]
      have h_next : fullScore b c d ≤ fullScore b c (Function.update d k w) := by
        calc
          _ = score (residual k b c d) (c k) (a k) :=
            (congrArg (fullScore b c) h_eq).symm.trans (update_score k b c d (a k))
          _ ≤ score (residual k b c d) (c k) w := hsc
          _ = _ := (update_score k b c d w).symm
      refine ⟨Function.update d k w, hd.trans h_next, ?_, ?_⟩
      · intro l hl
        rw [Finset.mem_insert, not_or] at hl
        rw [Function.update_of_ne hl.1, hout l hl.2]
      · intro l hl
        rcases Finset.mem_insert.mp hl with heq | hl'
        · subst l
          refine ⟨j, hp, ?_⟩
          simp [w]
        · have hne : l ≠ k := fun eq => hk (eq ▸ hl')
          rw [Function.update_of_ne hne]
          exact hin l hl'
  obtain ⟨d, hd, -, hS⟩ := step Finset.univ
  choose j hpos hres using fun k => hS k (Finset.mem_univ k)
  exact ⟨j, hpos, hd.trans_eq (congrArg (fullScore b c) (funext hres))⟩


end AllClasses

section Items

variable {A E : Type*} [Fintype A] [DecidableEq A] [Fintype E]

def aggregate (g : E → A) (a : E → I → K) (k : A) (i : I) : K :=
  ∑ e ∈ Finset.univ.filter (fun e => g e = k), a e i

def mass (g : E → A) (w : E → K) (k : A) : K :=
  ∑ e ∈ Finset.univ.filter (fun e => g e = k), w e

omit [IsStrictOrderedRing K] [DecidableEq I] in
theorem quotient_score (g : E → A) (b : I → X → K) (c : A → X → K)
    (a : E → I → K) :
    fullScore b (c ∘ g) a = fullScore b c (aggregate g a) := by
  unfold fullScore
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => ?_
  congr 2
  calc
    (∑ e, a e i * (c ∘ g) e x) =
        ∑ k, ∑ e ∈ Finset.univ.filter (fun e => g e = k), a e i * c (g e) x :=
      (Finset.sum_fiberwise Finset.univ g (fun e => a e i * c (g e) x)).symm
    _ = ∑ k, aggregate g a k i * c k x := by
      refine Finset.sum_congr rfl fun k _ => ?_
      unfold aggregate
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun e he => by rw [(Finset.mem_filter.mp he).2]

omit [LinearOrder K] [IsStrictOrderedRing K] [Fintype I] [Fintype A] in
theorem lift_deterministic (g : E → A) (w : E → K) (j : A → I) :
    aggregate g (fun e => extreme (w e) (j (g e))) =
      fun k => extreme (mass g w k) (j k) := by
  funext k i
  change (∑ e ∈ Finset.univ.filter (fun e => g e = k), extreme (w e) (j (g e)) i) = _
  calc
    _ = ∑ e ∈ Finset.univ.filter (fun e => g e = k), extreme (w e) (j k) i :=
      Finset.sum_congr rfl fun e he => by rw [(Finset.mem_filter.mp he).2]
    _ = _ := by
      by_cases hj : j k = i <;> simp [extreme, hj, mass]

/-- An eligible fractional item router is dominated by the lift of an eligible
deterministic class router, with exactly the same total mass for each item.
Unused classes can be omitted; the hypotheses need only positive aggregate weights. -/
theorem eligible_quotient_dominates (g : E → A) (b : I → X → K) (c : A → X → K)
    (w : E → K) (a : E → I → K) (allowed : A → I → Prop)
    (ha : ∀ e i, 0 ≤ a e i) (hrow : ∀ e, (∑ i, a e i) = w e)
    (hsupp : ∀ e i, 0 < a e i → allowed (g e) i) (hw : ∀ k, 0 < mass g w k) :
    ∃ j : A → I, (∀ k, allowed k (j k)) ∧
      fullScore b (c ∘ g) a ≤
        fullScore b (c ∘ g) (fun e => extreme (w e) (j (g e))) := by
  have hsum (k : A) : (∑ i, aggregate g a k i) = mass g w k := by
    unfold aggregate mass
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun e _ => hrow e
  obtain ⟨j, hj, hscore⟩ :=
    deterministic_classes b c (aggregate g a)
      (fun k i => Finset.sum_nonneg fun e _ => ha e i) (fun k => hsum k ▸ hw k)
  refine ⟨j, ?_, ?_⟩
  · intro k
    have hh := hj k
    unfold aggregate at hh
    obtain ⟨e, he, hepos⟩ := (Finset.sum_pos_iff_of_nonneg fun e _ => ha e (j k)).mp hh
    exact (Finset.mem_filter.mp he).2 ▸ hsupp e (j k) hepos
  · rw [quotient_score g b c a, quotient_score g b c, lift_deterministic]
    simpa only [hsum] using hscore


end Items

section Subdivision

variable {K V U : Type*} [AddCommGroup K] [DecidableEq V]

def OriginalFlow (rest : U → V → K) (s t : V) :=
  {u : U × K // ∀ v, rest u.1 v + (if v = s then u.2 else 0) -
    (if v = t then u.2 else 0) = 0}

def PathFlow (rest : U → V → K) (s t : V) (n : ℕ) :=
  {u : U × (Fin (n+1) → K) //
    (∀ i : Fin n, u.2 i.castSucc = u.2 i.succ) ∧
    (∀ v, rest u.1 v + (if v = s then u.2 0 else 0) -
      (if v = t then u.2 (Fin.last n) else 0) = 0)}

omit [AddCommGroup K] in
theorem equalAlongPath {n : ℕ} {z : Fin (n+1) → K}
    (h : ∀ i : Fin n, z i.castSucc = z i.succ) (i : Fin (n+1)) : z i = z 0 := by
  induction i using Fin.induction with
  | zero => rfl
  | succ i ih => exact (h i).symm.trans ih

/-- Literal degree-two subdivision of one oriented edge. The old vertices see
the first and last edges, and every new vertex enforces its own conservation.
Both endpoints may be the same (a loop); the map fixes all other flow data. -/
def subdivideFlow (rest : U → V → K) (s t : V) (n : ℕ) :
    OriginalFlow rest s t ≃ PathFlow rest s t n where
  toFun p := ⟨(p.val.1, fun _ => p.val.2), fun _ => rfl, p.property⟩
  invFun p := ⟨(p.val.1, p.val.2 0), by
    intro v
    have hv := p.property.2 v
    rwa [equalAlongPath p.property.1 (Fin.last n)] at hv⟩
  left_inv p := by apply Subtype.ext; rfl
  right_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · funext i
      exact (equalAlongPath p.property.1 i).symm

end Subdivision

section Score

variable {K V U R L : Type*} [AddCommGroup K] [DecidableEq V]
  [Field R] [LinearOrder R] [IsStrictOrderedRing R] [Fintype L]

omit [LinearOrder R] [IsStrictOrderedRing R] [Fintype L] in
/-- At fixed records the subdivision readout agrees before taking absolute
values. This also preserves any externally fixed normalization. -/
theorem subdivide_row_pointwise (rest : U → V → K) (s t : V) (n : ℕ)
    (base : L → U → R) (sgn : K → R) (w : L → Fin (n+1) → R)
    (p : PathFlow rest s t n) (i : L) :
    base i p.val.1 + (∑ k, w i k * sgn (p.val.2 k)) =
      base i ((subdivideFlow rest s t n).symm p).val.1 +
        (∑ k, w i k) * sgn ((subdivideFlow rest s t n).symm p).val.2 := by
  change _ = base i p.val.1 + (∑ k, w i k) * sgn (p.val.2 0)
  simp only [equalAlongPath p.property.1, Finset.sum_mul]

omit [IsStrictOrderedRing R] in
theorem subdivide_abs_total (rest : U → V → K) (s t : V) (n : ℕ)
    [Fintype (OriginalFlow rest s t)] [Fintype (PathFlow rest s t n)]
    (base : L → U → R) (sgn : K → R) (w : L → Fin (n+1) → R) :
    ∑ p : PathFlow rest s t n, ∑ i, |base i p.val.1 + ∑ k, w i k * sgn (p.val.2 k)| =
      ∑ p : OriginalFlow rest s t, ∑ i, |base i p.val.1 + (∑ k, w i k) * sgn p.val.2| := by
  apply Fintype.sum_equiv (subdivideFlow rest s t n).symm
  intro p
  simp only [subdivide_row_pointwise rest s t n base sgn w p]

variable [DecidableEq L]

/-- For this subdivision, any eligible fractional edge router is dominated by
one record carrying the unchanged total mass. The quotient direction transports
the score through the actual conservation equations, not an assumed equality of signs. -/
theorem subdivide_router_dominates (rest : U → V → K) (s t : V) (n : ℕ)
    [Fintype (OriginalFlow rest s t)] [Fintype (PathFlow rest s t n)]
    (base : L → U → R) (sgn : K → R) (w : L → Fin (n+1) → R) (eligible : L → Prop)
    (hn : ∀ i k, 0 ≤ w i k) (he : ∀ i k, 0 < w i k → eligible i)
    (hp : 0 < ∑ i, ∑ k, w i k) :
    ∃ j, eligible j ∧
      (∑ p : PathFlow rest s t n, ∑ i, |base i p.val.1 + ∑ k, w i k * sgn (p.val.2 k)|) ≤
        ∑ p : OriginalFlow rest s t, ∑ i,
          |base i p.val.1 + extreme (∑ i, ∑ k, w i k) j i * sgn p.val.2| := by
  let b : L → OriginalFlow rest s t → R := fun i p => base i p.val.1
  let c : OriginalFlow rest s t → R := fun p => sgn p.val.2
  obtain ⟨j, hj, hdom⟩ := choose_whole_class b c (fun i => ∑ k, w i k)
    (fun i => Finset.sum_nonneg fun k _ => hn i k) hp
  obtain ⟨k, _, hk⟩ := (Finset.sum_pos_iff_of_nonneg fun k _ => hn j k).mp hj
  refine ⟨j, he j k hk, ?_⟩
  rw [subdivide_abs_total]
  calc
    _ = score b c (fun i => ∑ k, w i k) := Finset.sum_comm
    _ ≤ score b c (extreme (∑ i, ∑ k, w i k) j) := hdom
    _ = _ := Finset.sum_comm

omit [IsStrictOrderedRing R] in
/-- Conversely, assigning each path piece to the original edge's record
exactly lifts that router. It works also at zero total mass. -/
theorem subdivide_router_lift (rest : U → V → K) (s t : V) (n : ℕ)
    [Fintype (OriginalFlow rest s t)] [Fintype (PathFlow rest s t n)]
    (base : L → U → R) (sgn : K → R) (w : Fin (n+1) → R) (j : L) :
    (∑ p : PathFlow rest s t n, ∑ i,
      |base i p.val.1 + ∑ k, extreme (w k) j i * sgn (p.val.2 k)|) =
    ∑ p : OriginalFlow rest s t, ∑ i,
      |base i p.val.1 + extreme (∑ k, w k) j i * sgn p.val.2| := by
  rw [subdivide_abs_total]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun i _ => ?_
  by_cases h : j = i <;> simp [extreme, h]

/-- The feasible quotient and expanded subdivision have the same common upper
bounds. This is an exact optimal-value statement without relying on a chosen
`sup` convention for empty router sets. -/
theorem subdivide_same_ceilings (rest : U → V → K) (s t : V) (n : ℕ)
    [Fintype (OriginalFlow rest s t)] [Fintype (PathFlow rest s t n)]
    (base : L → U → R) (sgn : K → R) (w : Fin (n+1) → R) (eligible : L → Prop)
    (hn : ∀ k, 0 ≤ w k) (hp : 0 < ∑ k, w k) (B : R) :
    (∀ a : L → Fin (n+1) → R, (∀ i k, 0 ≤ a i k) →
      (∀ i k, 0 < a i k → eligible i) → (∀ k, (∑ i, a i k) = w k) →
      (∑ p : PathFlow rest s t n, ∑ i,
        |base i p.val.1 + ∑ k, a i k * sgn (p.val.2 k)|) ≤ B) ↔
    (∀ j, eligible j → (∑ p : OriginalFlow rest s t, ∑ i,
      |base i p.val.1 + extreme (∑ k, w k) j i * sgn p.val.2|) ≤ B) := by
  constructor
  · intro h j hej
    let a := fun i k => extreme (w k) j i
    have ha (i k) : 0 ≤ a i k := by
      by_cases hji : j = i <;> simp [a, extreme, hji, hn k]
    have he (i k) (hi : 0 < a i k) : eligible i := by
      by_cases hji : j = i
      · exact hji ▸ hej
      · simp [a, extreme, hji] at hi
    have hs (k) : (∑ i, a i k) = w k := by
      unfold a extreme
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij
        simp [Ne.symm hij]
      · simp
    exact (subdivide_router_lift rest s t n base sgn w j).symm.le.trans (h a ha he hs)
  · intro h a hna hea hsa
    have hw : (∑ i, ∑ k, a i k) = ∑ k, w k := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => hsa k
    obtain ⟨j, hej, hj⟩ := subdivide_router_dominates rest s t n base sgn a eligible hna hea
      (hw ▸ hp)
    rw [hw] at hj
    exact hj.trans (h j hej)

end Score


end D5.S3.Combinatorics.Graph.Incidence.SeriesRouting
