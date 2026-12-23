/- GID: D5/S3/ConceptDynamics/Sufficiency/NonlinearOctantLocality
   generality: G
   mirror-B: D5/B/S3/ConceptDynamics/Sufficiency/NonlinearOctantLocality
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A hole-observation criterion gives the sharp locality of nonlinear full-octant descent. -/
module

public import Mathlib.Data.Set.Basic
public import Mathlib.Tactic.Push
public import D5.S3.ConceptDynamics.Sufficiency.CubicOctantCoarseMaps
public import Mathlib.Data.Nat.Dist

/-! Realize a disjunction of full input groups by a conjunction of local output
bits. The common-hole condition gives an exact obstruction and a least local
realization. The width-two cube has sharp voxel Manhattan radius four. -/

@[expose] public section

set_option autoImplicit false

namespace D5.S3.ConceptDynamics.Sufficiency.NonlinearOctantLocality

section General

variable {X P I : Type*}

/-- The desired positive predicate on input bits. -/
def target (B : I → Set X) (x : X → Bool) : Prop :=
  ∃ i, ∀ q ∈ B i, x q = true

/-- Each output bit can depend only on its prescribed observation set. -/
def Local (N : P → Set X) (F : (X → Bool) → P → Bool) : Prop :=
  ∀ p x y, (∀ q ∈ N p, x q = y q) → F x p = F y p

/-- A local view is compatible with a full input block. -/
def compatible (B : I → Set X) (N : P → Set X) (x : X → Bool) (p : P) : Prop :=
  ∃ i, ∀ q ∈ B i, q ∈ N p → x q = true

/-- The least output required by compatibility with a full input block. -/
noncomputable def update (B : I → Set X) (N : P → Set X) (x : X → Bool) (p : P) : Bool := by
  classical
  exact decide (compatible B N x p)

private theorem update_true (B : I → Set X) (N : P → Set X) (x : X → Bool) (p : P) :
    update B N x p = true ↔ compatible B N x p := by
  classical
  simp [update]

private theorem update_local (B : I → Set X) (N : P → Set X) : Local N (update B N) := by
  classical
  intro p x y h
  rw [Bool.eq_iff_iff, update_true, update_true]
  constructor <;> rintro ⟨i, hi⟩
  · exact ⟨i, fun q hq hn => (h q hn).symm ▸ hi q hq hn⟩
  · exact ⟨i, fun q hq hn => h q hn ▸ hi q hq hn⟩

/-- A common observation must retain a hole in every group for every negative state. -/
def HoleCondition (B : I → Set X) (N : P → Set X) : Prop :=
  ∀ H : Set X, (∀ i, ∃ q ∈ B i, q ∈ H) →
    ∃ p, ∀ i, ∃ q ∈ B i, q ∈ H ∧ q ∈ N p

private theorem compatible_forces (B : I → Set X) (N : P → Set X)
    (F : (X → Bool) → P → Bool) (hlocal : Local N F)
    (hreal : ∀ x, (∀ p, F x p = true) ↔ target B x)
    (x : X → Bool) (p : P) (hc : compatible B N x p) : F x p = true := by
  classical
  obtain ⟨i, hi⟩ := hc
  let y : X → Bool := fun q => if q ∈ N p then x q else true
  have htarget : target B y := by
    refine ⟨i, fun q hq => ?_⟩
    by_cases hn : q ∈ N p
    · simp [y, hn, hi q hq hn]
    · simp [y, hn]
  have heq : F x p = F y p := hlocal p x y (fun q hq => by simp [y, hq])
  exact heq.trans ((hreal y).2 htarget p)

private theorem update_realizes (B : I → Set X) (N : P → Set X)
    (hc : HoleCondition B N) : ∀ x, (∀ p, update B N x p = true) ↔ target B x := by
  classical
  intro x
  constructor
  · intro h
    by_contra hn
    let H : Set X := {q | x q = false}
    have hh : ∀ i, ∃ q ∈ B i, q ∈ H := by
      intro i
      by_contra hnone
      apply hn
      refine ⟨i, fun q hq => ?_⟩
      cases he : x q
      · exact False.elim (hnone ⟨q, hq, he⟩)
      · rfl
    obtain ⟨p, hp⟩ := hc H hh
    obtain ⟨i, hi⟩ := (update_true B N x p).1 (h p)
    obtain ⟨q, hq, hf, hN⟩ := hp i
    have ht := hi q hq hN
    exact Bool.false_ne_true (hf.symm.trans ht)
  · rintro ⟨i, hi⟩ p
    exact (update_true B N x p).2 ⟨i, fun q hq _ => hi q hq⟩

/-- A local family realizes the disjunction exactly when every negative state's
zero set can be observed to meet every group at a common output location. -/
theorem realizes_iff (B : I → Set X) (N : P → Set X) :
    (∃ F : (X → Bool) → P → Bool, Local N F ∧
      (∀ x, (∀ p, F x p = true) ↔ target B x)) ↔ HoleCondition B N := by
  classical
  constructor
  · rintro ⟨F, hl, hr⟩ H hH
    let x : X → Bool := fun q => if q ∈ H then false else true
    have hn : ¬ target B x := by
      rintro ⟨i, hi⟩
      obtain ⟨q, hq, hHq⟩ := hH i
      simpa [x, hHq] using hi q hq
    have hnot : ¬ ∀ p, F x p = true := fun hall => hn ((hr x).1 hall)
    push Not at hnot
    obtain ⟨p, hp⟩ := hnot
    refine ⟨p, fun i => ?_⟩
    by_contra hnone
    apply hp
    apply compatible_forces B N F hl hr x p
    refine ⟨i, fun q hB hN => ?_⟩
    have hq : q ∉ H := fun h => hnone ⟨q, hB, h, hN⟩
    simp [x, hq]
  · intro h
    exact ⟨update B N, update_local B N, update_realizes B N h⟩

end General

open D5.S3.ConceptDynamics.Sufficiency.CubicOctantCoarseMaps
open scoped BigOperators

abbrev Voxel := Octant × Octant
abbrev State := Voxel → Bool
abbrev Neighbour (j : Octant) := {i : Octant // hammingDist j i ≤ 1}
abbrev Output (j : Octant) := {p : Voxel // p.1 = j}

def coord (p : Voxel) (k : Fin 3) : ℕ :=
  2 * (p.1 k).toNat + (p.2 k).toNat

def voxelDist (p q : Voxel) : ℕ :=
  ∑ k : Fin 3, Nat.dist (coord p k) (coord q k)

def blocks (j : Octant) (i : Neighbour j) : Set Voxel := {q | q.1 = i.1}

def sensing (r : ℕ) (p : Voxel) : Set Voxel := {q | voxelDist p q ≤ r}

def full (x : State) (j : Octant) : Prop := ∀ q : Voxel, q.1 = j → x q = true

def coarse (x : State) (j : Octant) : Prop :=
  ∃ i : Octant, hammingDist j i ≤ 1 ∧ full x i

def Commutes (T : State → State) : Prop :=
  ∀ x j, full (T x) j ↔ coarse x j

noncomputable def rule (r : ℕ) (x : State) (p : Voxel) : Bool :=
  update (blocks p.1) (sensing r) x p

private theorem target_eq (j : Octant) (x : State) :
    target (blocks j) x ↔ coarse x j := by
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨i.1, i.2, hi⟩
  · rintro ⟨i, hi, hf⟩
    exact ⟨⟨i, hi⟩, hf⟩

private theorem full_eq (j : Octant) (x : State) :
    full x j ↔ ∀ p : Output j, x p.1 = true := by
  constructor
  · exact fun h p => h p.1 p.2
  · exact fun h p hp => h ⟨p, hp⟩

private theorem triangle (p q z : Voxel) :
    voxelDist p z ≤ voxelDist p q + voxelDist q z := by
  unfold voxelDist
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun k _ => Nat.dist.triangle_inequality _ _ _

private theorem dist_comm (p q : Voxel) : voxelDist p q = voxelDist q p := by
  simp only [voxelDist, Nat.dist_comm]

private def base : Octant := fun _ => false
private def xdir : Octant := fun k => decide (k = 0)
private def ydir : Octant := fun k => decide (k = 1)

private def chosen (j : Octant) : Voxel :=
  (j, if j = xdir then xdir else if j = ydir then fun k => decide (k ≠ 0) else base)

private theorem hdist_x : hammingDist base xdir ≤ 1 := by decide
private theorem hdist_y : hammingDist base ydir ≤ 1 := by decide
private theorem holes_distance : voxelDist (chosen xdir) (chosen ydir) = 7 := by decide

private theorem lower_bound (r : ℕ) (T : State → State)
    (hl : Local (sensing r) T) (hc : Commutes T) : 4 ≤ r := by
  classical
  let F : State → Output base → Bool := fun x p => T x p
  have hloc : Local (fun p : Output base => sensing r p.1) F :=
    fun p x y h => hl p.1 x y h
  have hreal : ∀ x, (∀ p : Output base, F x p = true) ↔ target (blocks base) x := by
    intro x
    exact (full_eq base (T x)).symm.trans ((hc x base).trans (target_eq base x).symm)
  have h := (realizes_iff (blocks base) (fun p : Output base => sensing r p.1)).mp
    ⟨F, hloc, hreal⟩
  let H : Set Voxel := {q | q = chosen q.1}
  obtain ⟨p, hp⟩ := h H (fun i => ⟨chosen i.1, rfl, rfl⟩)
  obtain ⟨qx, hqx, hx, hnx⟩ := hp ⟨xdir, hdist_x⟩
  obtain ⟨qy, hqy, hy, hny⟩ := hp ⟨ydir, hdist_y⟩
  change qx.1 = xdir at hqx
  change qy.1 = ydir at hqy
  change qx = chosen qx.1 at hx
  change qy = chosen qy.1 at hy
  change voxelDist p.1 qx ≤ r at hnx
  change voxelDist p.1 qy ≤ r at hny
  rw [hqx] at hx
  rw [hqy] at hy
  have ht := triangle qx p.1 qy
  rw [dist_comm qx p.1, hx, hy, holes_distance] at ht
  rw [hx] at hnx
  rw [hy] at hny
  omega

private theorem hamming_as_sum (j i : Octant) :
    (∑ k : Fin 3, if j k ≠ i k then (1 : ℕ) else 0) = hammingDist j i := by
  simp only [hammingDist, Finset.sum_boole, Nat.cast_id]

private theorem inward_axis (j i u : Bool) :
    Nat.dist (2 * j.toNat + (!j).toNat) (2 * i.toNat + u.toNat) ≤
      1 + (if j ≠ i then 1 else 0) := by
  cases j <;> cases i <;> cases u <;> decide

private theorem inner_covers (j : Octant) (q : Voxel) (h : hammingDist j q.1 ≤ 1) :
    voxelDist (j, antipode j) q ≤ 4 := by
  unfold voxelDist
  calc
    _ ≤ ∑ k : Fin 3, (1 + if j k ≠ q.1 k then (1 : ℕ) else 0) :=
      Finset.sum_le_sum (fun k _ => inward_axis (j k) (q.1 k) (q.2 k))
    _ = 3 + hammingDist j q.1 := by
      rw [Finset.sum_add_distrib, hamming_as_sum]
      simp
    _ ≤ 4 := by omega

private theorem rule_local (r : ℕ) : Local (sensing r) (rule r) := by
  intro p x y h
  exact update_local (blocks p.1) (sensing r) p x y h

private theorem rule_realizes (r : ℕ) (hr : 4 ≤ r) : Commutes (rule r) := by
  intro x j
  have hc : HoleCondition (blocks j) (fun p : Output j => sensing r p.1) := by
    intro H h
    refine ⟨⟨(j, antipode j), rfl⟩, fun i => ?_⟩
    obtain ⟨q, hq, hH⟩ := h i
    have hdist : hammingDist j q.1 ≤ 1 := by
      change q.1 = i.1 at hq
      rw [hq]
      exact i.2
    exact ⟨q, hq, hH, le_trans (inner_covers j q hdist) hr⟩
  have hreal := update_realizes (blocks j) (fun p : Output j => sensing r p.1) hc x
  rw [full_eq]
  refine Iff.trans ?_ (hreal.trans (target_eq _ _))
  constructor <;> intro h ⟨p, hp⟩
  · subst j
    exact h ⟨p, rfl⟩
  · subst j
    exact h ⟨p, rfl⟩

/-- Exact full-octant descent to closed face-neighbor OR is possible precisely
at voxel Manhattan radius at least four. -/
theorem radius_iff (r : ℕ) :
    (∃ T : State → State, Local (sensing r) T ∧ Commutes T) ↔ 4 ≤ r := by
  constructor
  · rintro ⟨T, hl, hc⟩
    exact lower_bound r T hl hc
  · intro hr
    exact ⟨rule r, rule_local r, rule_realizes r hr⟩


/-- Apply one signed coordinate permutation to both binary digits of a voxel. -/
def signedVoxel (axes : Equiv.Perm (Fin 3)) (flips : Octant) (p : Voxel) : Voxel :=
  (signedOctant axes flips p.1, signedOctant axes flips p.2)

private theorem reflected_dist (s a b c d : Bool) :
    Nat.dist (2 * (Bool.xor s a).toNat + (Bool.xor s b).toNat)
      (2 * (Bool.xor s c).toNat + (Bool.xor s d).toNat) =
    Nat.dist (2 * a.toNat + b.toNat) (2 * c.toNat + d.toNat) := by
  cases s <;> cases a <;> cases b <;> cases c <;> cases d <;> rfl

private theorem voxelDist_signed (axes : Equiv.Perm (Fin 3)) (s : Octant) (p q : Voxel) :
    voxelDist (signedVoxel axes s p) (signedVoxel axes s q) = voxelDist p q := by
  unfold voxelDist
  calc
    _ = ∑ k : Fin 3, Nat.dist (coord p (axes k)) (coord q (axes k)) := by
      apply Finset.sum_congr rfl
      intro k _
      exact reflected_dist (s k) (p.1 (axes k)) (p.2 (axes k)) (q.1 (axes k)) (q.2 (axes k))
    _ = _ := Equiv.sum_comp axes (fun k => Nat.dist (coord p k) (coord q k))

private theorem xor_eq (s a b : Bool) : (s.xor a = s.xor b) ↔ a = b := by
  cases s <;> cases a <;> cases b <;> decide

private theorem hamming_signed (axes : Equiv.Perm (Fin 3)) (s x y : Octant) :
    hammingDist (signedOctant axes s x) (signedOctant axes s y) = hammingDist x y := by
  simp only [hammingDist, signedOctant, ne_eq, xor_eq]
  change (Finset.univ.filter fun k => x (axes k) ≠ y (axes k)).card =
    (Finset.univ.filter fun k => x k ≠ y k).card
  simpa only [Finset.sum_boole, Nat.cast_id] using
    (Equiv.sum_comp axes (fun k => if x k ≠ y k then (1 : ℕ) else 0))

private theorem signed_bijective (axes : Equiv.Perm (Fin 3)) (s : Octant) :
    Function.Bijective (signedOctant axes s) := by
  constructor
  · intro x y h
    funext k
    have he := congrFun h (axes.symm k)
    simpa only [signedOctant, Equiv.apply_symm_apply, xor_eq] using he
  · intro y
    refine ⟨fun k => (s (axes.symm k)).xor (y (axes.symm k)), ?_⟩
    funext k
    simp only [signedOctant, Equiv.symm_apply_apply]
    cases s k <;> cases y k <;> rfl

private theorem rule_equivariant (r : ℕ) (axes : Equiv.Perm (Fin 3))
    (s : Octant) (x : State) (p : Voxel) :
    rule r (x ∘ signedVoxel axes s) p = rule r x (signedVoxel axes s p) := by
  classical
  let A := signedOctant axes s
  let R := signedVoxel axes s
  have ⟨hinj, hsurj⟩ := signed_bijective axes s
  unfold rule
  rw [Bool.eq_iff_iff, update_true, update_true]
  constructor
  · rintro ⟨i, hi⟩
    have hn : hammingDist (A p.1) (A i.1) ≤ 1 :=
      (hamming_signed axes s p.1 i.1).trans_le i.2
    refine ⟨⟨A i.1, hn⟩, fun q hq hd => ?_⟩
    obtain ⟨v, hv⟩ := hsurj q.1
    obtain ⟨w, hw⟩ := hsurj q.2
    have hR : R (v, w) = q := Prod.ext hv hw
    have hv' : v = i.1 := hinj (hv.trans hq)
    have hd' : (v,w) ∈ sensing r p := by
      change voxelDist p (v,w) ≤ r
      change voxelDist (R p) q ≤ r at hd
      rw [← hR] at hd
      change voxelDist (signedVoxel axes s p) (signedVoxel axes s (v,w)) ≤ r at hd
      rwa [voxelDist_signed] at hd
    have hs : x (R (v,w)) = true := hi (v,w) hv' hd'
    rwa [hR] at hs
  · rintro ⟨i, hi⟩
    obtain ⟨v, hv⟩ := hsurj i.1
    have hn : hammingDist p.1 v ≤ 1 := by
      rw [← hamming_signed axes s p.1 v, hv]
      exact i.2
    refine ⟨⟨v, hn⟩, fun q hq hd => ?_⟩
    change q.1 = v at hq
    have hq' : (R q).1 = i.1 := (congrArg A hq).trans hv
    have hd' : R q ∈ sensing r (R p) := by
      change voxelDist (R p) (R q) ≤ r
      change voxelDist p q ≤ r at hd
      rwa [voxelDist_signed]
    exact hi (R q) hq' hd'

private theorem clamped_axis (j u i : Bool) :
    Nat.dist (2 * j.toNat + u.toNat) (2 * i.toNat + (if j = i then u else !i).toNat) ≤
      2 * (if j ≠ i then 1 else 0) := by
  cases j <;> cases u <;> cases i <;> decide

private theorem all_neighbours_visible (p : Voxel) (i : Octant) (h : hammingDist p.1 i ≤ 1) :
    ∃ u : Octant, voxelDist p (i,u) ≤ 2 := by
  refine ⟨fun k => if p.1 k = i k then p.2 k else !(i k), ?_⟩
  unfold voxelDist
  calc
    _ ≤ ∑ k : Fin 3, 2 * (if p.1 k ≠ i k then (1 : ℕ) else 0) :=
      Finset.sum_le_sum (fun k _ => clamped_axis (p.1 k) (p.2 k) (i k))
    _ = 2 * hammingDist p.1 i := by
      rw [← Finset.mul_sum, hamming_as_sum]
    _ ≤ 2 := by omega

private theorem rule_zero (r : ℕ) (hr : 4 ≤ r) (p : Voxel) :
    rule r (fun _ => false) p = false := by
  classical
  cases he : rule r (fun _ => false) p
  · rfl
  · exfalso
    have hc := (update_true (blocks p.1) (sensing r) (fun _ => false) p).1 he
    obtain ⟨i, hi⟩ := hc
    obtain ⟨u, hu⟩ := all_neighbours_visible p i.1 i.2
    have hle : voxelDist p (i.1,u) ≤ r := by omega
    exact Bool.false_ne_true (hi (i.1,u) rfl hle)

private theorem rule_one (r : ℕ) (p : Voxel) :
    rule r (fun _ => true) p = true := by
  apply (update_true (blocks p.1) (sensing r) (fun _ => true) p).2
  exact ⟨⟨p.1, by simp⟩, fun _ _ _ => rfl⟩

private theorem rule_monotone (r : ℕ) (x y : State)
    (h : ∀ q, x q = true → y q = true) (p : Voxel)
    (hp : rule r x p = true) : rule r y p = true := by
  obtain ⟨i, hi⟩ := (update_true (blocks p.1) (sensing r) x p).1 hp
  exact (update_true (blocks p.1) (sensing r) y p).2 ⟨i, fun q hb hn => h q (hi q hb hn)⟩

/-- The compatible-full-block update attains the locality bound, remains
monotone, fixes the uniform states and commutes with all signed axis permutations. -/
theorem canonical_rule {r : ℕ} (hr : 4 ≤ r) :
    Local (sensing r) (rule r) ∧ Commutes (rule r) ∧
      (∀ x y, (∀ q, x q = true → y q = true) →
        ∀ p, rule r x p = true → rule r y p = true) ∧
      (∀ p, rule r (fun _ => false) p = false ∧ rule r (fun _ => true) p = true) ∧
      (∀ axes s x p, rule r (x ∘ signedVoxel axes s) p = rule r x (signedVoxel axes s p)) :=
  ⟨rule_local r, rule_realizes r hr, rule_monotone r, fun p => ⟨rule_zero r hr p, rule_one r p⟩,
    rule_equivariant r⟩

#print axioms realizes_iff
#print axioms radius_iff
#print axioms canonical_rule

end D5.S3.ConceptDynamics.Sufficiency.NonlinearOctantLocality
