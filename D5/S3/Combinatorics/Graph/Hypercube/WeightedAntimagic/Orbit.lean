/- GID: D5/S3/Combinatorics/Graph/Hypercube/WeightedAntimagic/Orbit
   generality: I
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Hypercube/WeightedAntimagic/Certificate.modular_cover; instance=D5/S3/Combinatorics/Graph/Hypercube/WeightedAntimagic/Certificate.certificate
   digest: Disjoint prefix scans and cube symmetries transport separating witnesses to all covered weightings. -/

import D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.IndexedCube
import D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Bitset

namespace D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Internal

open CubeBitset

def Solves (r : Vertex → Residue) : Prop :=
  ∃ l : Labeling, valid l ∧
    (∀ k : Nat, 1 ≤ k ∧ k ≤ 12 → ∃ e, l e = k) ∧ separates r l

private def inverse13 (u : Residue) : Residue :=
  (#v[0, 1, 7, 9, 10, 8, 11, 2, 5, 3, 4, 6, 12] : Vector Residue 13).get u

private theorem inverse13_mul (u : Residue) (hu : u ≠ 0) :
    inverse13 u * u = 1 := by
  fin_cases u <;> first | contradiction | decide

private theorem mul13_injective (u : Residue) (hu : u ≠ 0) :
    Function.Injective fun a : Residue => u * a := by
  intro a b h
  have he := congrArg (fun t => inverse13 u * t) h
  simpa only [← Fin.mul_assoc, inverse13_mul u hu, Fin.one_mul] using he

private theorem fin13_mul_add (u a b : Residue) : u * (a + b) = u * a + u * b := by
  apply Fin.ext
  simp only [Fin.val_mul, Fin.val_add, Nat.mul_mod_mod, Nat.mod_add_mod, Nat.add_mod_mod,
    Nat.mul_add]

private theorem ofNat13_add (a b : Nat) :
    Fin.ofNat 13 (a + b) = Fin.ofNat 13 a + Fin.ofNat 13 b := by
  apply Fin.ext
  simp only [Fin.val_ofNat, Fin.val_add, Nat.mod_add_mod, Nat.add_mod_mod]

private def scaleLabel (u : Residue) (l : Labeling) (e : Edge) : Nat :=
  (u * Fin.ofNat 13 (l e)).val

private theorem scaleLabel_residue (u : Residue) (l : Labeling) (e : Edge) :
    Fin.ofNat 13 (scaleLabel u l e) = u * Fin.ofNat 13 (l e) :=
  Fin.ofNat_val_eq_self _

private theorem scaleLabel_bound (u : Residue) (hu : u ≠ 0) (l : Labeling)
    (h : valid l) (e : Edge) : 1 ≤ scaleLabel u l e ∧ scaleLabel u l e ≤ 12 := by
  have he := h.2 e
  change 1 ≤ (u * Fin.ofNat 13 (l e)).val ∧ (u * Fin.ofNat 13 (l e)).val ≤ 12
  have hb := (u * Fin.ofNat 13 (l e)).isLt
  have hn : u * Fin.ofNat 13 (l e) ≠ 0 := by
    intro hz
    rw [← Fin.mul_zero u] at hz
    have hv := congrArg Fin.val (mul13_injective u hu hz)
    change l e % 13 = 0 at hv
    omega
  have hv := mt Fin.val_eq_zero_iff.mp hn
  omega

private theorem scaleLabel_valid (u : Residue) (hu : u ≠ 0) (l : Labeling)
    (h : valid l) : valid (scaleLabel u l) := by
  refine ⟨?_, scaleLabel_bound u hu l h⟩
  intro e f hef
  apply h.1
  have he := h.2 e
  have hf := h.2 f
  have hj : u * Fin.ofNat 13 (l e) = u * Fin.ofNat 13 (l f) := Fin.ext hef
  have hv := congrArg Fin.val (mul13_injective u hu hj)
  change l e % 13 = l f % 13 at hv
  omega

private theorem scaleLabel_surjective (u : Residue) (hu : u ≠ 0) (l : Labeling)
    (h : ∀ k : Nat, 1 ≤ k ∧ k ≤ 12 → ∃ e, l e = k) (k : Nat)
    (hk : 1 ≤ k ∧ k ≤ 12) : ∃ e, scaleLabel u l e = k := by
  let t := inverse13 u * Fin.ofNat 13 k
  have he : u * t = Fin.ofNat 13 k := by
    dsimp only [t]
    rw [← Fin.mul_assoc, Fin.mul_comm u, inverse13_mul u hu, Fin.one_mul]
  have ht : t ≠ 0 := by
    intro hz
    rw [hz, Fin.mul_zero] at he
    have hv := congrArg Fin.val he
    change 0 = k % 13 at hv
    omega
  have ht0 := mt Fin.val_eq_zero_iff.mp ht
  have ht13 := t.isLt
  obtain ⟨e, hle⟩ := h t.val (by omega)
  refine ⟨e, ?_⟩
  have hf : u * Fin.ofNat 13 (l e) = Fin.ofNat 13 k := by
    rw [hle, Fin.ofNat_val_eq_self, he]
  change (u * Fin.ofNat 13 (l e)).val = k
  rw [hf, Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)]

private theorem scale_sum (u : Residue) (l : Labeling) (v : Vertex) :
    Fin.ofNat 13 (incidentSum (scaleLabel u l) v) =
      u * Fin.ofNat 13 (incidentSum l v) := by
  rw [incidentSum_eq_fastSum, incidentSum_eq_fastSum]
  unfold fastSum
  split
  simp only [ofNat13_add, scaleLabel_residue, fin13_mul_add]

private theorem solves_scale (u : Residue) (hu : u ≠ 0) (r : Vertex → Residue)
    (h : Solves r) : Solves (fun v => u * r v) := by
  obtain ⟨l, hv, hsurj, hsep⟩ := h
  refine ⟨scaleLabel u l, scaleLabel_valid u hu l hv, scaleLabel_surjective u hu l hsurj, ?_⟩
  intro v w he
  dsimp only at he
  rw [scale_sum, scale_sum, ← fin13_mul_add, ← fin13_mul_add] at he
  exact hsep (mul13_injective u hu he)

structure CubeSymmetry where
  vertex : Vertex ≃ Vertex
  edge : Edge ≃ Edge
  fixes_zero : vertex 0 = 0
  preserves_incidence : ∀ v e, incident (vertex v) (edge e) = incident v e

theorem CubeSymmetry.solves_pullback (g : CubeSymmetry) (r : Vertex → Residue)
    (h : Solves r) : Solves (fun v => r (g.vertex v)) := by
  obtain ⟨l, hv, hsurj, hsep⟩ := h
  refine ⟨fun e => l (g.edge e), ⟨hv.1.comp g.edge.injective, fun e => hv.2 _⟩,
    ?_, ?_⟩
  · intro k hk
    obtain ⟨e, he⟩ := hsurj k hk
    exact ⟨g.edge.symm e, by simpa only [Equiv.apply_symm_apply] using he⟩
  · have hsum (v : Vertex) :
        incidentSum (fun e => l (g.edge e)) v = incidentSum l (g.vertex v) := by
      unfold incidentSum
      apply Fintype.sum_equiv g.edge
      intro e
      rw [g.preserves_incidence]
    intro v w hw
    dsimp only at hw
    rw [hsum, hsum] at hw
    exact g.vertex.injective (hsep hw)

private def involutionEquiv (f : Fin n → Fin n) (h : ∀ i, f (f i) = i) :
    Fin n ≃ Fin n :=
  ⟨f, f, h, h⟩

private def vSwap01 (i : Vertex) : Vertex :=
  (#v[0, 2, 1, 3, 4, 6, 5, 7] : Vector Vertex 8).get i

private def eSwap01 (i : Edge) : Edge :=
  (#v[1, 0, 2, 5, 6, 3, 4, 7, 9, 8, 11, 10] : Vector Edge 12).get i

private def vSwap12 (i : Vertex) : Vertex :=
  (#v[0, 1, 4, 5, 2, 3, 6, 7] : Vector Vertex 8).get i

private def eSwap12 (i : Edge) : Edge :=
  (#v[0, 2, 1, 4, 3, 8, 9, 10, 5, 6, 7, 11] : Vector Edge 12).get i

set_option maxHeartbeats 1000000 in
private def swapCubeAxes01 : CubeSymmetry where
  vertex := involutionEquiv vSwap01 (by intro i; fin_cases i <;> decide)
  edge := involutionEquiv eSwap01 (by intro i; fin_cases i <;> decide)
  fixes_zero := by decide
  preserves_incidence := by
    intro v e
    fin_cases v <;> fin_cases e <;> decide

set_option maxHeartbeats 1000000 in
private def swapCubeAxes12 : CubeSymmetry where
  vertex := involutionEquiv vSwap12 (by intro i; fin_cases i <;> decide)
  edge := involutionEquiv eSwap12 (by intro i; fin_cases i <;> decide)
  fixes_zero := by decide
  preserves_incidence := by
    intro v e
    fin_cases v <;> fin_cases e <;> decide

structure OrbitPrefix where
  at1 : Residue
  at2 : Residue
  at4 : Residue
  at7 : Residue
  deriving DecidableEq

def readPrefix (r : Vertex → Residue) : OrbitPrefix :=
  ⟨r 1, r 2, r 4, r 7⟩

def orbitWeights (p : OrbitPrefix) (a b c : Residue) (v : Vertex) : Residue :=
  match v.val with
  | 0 => 0
  | 1 => p.at1
  | 2 => p.at2
  | 3 => a
  | 4 => p.at4
  | 5 => b
  | 6 => c
  | _ => p.at7

private theorem orbitWeights_readPrefix (r : Vertex → Residue) (hr : r 0 = 0) :
    orbitWeights (readPrefix r) (r 3) (r 5) (r 6) = r := by
  funext v
  fin_cases v <;> first | exact hr.symm | rfl

private def CubeSymmetry.identity : CubeSymmetry where
  vertex := Equiv.refl _
  edge := Equiv.refl _
  fixes_zero := rfl
  preserves_incidence _ _ := rfl

def CubeSymmetry.then (g h : CubeSymmetry) : CubeSymmetry where
  vertex := g.vertex.trans h.vertex
  edge := g.edge.trans h.edge
  fixes_zero := by simp [g.fixes_zero, h.fixes_zero]
  preserves_incidence v e := by
    change incident (h.vertex (g.vertex v)) (h.edge (g.edge e)) = _
    rw [h.preserves_incidence, g.preserves_incidence]

private def axisPerm (k : Fin 6) : CubeSymmetry :=
  match k.val with
  | 0 => CubeSymmetry.identity
  | 1 => swapCubeAxes01
  | 2 => swapCubeAxes12
  | 3 => swapCubeAxes12.then swapCubeAxes01
  | 4 => swapCubeAxes01.then swapCubeAxes12
  | _ => (swapCubeAxes01.then swapCubeAxes12).then swapCubeAxes01

private def permutePrefix (k : Fin 6) (p : OrbitPrefix) : OrbitPrefix :=
  match k.val with
  | 0 => p
  | 1 => ⟨p.at2, p.at1, p.at4, p.at7⟩
  | 2 => ⟨p.at1, p.at4, p.at2, p.at7⟩
  | 3 => ⟨p.at2, p.at4, p.at1, p.at7⟩
  | 4 => ⟨p.at4, p.at1, p.at2, p.at7⟩
  | _ => ⟨p.at4, p.at2, p.at1, p.at7⟩

private def scalePrefix (u : Residue) (p : OrbitPrefix) : OrbitPrefix :=
  ⟨u * p.at1, u * p.at2, u * p.at4, u * p.at7⟩

private theorem readPrefix_perm (k : Fin 6) (r : Vertex → Residue) :
    readPrefix (fun v => r ((axisPerm k).vertex v)) = permutePrefix k (readPrefix r) := by
  fin_cases k <;> rfl

private theorem readPrefix_scale (u : Residue) (r : Vertex → Residue) :
    readPrefix (fun v => u * r v) = scalePrefix u (readPrefix r) := rfl

def prefixCode (p : OrbitPrefix) : Nat :=
  2197 * p.at1.val + 169 * p.at2.val + 13 * p.at4.val + p.at7.val

private theorem prefixCode_lt (p : OrbitPrefix) : prefixCode p < 28561 := by
  rcases p with ⟨a, b, c, d⟩
  unfold prefixCode
  dsimp
  omega

private theorem prefixCode_injective : Function.Injective prefixCode := by
  rintro ⟨a, b, c, d⟩ ⟨e, f, g, h⟩ he
  change 2197 * a.val + 169 * b.val + 13 * c.val + d.val =
    2197 * e.val + 169 * f.val + 13 * g.val + h.val at he
  have ha : a = e := Fin.ext (by omega)
  have hb : b = f := Fin.ext (by omega)
  have hc : c = g := Fin.ext (by omega)
  have hd : d = h := Fin.ext (by omega)
  rw [ha, hb, hc, hd]

def prefixOrbitMask (p : OrbitPrefix) : Nat :=
  union (List.finRange 6) fun k =>
    union (List.finRange 12) fun u =>
      2 ^ (prefixCode (scalePrefix u.succ (permutePrefix k p)))

private theorem test_prefixOrbitMask {p : OrbitPrefix} {i : Nat} :
    (prefixOrbitMask p).testBit i = true ↔
      ∃ (k : Fin 6) (u : Fin 12),
        prefixCode (scalePrefix u.succ (permutePrefix k p)) = i := by
  simp only [prefixOrbitMask, test_union, List.mem_finRange, true_and,
    Nat.testBit_two_pow, decide_eq_true_eq]

private theorem scalar_unit (u : Fin 12) :
    ∃ i : Residue, i * u.succ = 1 := by
  fin_cases u <;> decide

/-- An orbit action on the prefix determines a compatible pullback of all eight weights. -/
theorem solves_of_prefixOrbit {p : OrbitPrefix} {r : Vertex → Residue}
    (hr : r 0 = 0) (h : (prefixOrbitMask p).testBit (prefixCode (readPrefix r)) = true)
    (cover : ∀ a b c, Solves (orbitWeights p a b c)) : Solves r := by
  obtain ⟨k, u, hku⟩ := test_prefixOrbitMask.mp h
  have hp := prefixCode_injective hku
  let g := axisPerm k
  obtain ⟨i, hi⟩ := scalar_unit u
  have hu : u.succ ≠ 0 := by
    intro he
    exact Nat.succ_ne_zero _ (congrArg Fin.val he)
  let s (v : Vertex) : Residue := i * r (g.vertex.symm v)
  have hback (v : Vertex) : u.succ * s (g.vertex v) = r v := by
    dsimp only [s]
    rw [Equiv.symm_apply_apply, ← Fin.mul_assoc, Fin.mul_comm u.succ i, hi, Fin.one_mul]
  have hinj : Function.Injective (fun x : Residue => u.succ * x) := by
    intro a b h
    simpa only [← Fin.mul_assoc, hi, Fin.one_mul] using congrArg (fun x => i * x) h
  have hs0 : s 0 = 0 := by
    apply hinj
    have hg : g.vertex 0 = 0 := g.fixes_zero
    simpa only [Fin.mul_zero, hg, hr] using hback 0
  have hprefix : permutePrefix k (readPrefix s) = permutePrefix k p := by
    have hread : readPrefix (fun v => u.succ * s (g.vertex v)) = readPrefix r :=
      congrArg readPrefix (funext hback)
    rw [readPrefix_scale, readPrefix_perm, ← hp] at hread
    generalize permutePrefix k (readPrefix s) = x at hread ⊢
    generalize permutePrefix k p = y at hread ⊢
    cases x with
    | mk a b c d =>
      cases y with
      | mk e f h i =>
        simp only [scalePrefix, OrbitPrefix.mk.injEq] at hread
        rw [hinj hread.1, hinj hread.2.1, hinj hread.2.2.1, hinj hread.2.2.2]
  have hperm : Function.Injective (permutePrefix k) := by
    fin_cases k <;> rintro ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ h <;>
      simp [permutePrefix] at h ⊢ <;> tauto
  have hps : readPrefix s = p := hperm hprefix
  have hsolve : Solves s := by
    rw [← orbitWeights_readPrefix s hs0, hps]
    exact cover _ _ _
  have hsolved := g.solves_pullback _ (solves_scale u.succ hu s hsolve)
  exact (funext hback) ▸ hsolved

/-- Add whole orbits only when they are disjoint from the accumulated orbits. -/
def partitionScan : List OrbitPrefix → Nat → Option Nat
  | [], seen => some seen
  | p :: ps, seen =>
    let mask := prefixOrbitMask p
    if seen &&& mask == 0 then partitionScan ps (seen ||| mask) else none

private theorem partitionScan_bits {ps : List OrbitPrefix} {seen result : Nat}
    (h : partitionScan ps seen = some result) (i : Nat) :
    (result.testBit i = true ↔ seen.testBit i = true ∨
      ∃ p ∈ ps, (prefixOrbitMask p).testBit i = true) ∧
    (seen.testBit i = true → ∀ p ∈ ps, (prefixOrbitMask p).testBit i = false) ∧
    (ps.filter fun p => (prefixOrbitMask p).testBit i).length ≤ 1 := by
  induction ps generalizing seen with
  | nil =>
    injection h with he
    subst result
    simp
  | cons p ps ih =>
    unfold partitionScan at h
    dsimp only at h
    split at h
    next hd =>
      obtain ⟨he, hx, hlen⟩ := ih h
      have hdisj : (seen.testBit i && (prefixOrbitMask p).testBit i) = false := by
        rw [← Nat.testBit_and, beq_iff_eq.mp hd, Nat.zero_testBit]
      refine ⟨?_, ?_, ?_⟩
      · simpa only [Nat.testBit_or, Bool.or_eq_true, List.mem_cons, exists_eq_or_imp,
          or_assoc] using he
      · intro hs q hq
        rcases List.mem_cons.mp hq with rfl | hq
        · simpa [hs] using hdisj
        · exact hx (by simp [Nat.testBit_or, hs]) q hq
      · by_cases hp : (prefixOrbitMask p).testBit i = true
        · have hnone (q : OrbitPrefix) (hq : q ∈ ps) :
              (prefixOrbitMask q).testBit i = false :=
            hx (by simp [Nat.testBit_or, hp]) q hq
          have hempty : (ps.filter fun q => (prefixOrbitMask q).testBit i) = [] := by
            apply List.filter_eq_nil_iff.mpr
            intro q hq
            simp [hnone q hq]
          simp [hp, hempty]
        · simpa [List.filter_cons, Bool.eq_false_of_not_eq_true hp] using hlen
    next => contradiction

theorem partition_cover {ps : List OrbitPrefix}
    (h : partitionScan ps 0 = some (full 28561)) (q : OrbitPrefix) :
    ∃ p ∈ ps, (prefixOrbitMask p).testBit (prefixCode q) = true := by
  have he := (partitionScan_bits h (prefixCode q)).1
  have hf : (full 28561).testBit (prefixCode q) = true := by
    simp only [full, Nat.testBit_two_pow_sub_one, decide_eq_true (prefixCode_lt q)]
  simpa using he.mp hf

theorem partitionScan_append (xs ys : List OrbitPrefix) (seen : Nat) :
    partitionScan (xs ++ ys) seen =
      (partitionScan xs seen).bind (partitionScan ys) := by
  induction xs generalizing seen with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.cons_append, partitionScan]
    split
    next => exact ih _
    next => rfl

end D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Internal
