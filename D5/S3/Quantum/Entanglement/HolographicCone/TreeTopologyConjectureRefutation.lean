/- GID: D5/S3/Quantum/Entanglement/HolographicCone/TreeTopologyConjectureRefutation
   generality: I
   mirror-B: D5/B/S3/Quantum/Entanglement/HolographicCone/TreeTopologyConjectureRefutation
   mirror-E: none(waiver:kernel-checked-refutation)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Quantum/Entanglement/HolographicCone/TreeTopologyConjectureRefutation.claim; result=D5/S3/Quantum/Entanglement/HolographicCone/TreeTopologyConjectureRefutation.result; claim=D5/S3/Quantum/Entanglement/HolographicCone/TreeTopologyConjectureRefutation.claim
   digest: Six-party holographic extreme ray #111 admits no finite tree realization, refuting Conjecture (C3). -/

module

public import D5.S3.Quantum.Entanglement.HolographicCone.TreeRefutation.GraphModel
import all D5.S3.Quantum.Entanglement.HolographicCone.TreeRefutation.CutTheory
import all D5.S3.Quantum.Entanglement.HolographicCone.TreeRefutation.RayWitness
import all D5.S3.Quantum.Entanglement.HolographicCone.TreeRefutation.DpllChecker

/-!
# Refutation of the tree topology conjecture

The cut convention counts each undirected crossing edge once. Labels may occur on
arbitrarily many vertices. The witness is six-party ray 111 of He et al.
The obstruction applies to acyclic positive support, including disconnected
forests. Hence it also covers tree topologies with zero-weight edges.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
open scoped BigOperators

namespace D5.S3.Quantum.Entanglement.HolographicCone.TreeTopologyConjectureRefutation

public section

/-- Conjecture (C3) of Hernández-Cuenca, Hubeny and Rota. -/
@[expose]
def claim : Prop :=
  ∀ (N : ℕ) (S : Finset (Fin (N + 1)) → ℝ), 1 ≤ N →
    IsNowhereZero N S → IsExtremeRayHEC N S →
    ∃ T : GraphModel N, IsTreeModel T ∧ ∀ X, entropy T X = S X

end

private theorem isAcyclic_of_isTreeModel {N : ℕ} {G : GraphModel N}
    (h : IsTreeModel G) : (support G).IsAcyclic := by
  obtain ⟨T, ht, hsub⟩ := h
  exact ht.isAcyclic.anti hsub

section RayObstruction
variable {G : GraphModel 6}
local notation "V" => Fin G.numVerts

private noncomputable def canonicalSignature (G : GraphModel 6) (v : Fin G.numVerts) :
    Fin 128 → Bool := fun x => bit (G := G) (side G (coalition x)) v

private theorem canonical_compat (hG : ∀ X, entropy G X = ray X) {u v : V}
    (h : (support G).Adj u v) :
    Compatible (canonicalSignature G u) (canonicalSignature G v) := by
  constructor
  · intro x y ht
    have h' := (tight_submod (G := G) (X := coalition x) (Y := coalition y)
      (by simpa only [hG] using ht)).2 u v h
    simpa [canonicalSignature, bit] using h'
  · intro x y ht
    have h' := tight_posimod (G := G) (X := coalition x) (Y := coalition y)
      (by simpa only [hG] using ht) u v h
    simpa [canonicalSignature, bit] using h'

private theorem canonical_terminal {v : V} {p : Fin 7} (hp : v ∈ side G {p}) :
    canonicalSignature G v = terminalSignature p := by
  funext x
  simp [canonicalSignature, terminalSignature, bit, terminal_bit hp, coalition, subsetOfMask]

private theorem gain_agrees (hG : ∀ X, entropy G X = ray X) (X : Finset (Fin 7)) :
    cutGain (G := G) X = rayGain X := by simp [cutGain, rayGain, hG]

private theorem canonical_conditions (hG : ∀ X, entropy G X = ray X)
    (hpair : PairAdd G) {v : V} (hv : v ∈ bulk G) :
    SignatureConditions (canonicalSignature G v) := by
  have hbit (x : Fin 128) :
      canonicalSignature G v x = true ↔ v ∈ side G (coalition x) := by
    simp [canonicalSignature, bit]
  have hnot (x : Fin 128) :
      canonicalSignature G v x = false ↔ v ∉ side G (coalition x) := by
    simp [canonicalSignature, bit]
  constructor
  · exact (hnot _).mpr (by simp [coalition_zero, side_empty])
  · exact (hbit _).mpr (by rw [coalition_full]; exact (Finset.mem_sdiff.mp hv).1)
  · exact fun x h => (hnot x).mpr (bulk_zero_gain hpair ((gain_agrees hG _).trans h) hv)
  · exact fun x y h hx => (hbit y).mpr (side_mono h ((hbit x).mp hx))
  · intro x y h hx
    exact (hnot y).mpr (Finset.disjoint_left.mp (side_disjoint (G := G) h) ((hbit x).mp hx))
  · intro x y z hu ht
    simp only [canonicalSignature, hu]
    rw [(tight_submod (G := G) (X := coalition x) (Y := coalition y)
      (by simpa only [hG, hu] using ht)).1, bit_union]
  · intro a b c ab ac bc abc hab hac hbc habc hd₁ hd₂ hd₃ ht
    simp only [canonicalSignature, hab, hac, hbc, habc]
    rw [(tight_mmi (G := G) hd₁ hd₂ hd₃
      (by simpa only [hG, hab, hac, hbc, habc] using ht)).1, bit_union, bit_union]

private theorem ray_no_forest (hG : ∀ X, entropy G X = ray X)
    (hacyc : (support G).IsAcyclic) : False := by
  classical
  have hpair : PairAdd G := by
    intro p q h
    simpa only [hG] using ray_pairAdd p q h
  obtain ⟨root, hroot⟩ := bulk_nonempty hpair 0 (by
    rw [hG]
    apply ray_nowhere_zero
    · exact Finset.singleton_nonempty _
    · decide)
  have hex (v : V) (hv : v ∈ bulk G) :
      ∃ i : Fin 415, signature i = canonicalSignature G v :=
    signature_index (canonical_conditions hG hpair hv)
  let index (v : V) : Fin 415 :=
    if hv : v ∈ bulk G then (hex v hv).choose else 0
  have hi (v : V) (hv : v ∈ bulk G) : signature (index v) = canonicalSignature G v := by
    simpa only [index, dite_eq_left hv] using (hex v hv).choose_spec
  have hbit {v : V} (hv : v ∈ bulk G) (x : Fin 128) :
      signature (index v) x = true ↔ v ∈ side G (coalition x) := by
    rw [hi v hv]
    simp [canonicalSignature, bit]
  have hnot {v : V} (hv : v ∈ bulk G) (x : Fin 128) :
      signature (index v) x = false ↔ v ∉ side G (coalition x) := by
    rw [hi v hv]
    simp [canonicalSignature, bit]
  let Blocked (v : V) (w : (support G).Walk root v) : Prop :=
    v ∈ bulk G ∧ w.IsPath ∧ ∃ x, ProfileCoalition x ∧ v ∈ side G (coalition x) ∧
      rayGain (coverage (index v) x) = 0 ∧
      (w.Nil ∨ w.penultimate ∉ side G (coalition x))
  have hinit : Blocked root .nil := by
    obtain ⟨x,hx,hsg,hg⟩ := coverage_root (index root)
    exact ⟨hroot,by simp,x,hx,(hbit hroot x).mp hsg,hg,Or.inl .nil⟩
  have extend (v : V) (w : (support G).Walk root v) (hw : Blocked v w) :
      ∃ u, ∃ z : (support G).Walk root u, Blocked u z ∧ w.length < z.length := by
    obtain ⟨hB, hpath, x, _, hX, hzero, hback⟩ := hw
    let X := coalition x
    let L := touching G X (component G X v)
    have hL : 0 < cutGain (G := G) L := touches_positive hpair hB hX
    have hout : ¬ L ⊆ coverage (index v) x := by
      intro hh
      have hm := cutGain_mono (G := G) hh
      rw [gain_agrees hG (coverage (index v) x), hzero] at hm
      exact (not_lt_of_ge hm) hL
    obtain ⟨p,hpL,hpout⟩ := Finset.not_subset.mp hout
    obtain ⟨hpX, t, ht, s, hs, hts⟩ := mem_touching.mp hpL
    obtain ⟨q,hq⟩ := mem_component.mp ht
    have hT := hq t q.end_mem_support
    have hin : p ∈ coverage (index t) x := by
      apply coverage_terminal (i := index t) ?_ ?_ hpX
      · rw [hi t hT.1, ← canonical_terminal hs]
        exact canonical_compat hG hts
      · rw [hi t hT.1, ← canonical_terminal hs]
        exact canonical_compat hG hts.symm
    let qp := q.toPath
    have hqp (z : V) (hz : z ∈ qp.val.support) : z ∈ bulk G ∧ z ∈ side G X :=
      hq z (q.support_toPath_subset_support hz)
    have haway : w.Nil ∨ w.penultimate ∉ qp.val.support :=
      hback.imp id (fun hn hm => hn (hqp _ hm).2)
    have happ := append_away hacyc w qp.val hpath qp.property haway
    obtain ⟨a,b,z,hz,hlt,hprev,ha,hb,hno,hyes,_⟩ :=
      first_change (fun i => p ∈ coverage (index i) x)
        (fun i => i ∈ bulk G ∧ i ∈ side G X) w qp.val happ hpout hin hqp
    have hbsealed : ∃ y, ProfileCoalition y ∧ signature (index b) y = true ∧
        signature (index a) y = false ∧ rayGain (coverage (index b) y) = 0 := by
      by_contra hn
      exact hno (coverage_child (i := index a) (j := index b) hn hyes)
    obtain ⟨y,hy,hby,hay,hgy⟩ := hbsealed
    exact ⟨b,z,⟨hb.1,hz,y,hy,(hbit hb.1 y).mp hby,hgy,
      Or.inr (by rw [hprev]; exact (hnot ha.1 y).mp hay)⟩,hlt⟩
  have unbounded (n : ℕ) :
      ∃ v, ∃ w : (support G).Walk root v, Blocked v w ∧ n ≤ w.length := by
    induction n with
    | zero => exact ⟨root,.nil,hinit,Nat.zero_le _⟩
    | succ n ih =>
      obtain ⟨v,w,hw,hn⟩ := ih
      obtain ⟨u,z,hz,hlt⟩ := extend v w hw
      exact ⟨u,z,hz,Nat.succ_le_of_lt (lt_of_le_of_lt hn hlt)⟩
  obtain ⟨v,w,hw,hlen⟩ := unbounded G.numVerts
  have hc : w.support.toFinset.card ≤ G.numVerts := by
    simpa using Finset.card_le_univ w.support.toFinset
  rw [List.toFinset_card_of_nodup hw.2.1.support_nodup, SimpleGraph.Walk.length_support] at hc
  omega

end RayObstruction

public section

/-- The nowhere-zero six-party ray 111 cannot be realized on a finite tree. -/
theorem result : ¬ claim := by
  intro h
  obtain ⟨T,ht,hT⟩ := h 6 ray (by decide) ray_nowhere_zero ray_extreme
  exact ray_no_forest hT (isAcyclic_of_isTreeModel ht)

end

example :
    (∀ X, entropy rayGraph X = ray X) ∧ IsNowhereZero 6 ray ∧ IsExtremeRayHEC 6 ray ∧ ¬ claim :=
  ⟨ray_graph_entropy, ray_nowhere_zero, ray_extreme, result⟩

-- The path uses both edges 0–1 and 1–2, with capacities 1 and 0.
example : ∃ G : GraphModel 1, IsTreeModel G ∧ ¬ (support G).Connected := by
  let w (u v : Fin 3) : ℝ := if (u = 0 ∧ v = 1) ∨ (v = 0 ∧ u = 1) then 1 else 0
  let G : GraphModel 1 :=
    { numVerts := 3
      w := w
      nonneg := by
        intro u v
        dsimp [w]
        split <;> norm_num
      symm := by intro u v; simp [w, or_comm]
      diag := by intro u; fin_cases u <;> norm_num [w]
      label := fun v => if v = 0 then some 0 else if v = 2 then some 1 else none
      appears := by
        intro p
        fin_cases p
        · exact ⟨0, rfl⟩
        · exact ⟨2, rfl⟩ }
  refine ⟨G, ⟨SimpleGraph.pathGraph 3, SimpleGraph.isTree_pathGraph_add_one 2, ?_⟩, ?_⟩
  · intro u v h
    change 0 < w u v at h
    dsimp [w] at h
    split at h
    · rename_i edge
      rcases edge with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rw [SimpleGraph.pathGraph_adj] <;> decide
    · exact (lt_irrefl 0 h).elim
  · intro h
    apply h.preconnected.not_isIsolated (2 : Fin 3)
    intro v
    change ¬ 0 < w 2 v
    norm_num [w]

end D5.S3.Quantum.Entanglement.HolographicCone.TreeTopologyConjectureRefutation

-- The required GID header keeps the utility selectors on a single line.
set_option linter.style.longLine.maxLineLength 316
