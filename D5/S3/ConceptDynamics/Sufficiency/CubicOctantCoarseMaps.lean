/- GID: D5/S3/ConceptDynamics/Sufficiency/CubicOctantCoarseMaps
   generality: G
   mirror-B: D5/B/S3/ConceptDynamics/Sufficiency/CubicOctantCoarseMaps
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Proper cube rotations and locality determine the attainable coarse octant maps. -/
module

public import D5.S3.ConceptDynamics.Sufficiency.BlockOccupancyDescent
public import D5.S3.ConceptDynamics.Sufficiency.FullBlockOccupancyDescent
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.InformationTheory.Hamming

/-! Write each voxel coordinate as `2 * j + u`. A signed axis permutation
acts on the octant bits `j` and the within-octant bits `u` by the same rule. -/

@[expose] public section

set_option autoImplicit false

namespace D5.S3.ConceptDynamics.Sufficiency.CubicOctantCoarseMaps

open BlockOccupancyDescent FullBlockOccupancyDescent

abbrev Octant := Fin 3 → Bool
abbrev VoxelBlock := Fin 8 → ZMod 2
abbrev Tile := Octant → VoxelBlock
abbrev Summary := Octant → Bool

/-- The octant action of an axis permutation and an axis reversal mask. -/
def signedOctant (axes : Equiv.Perm (Fin 3)) (flips : Octant) : Octant → Octant :=
  fun j k => Bool.xor (flips k) (j (axes k))

/-- Orientation preservation equates the permutation sign with flip parity. -/
def proper (axes : Equiv.Perm (Fin 3)) (flips : Octant) : Prop :=
  Equiv.Perm.sign axes = if Bool.xor (flips 0) (Bool.xor (flips 1) (flips 2)) then -1 else 1

/-- Binary complement on all three axes. -/
def antipode (j : Octant) : Octant := fun k => !(j k)

/-- Reindex the eight possible internal bit triples by `Fin 8`. -/
noncomputable def blockIndex : Octant ≃ Fin 8 :=
  Fintype.equivFinOfCardEq (by simp [Octant])

/-- Pull back the voxel array along the same octant action on both binary digits. -/
noncomputable def voxelPullback (r : Octant → Octant) : Tile →ₗ[ZMod 2] Tile :=
  LinearMap.pi fun j => LinearMap.pi fun k =>
    (LinearMap.proj (blockIndex (r (blockIndex.symm k))) : VoxelBlock →ₗ[ZMod 2] ZMod 2).comp
      (LinearMap.proj (r j))

/-- Use the full-mask test when `full` is true, and the nonzero test otherwise. -/
def octantReadout (full : Bool) (x : Tile) : Summary :=
  if full then targetOccupancy (1 : VoxelBlock) x else occupancy x

/-- An output block depends only on input blocks at the specified Hamming radius. -/
def LocalAt (radius : ℕ) (T : Tile →ₗ[ZMod 2] Tile) : Prop :=
  ∀ j x y, (∀ i, hammingDist j i ≤ radius → x i = y i) → T x j = T y j

private theorem signed_surjective (p : Equiv.Perm (Fin 3)) (s : Octant) :
    Function.Surjective (signedOctant p s) := by
  intro y
  refine ⟨fun k => Bool.xor (s (p.symm k)) (y (p.symm k)), ?_⟩
  funext k
  simp only [signedOctant, Equiv.symm_apply_apply]
  cases s k <;> cases y k <;> rfl

private theorem antipode_commutes (p : Equiv.Perm (Fin 3)) (s x : Octant) :
    antipode (signedOctant p s x) = signedOctant p s (antipode x) := by
  funext k
  change (!(Bool.xor (s k) (x (p k)))) = Bool.xor (s k) (!(x (p k)))
  cases s k <;> cases x (p k) <;> rfl

private theorem from_base (x : Octant) :
    ∃ p : Equiv.Perm (Fin 3), proper p x ∧ signedOctant p x (fun _ => false) = x := by
  by_cases hp : Bool.xor (x 0) (Bool.xor (x 1) (x 2)) = true
  · refine ⟨Equiv.swap 0 1, ?_, ?_⟩
    · simp [proper, hp, Equiv.Perm.sign_swap (by decide : (0 : Fin 3) ≠ 1)]
    · funext k
      simp [signedOctant]
  · refine ⟨1, ?_, ?_⟩
    · simp [proper, hp]
    · funext k
      simp [signedOctant]

private theorem fixed_at_base (v : Octant)
    (h : ∀ p s, proper p s → signedOctant p s (fun _ => false) = (fun _ => false) →
      signedOctant p s v = v) : v = (fun _ => false) ∨ v = (fun _ => true) := by
  let cycle : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
  have hcycle : proper cycle (fun _ => false) := by
    simp [proper, cycle, Equiv.Perm.sign_swap (by decide : (0 : Fin 3) ≠ 1),
      Equiv.Perm.sign_swap (by decide : (1 : Fin 3) ≠ 2)]
  have hv := h cycle (fun _ => false) hcycle rfl
  have hsame (k : Fin 3) : v (cycle k) = v k := by
    have hk := congrFun hv k
    simpa only [signedOctant, Bool.false_xor] using hk
  have hone : v 1 = v 0 := hsame 0
  have htwo : v 2 = v 0 := (hsame 1).trans hone
  have hall : v = fun _ => v 0 := by
    funext k
    have hk : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases hk with rfl | rfl | rfl
    · rfl
    · exact hone
    · exact htwo
  cases hzero : v 0
  · exact Or.inl (by simpa [hzero] using hall)
  · exact Or.inr (by simpa [hzero] using hall)

private theorem fine_eval (r : Octant → Octant) (x : Tile) (j : Octant) (k : Fin 8) :
    voxelPullback r x j k = x (r j) (blockIndex (r (blockIndex.symm k))) := rfl

private theorem readout_pullback (full : Bool) (r : Octant → Octant)
    (hr : Function.Surjective r) (x : Tile) :
    octantReadout full (voxelPullback r x) = octantReadout full x ∘ r := by
  have test (j : Octant) (a : ZMod 2) : voxelPullback r x j = (fun _ => a) ↔
      x (r j) = (fun _ => a) := by
    constructor
    · intro h
      funext k
      obtain ⟨u, hu⟩ := hr (blockIndex.symm k)
      have he := congrFun h (blockIndex u)
      simpa only [fine_eval, Equiv.symm_apply_apply, hu, Equiv.apply_symm_apply] using he
    · intro h
      funext k
      rw [fine_eval, h]
  funext j
  cases full
  · change decide (voxelPullback r x j ≠ 0) = decide (x (r j) ≠ 0)
    by_cases hx : x (r j) = 0
    · have hy : voxelPullback r x j = 0 := (test j 0).2 hx
      simp [hx, hy]
    · have hy : voxelPullback r x j ≠ 0 := mt (test j 0).1 hx
      simp [hx, hy]
  · change decide (voxelPullback r x j = 1) = decide (x (r j) = 1)
    by_cases hx : x (r j) = 1
    · have hy : voxelPullback r x j = 1 := (test j 1).2 hx
      simp [hx, hy]
    · have hy : voxelPullback r x j ≠ 1 := mt (test j 1).1 hx
      simp [hx, hy]

private def inflate (b : Summary) : Tile := fun j => if b j then 1 else 0

private theorem readout_inflate (full : Bool) (b : Summary) :
    octantReadout full (inflate b) = b := by
  have hn : (1 : VoxelBlock) ≠ 0 := by decide
  funext j
  cases full <;> cases hb : b j <;>
    simp [octantReadout, inflate, occupancy, targetOccupancy, hb, hn, Ne.symm hn]

private theorem coarse_rows (full : Bool) (T : Tile →ₗ[ZMod 2] Tile) (g : Summary → Summary)
    (h : octantReadout full ∘ T = g ∘ octantReadout full) (j : Octant) :
    (∀ b, g b j = false) ∨ ∃ i, ∀ b, g b j = b i := by
  have eval (b : Summary) : octantReadout full (T (inflate b)) j = g b j := by
    simpa only [Function.comp_apply, readout_inflate] using congrFun (congrFun h (inflate b)) j
  cases full
  · have hrows := (descends_iff_zero_or_invertible_copy (by decide : 2 ≤ 8) T).1 ⟨g, h⟩ j
    rcases hrows with hz | ⟨i, L, hL⟩
    · exact Or.inl fun b => by simp [← eval, octantReadout, occupancy, hz]
    · right
      refine ⟨i, fun b => ?_⟩
      rw [← eval]
      change decide (T (inflate b) j ≠ 0) = b i
      rw [hL]
      cases hb : b i <;> simp [inflate, hb, L.map_eq_zero_iff, show (1 : VoxelBlock) ≠ 0 by decide]
  · have hrows := (descends_iff_avoids_target_or_invertible_copy (by decide : 2 ≤ 8)
      1 (by decide) T).1 ⟨g, h⟩ j
    rcases hrows with hz | ⟨i, L, hfix, hL⟩
    · exact Or.inl fun b => by simp [← eval, octantReadout, targetOccupancy, hz]
    · right
      refine ⟨i, fun b => ?_⟩
      rw [← eval]
      change decide (T (inflate b) j = 1) = b i
      have hf : L (inflate b i) = 1 ↔ inflate b i = 1 :=
        ⟨fun he => L.injective (he.trans hfix.symm), fun he => (congrArg L he).trans hfix⟩
      rw [hL]
      have he : decide (inflate b i = (1 : VoxelBlock)) = b i :=
        congrFun (readout_inflate true b) i
      exact (Bool.eq_iff_iff.mpr (by simpa only [decide_eq_true_eq] using hf)).trans he

/-- At every radius, zero and identity are realizable. The antipodal pullback
is realizable exactly when the radius includes the opposite octant. -/
theorem realizable_iff (full : Bool) (radius : ℕ) (g : Summary → Summary) :
    (∃ T : Tile →ₗ[ZMod 2] Tile,
      (∀ p s, proper p s → T.comp (voxelPullback (signedOctant p s)) =
        (voxelPullback (signedOctant p s)).comp T) ∧
      LocalAt radius T ∧ octantReadout full ∘ T = g ∘ octantReadout full) ↔
    g = (fun _ _ => false) ∨ g = id ∨ (3 ≤ radius ∧ g = fun b => b ∘ antipode) := by
  classical
  constructor
  · rintro ⟨T, hcomm, hlocal, hdescent⟩
    have equiv (p : Equiv.Perm (Fin 3)) (s : Octant) (hp : proper p s)
        (b : Summary) (j : Octant) : g (b ∘ signedOctant p s) j = g b (signedOctant p s j) := by
      let r := signedOctant p s
      let x := inflate b
      have hx : octantReadout full x = b := readout_inflate full b
      have hd (y : Tile) : octantReadout full (T y) = g (octantReadout full y) :=
        congrFun hdescent y
      have hc : T (voxelPullback r x) = voxelPullback r (T x) :=
        LinearMap.congr_fun (hcomm p s hp) x
      have pull := readout_pullback full r (signed_surjective p s)
      have he : g (b ∘ r) = g b ∘ r := by
        rw [← hx, ← pull x, ← hd, hc, pull, hd]
      exact congrFun he j
    let base : Octant := fun _ => false
    rcases coarse_rows full T g hdescent base with hz | ⟨i, hi⟩
    · left
      funext b j
      obtain ⟨p, hp, hj⟩ := from_base j
      change signedOctant p j base = j at hj
      rw [← hj, ← equiv p j hp b base]
      exact hz _
    · have fixed : i = base ∨ i = antipode base := by
        apply fixed_at_base i
        intro p s hp hb
        have he := equiv p s hp (fun k => decide (k = i)) base
        change signedOctant p s base = base at hb
        rw [hb, hi, hi] at he
        simpa using he
      rcases fixed with rfl | hanti
      · right; left
        funext b j
        obtain ⟨p, hp, hj⟩ := from_base j
        change signedOctant p j base = j at hj
        rw [← hj, ← equiv p j hp b base, hi]
        rfl
      · have hg : g = fun b => b ∘ antipode := by
          funext b j
          obtain ⟨p, hp, hj⟩ := from_base j
          change signedOctant p j base = j at hj
          rw [← hj, ← equiv p j hp b base, hi, hanti]
          exact congrArg b (antipode_commutes p j base).symm
        right; right
        refine ⟨?_, hg⟩
        by_contra hl
        have hdist : hammingDist base (antipode base) = 3 := by decide
        let b : Summary := fun j => decide (j = antipode base)
        have hf : T (inflate (fun _ => false)) base = T (inflate b) base := by
          apply hlocal
          intro j hj
          have hne : j ≠ antipode base := by
            intro he
            subst j
            omega
          simp [inflate, b, hne]
        have hm (c : Summary) : octantReadout full (T (inflate c)) base = g c base := by
          simpa only [Function.comp_apply, readout_inflate] using
            congrFun (congrFun hdescent (inflate c)) base
        have he : g (fun _ => false) base = g b base := by
          rw [← hm, ← hm]
          cases full <;> simp [octantReadout, occupancy, targetOccupancy, hf]
        simp [hg, b] at he
  · rintro (rfl | rfl | ⟨hradius, rfl⟩)
    · refine ⟨0, ?_, ?_, ?_⟩
      · intro p s hp
        simp
      · intro j x y h
        rfl
      · have hn : (1 : VoxelBlock) ≠ 0 := by decide
        funext x j
        cases full <;> simp [octantReadout, occupancy, targetOccupancy, Ne.symm hn]
    · refine ⟨LinearMap.id, ?_, ?_, rfl⟩
      · intro p s hp
        simp
      · intro j x y h
        exact h j (by simp)
    · refine ⟨voxelPullback antipode, ?_, ?_, ?_⟩
      · intro p s hp
        apply LinearMap.ext
        intro x
        funext j k
        simp only [LinearMap.comp_apply, fine_eval, Equiv.symm_apply_apply, antipode_commutes]
      · intro j x y h
        have hdist : hammingDist j (antipode j) ≤ radius :=
          le_trans hammingDist_le_card_fintype hradius
        funext k
        rw [fine_eval, fine_eval, h _ hdist]
      · have hs : Function.Surjective antipode := by
          intro j
          exact ⟨antipode j, funext fun k => by simp [antipode]⟩
        exact funext (readout_pullback full antipode hs)

#print axioms realizable_iff

end D5.S3.ConceptDynamics.Sufficiency.CubicOctantCoarseMaps
