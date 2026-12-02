/- GID: D5/S3/Combinatorics/Graph/SeymourSharpness/Family
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/SeymourSharpness/Family
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact distance from every minimum root in the decreasing-block family. -/

module

public import D5.S3.Combinatorics.Graph.SeymourSharpness.Construction.Family
public import D5.S3.Combinatorics.Graph.SeymourSharpness.Mstep

/-! Minimum roots, exact directed distance, and finite reindexing of the cyclic block family. -/

@[expose] public section

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.SeymourSharpness

open Omega.Combinatorics.Graph.SeymourSharpness
open D5.S3.Combinatorics.Graph.SeymourSharpness.Mstep

/-- The dependent finite carrier realizes all clauses of the sharpness family. -/
theorem family_sharpness (q r : ℕ) [NeZero q] :
    (∀ x, 3 * r + 2 ≤ outDegree (family q r) x) ∧
    Nat.card {x : Vertex q r // outDegree (family q r) x = 3 * r + 2} = q ∧
    ∀ v : Vertex q r, outDegree (family q r) v = 3 * r + 2 →
      (∃ w, Good (family q r) w ∧ Walk (family q r) r v w) ∧
      (∀ w, Good (family q r) w → ∀ k, Walk (family q r) k v w → r ≤ k) := by
  refine ⟨fun x => (minimum_iff q r x).1,?_,?_⟩
  · rw [Nat.card_congr (Equiv.subtypeEquivRight (fun x => (minimum_iff q r x).2))]
    rw [Nat.card_congr (Equiv.sigmaSubtype (0 : Block r)),Nat.card_zmod]
    simp [blockSize]
  · intro v hv
    have hroot := (minimum_iff q r v).2.mp hv
    have hlower : ∀ w, Good (family q r) w → ∀ k,
        Walk (family q r) k v w → r ≤ k := by
      intro w hw k hwalk
      by_contra hlt
      have hzero : v.1.val = 0 := (ZMod.val_eq_zero _).mpr hroot
      have hbound := walk_block_le q r hwalk (by omega)
      exact bad_before q r w (by omega) hw
    constructor
    · have h₂ : ∀ i : Block r, (i + 1) + 1 ≠ i := by
        intro i h
        exact cycle_asymm r (show cycle r i (i + 1) from rfl) h.symm
      have hA : ∀ i, ∀ ⦃a b⦄, internal q r i a b → ¬ internal q r i b a := by
        intro i a b hab hba
        exact family_asymm q r (x := ⟨i,a⟩) (y := ⟨i,b⟩)
          (Or.inr ⟨rfl,hab⟩) (Or.inr ⟨rfl,hba⟩)
      have hbalance : ∀ i a, outDegree (internal q r i) a =
          secondDegree (internal q r i) a := by
        intro i a
        exact (internal_degrees q r i a).1.trans (internal_degrees q r i a).2.symm
      have hmin : ∀ w, outDegree (family q r) v ≤ outDegree (family q r) w := by
        intro w
        rw [hv]
        exact (minimum_iff q r w).1
      have hwindow : iterateWindow (fun i : Block r => i + 1) 0 1 = cycle r := by
        funext i j
        apply propext
        constructor
        · rintro ⟨t,ht,htm,he⟩
          have : t = 1 := by omega
          change j = i + 1
          simpa only [this,Function.iterate_one] using he
        · intro he
          exact ⟨1,by omega,by omega,he⟩
      have hn : ∀ (i : Block r) t, 1 ≤ t → t ≤ 2 * 1 →
          ((fun i : Block r => i + 1)^[t]) i ≠ i := by
        intro i t ht htm
        have : t = 1 ∨ t = 2 := by omega
        rcases this with rfl | rfl
        · change i + 1 ≠ i
          intro he
          apply h₂ i
          rw [he,he]
        · exact h₂ i
      obtain ⟨k,w,hk,hwalk,hgood⟩ := mstep_minimum_root_bound
        (fun i : Block r => i + 1) 1 (by omega) (internal q r) hn
        (fun _ => inferInstance) hA hbalance v.1 v.2 (by
          simpa only [hwindow,family,Sigma.eta] using hmin)
      rw [hwindow] at hk hwalk hgood
      simp only [Nat.sub_self,Nat.sub_zero] at hk
      have hint : outDegree (internal q r v.1) v.2 = 0 := by
        rw [(internal_degrees q r v.1 v.2).1]
        simp [internalDegree,hroot]
      change k ≤ outDegree (family q r) v / 3 - outDegree (internal q r v.1) v.2 at hk
      rw [hv,hint] at hk
      have hlength : k = r := by
        have := hlower w hgood k hwalk
        omega
      subst k
      exact ⟨w,hgood,hwalk⟩
    · exact hlower

/-- For positive q and natural r, one finite oriented graph realizes all
minimum-root counts and exact nearest-Seymour distances. -/
theorem exists_sharpness (q r : ℕ) (hq : 1 ≤ q) :
    ∃ (n : ℕ) (R : Fin n → Fin n → Prop),
      (∀ ⦃x y⦄, R x y → ¬ R y x) ∧
      (∀ x, 3 * r + 2 ≤ outDegree R x) ∧
      Nat.card {x : Fin n // outDegree R x = 3 * r + 2} = q ∧
      ∀ v : Fin n, outDegree R v = 3 * r + 2 →
        (∃ w, Good R w ∧ Walk R r v w) ∧
        (∀ w, Good R w → ∀ k, Walk R k v w → r ≤ k) := by
  classical
  letI : NeZero q := ⟨by omega⟩
  let V := Vertex q r
  let n := Fintype.card V
  let e : V ≃ Fin n := Fintype.equivFin V
  let R : Fin n → Fin n → Prop := fun x y => family q r (e.symm x) (e.symm y)
  have hd (x : Fin n) : outDegree R x = outDegree (family q r) (e.symm x) :=
    Nat.card_congr (e.symm.subtypeEquiv (fun _ => Iff.rfl))
  have he (x z : Fin n) : ExactSecond R x z ↔
      ExactSecond (family q r) (e.symm x) (e.symm z) := by
    constructor
    · rintro ⟨hne,hnadj,⟨y,hxy,hyz⟩⟩
      exact ⟨fun h => hne (e.symm.injective h),hnadj,⟨e.symm y,hxy,hyz⟩⟩
    · rintro ⟨hne,hnadj,⟨y,hxy,hyz⟩⟩
      refine ⟨fun h => hne (congrArg e.symm h),hnadj,⟨e y,?_,?_⟩⟩
      · simpa only [R,e.symm_apply_apply] using hxy
      · simpa only [R,e.symm_apply_apply] using hyz
  have hs (x : Fin n) : secondDegree R x = secondDegree (family q r) (e.symm x) :=
    Nat.card_congr (e.symm.subtypeEquiv (he x))
  have hg (x : Fin n) : Good R x ↔ Good (family q r) (e.symm x) := by
    unfold Good
    rw [hd,hs]
  obtain ⟨hmin,hcount,hroot⟩ := family_sharpness q r
  refine ⟨n,R,?_,?_,?_,?_⟩
  · intro x y hxy hyx
    exact family_asymm q r hxy hyx
  · intro x
    rw [hd]
    exact hmin _
  · have hc : Nat.card {x : Fin n // outDegree R x = 3 * r + 2} =
        Nat.card {x : V // outDegree (family q r) x = 3 * r + 2} :=
      Nat.card_congr (e.symm.subtypeEquiv (fun x => by rw [hd]))
    exact hc.trans hcount
  · intro v hv
    obtain ⟨hupper,hlower⟩ := hroot (e.symm v) ((hd v).symm.trans hv)
    constructor
    · obtain ⟨w,hw,hwalk⟩ := hupper
      refine ⟨e w,(hg (e w)).mpr (by simpa only [e.symm_apply_apply] using hw),?_⟩
      have hm := walk_map e (S := R) (fun _ _ h => by
        simpa only [R,e.symm_apply_apply] using h) hwalk
      simpa only [e.apply_symm_apply] using hm
    · intro w hw k hwalk
      exact hlower (e.symm w) ((hg w).mp hw) k (walk_map e.symm (fun _ _ h => h) hwalk)

end D5.S3.Combinatorics.Graph.SeymourSharpness
