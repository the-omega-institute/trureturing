/- GID: D5/S3/ConceptDynamics/GraphColoring/RoseWindow/RoseAutBound
   generality: G
   mirror-B: none(waiver:explained-by-rozman-self-reverse-blueprint)
   mirror-E: none(waiver:unbounded-constructive-proof)
   anchors: []
   utility: none
   digest: Local walk invariants bound the order of the full normalized Rose window automorphism group. -/

import D5.S3.ConceptDynamics.GraphColoring.RoseWindow.RoseWalkCoordinates
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Nodup

namespace Rozman

private abbrev G (t : ℕ) (ε : ℤ) := rose (a t ε) (s t ε)
private abbrev ports (t : ℕ) (ε : ℤ) := port (a t ε) (s t ε)
private abbrev root (t : ℕ) : Vertex (N t) := (false, 0)

private theorem port_regular {t : ℕ} {ε : ℤ} (hc : ε * (t : ℤ) ≡ 1 [ZMOD 4])
    (x : Vertex (N t)) :
    Function.Injective (ports t ε x) ∧ ∀ i, (G t ε).Adj x (ports t ε x i) := by
  have hi : ∀ v : QV, Function.Injective (port 16 19 v) := by decide
  have hl : ∀ (v : QV) (i : Fin 4), port 16 19 v i ≠ v := by decide
  have hp (i : Fin 4) : project (ports t ε x i) = port 16 19 (project x) i := by
    rw [project_port, a_mod24 hc, s_mod24 hc]
  refine ⟨fun i j e => hi _ ((hp i).symm.trans ((congrArg project e).trans (hp j))), ?_⟩
  intro i
  exact ⟨fun e => hl _ i ((hp i).symm.trans (congrArg project e)), i, rfl⟩

private theorem exists_portImage {t : ℕ} {ε : ℤ}
    (hc : ε * (t : ℤ) ≡ 1 [ZMOD 4]) (g : NormalizedAut t ε) (x : Vertex (N t))
    (i : Fin 4) : ∃ j, g.val (ports t ε x i) = ports t ε (g.val x) j := by
  obtain ⟨_, j, hj⟩ := (aut_adj g _ _).mpr ((port_regular hc x).2 i)
  exact ⟨j, hj.symm⟩

private noncomputable def portImage {t : ℕ} {ε : ℤ}
    (hc : ε * (t : ℤ) ≡ 1 [ZMOD 4]) (g : NormalizedAut t ε) (x : Vertex (N t))
    (i : Fin 4) : Fin 4 :=
  Classical.choose (exists_portImage hc g x i)

private theorem portImage_spec {t : ℕ} {ε : ℤ} (hc : ε * (t : ℤ) ≡ 1 [ZMOD 4])
    (g : NormalizedAut t ε) (x : Vertex (N t)) (i : Fin 4) :
    g.val (ports t ε x i) = ports t ε (g.val x) (portImage hc g x i) :=
  Classical.choose_spec (exists_portImage hc g x i)

private theorem portImage_injective {t : ℕ} {ε : ℤ}
    (hc : ε * (t : ℤ) ≡ 1 [ZMOD 4]) (g : NormalizedAut t ε) (x : Vertex (N t)) :
    Function.Injective (portImage hc g x) := by
  intro i j h
  apply (port_regular hc x).1
  apply g.val.injective
  rw [portImage_spec hc g x i, portImage_spec hc g x j, h]

private theorem walkEnds_aut {t : ℕ} {ε : ℤ} (hc : ε * (t : ℤ) ≡ 1 [ZMOD 4])
    (g : NormalizedAut t ε) (k : ℕ) (x : Vertex (N t)) :
    List.Perm ((walkEnds (ports t ε) k x).map g.val)
      (walkEnds (ports t ε) k (g.val x)) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    simp only [walkEnds, List.map_flatMap]
    let f := portImage hc g x
    have hfi : Function.Injective f := portImage_injective hc g x
    have hfs := Finite.injective_iff_surjective.mp hfi
    have hp : ((List.finRange 4).map f).Perm (List.finRange 4) := by
      apply (List.perm_ext_iff_of_nodup ((List.nodup_finRange 4).map hfi) (List.nodup_finRange 4)).2
      intro i
      simp only [List.mem_map, List.mem_finRange, true_and, iff_true]
      exact hfs i
    refine List.Perm.trans (l₂ := ((List.finRange 4).map f).flatMap
      (fun i => walkEnds (ports t ε) k (ports t ε (g.val x) i))) ?_ (hp.flatMap_right _)
    rw [List.flatMap_map]
    apply List.Perm.flatMap_left
    intro i _
    change List.Perm _ (walkEnds (ports t ε) k (ports t ε (g.val x) (portImage hc g x i)))
    rw [← portImage_spec hc g x i]
    exact ih _

private theorem walkCount_aut {t : ℕ} {ε : ℤ} (hc : ε * (t : ℤ) ≡ 1 [ZMOD 4])
    (g : NormalizedAut t ε) (k : ℕ) (x y : Vertex (N t)) :
    walkCount (ports t ε) k (g.val x) (g.val y) = walkCount (ports t ε) k x y := by
  unfold walkCount
  rw [← (walkEnds_aut hc g k x).count_eq (g.val y)]
  simp only [List.count_eq_countP, List.countP_map, Function.comp_def]
  apply List.countP_congr
  intro z _
  simp only [beq_iff_eq, g.val.injective.eq_iff]

private def rootPortCoord (i : Fin 4) : WalkCoord := stepCoord walkRoot i
private def twoStepCoord (i j : Fin 4) : WalkCoord := stepCoord (rootPortCoord i) j

private theorem eval_rootPort (t : ℕ) (ε : ℤ) (i : Fin 4) :
    evalCoord t ε (rootPortCoord i) = ports t ε (root t) i := by
  rw [rootPortCoord, eval_step]
  simp [evalCoord, walkRoot]

private theorem eval_twoStep (t : ℕ) (ε : ℤ) (i j : Fin 4) :
    evalCoord t ε (twoStepCoord i j) = ports t ε (ports t ε (root t) i) j := by
  rw [twoStepCoord, eval_step, eval_rootPort]

private theorem rootPortCoord_bound (i : Fin 4) : |(rootPortCoord i).2.1| ≤ 2 :=
  (by decide : ∀ i : Fin 4, |(rootPortCoord i).2.1| ≤ 2) i

private theorem twoStepCoord_bound (i j : Fin 4) : |(twoStepCoord i j).2.1| ≤ 4 := by
  have hi := rootPortCoord_bound i
  have hs := step_e_bound (rootPortCoord i) j
  change |(twoStepCoord i j).2.1| ≤ |(rootPortCoord i).2.1| + 2 at hs
  omega

private def oppositePort (i : Fin 4) : Fin 4 := ![3, 2, 1, 0] i

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem matching_certificate : ∀ i j : Fin 4,
    walkCount (ports 3 (-1)) 6 (ports 3 (-1) (root 3) i) (ports 3 (-1) (root 3) j) = 160
      ↔ j = oppositePort i := by
  intro i
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem twoStep_certificate : ∀ i j l m : Fin 4,
    (∀ k : Fin 4, walkCount (ports 3 (-1)) 3 (ports 3 (-1) (root 3) k)
        (ports 3 (-1) (ports 3 (-1) (root 3) i) j) =
      walkCount (ports 3 (-1)) 3 (ports 3 (-1) (root 3) k)
        (ports 3 (-1) (ports 3 (-1) (root 3) l) m)) →
    ports 3 (-1) (ports 3 (-1) (root 3) i) j =
      ports 3 (-1) (ports 3 (-1) (root 3) l) m := by decide +kernel

private theorem matching_transfer {t : ℕ} {ε : ℤ} (ht : 3 ≤ t) (he : ε = 1 ∨ ε = -1)
    (i j : Fin 4) :
    walkCount (ports t ε) 6 (ports t ε (root t) i) (ports t ε (root t) j) = 160
      ↔ j = oppositePort i := by
  have hi := rootPortCoord_bound i
  have hj := rootPortCoord_bound j
  have h := walkCount_transfer ht he 6 (rootPortCoord i) (rootPortCoord j) (by omega)
  simp only [eval_rootPort] at h
  rw [h]
  exact matching_certificate i j

private theorem twoStep_transfer {t : ℕ} {ε : ℤ} (ht : 3 ≤ t) (he : ε = 1 ∨ ε = -1)
    (i j l m : Fin 4)
    (h : ∀ k : Fin 4, walkCount (ports t ε) 3 (ports t ε (root t) k)
        (ports t ε (ports t ε (root t) i) j) =
      walkCount (ports t ε) 3 (ports t ε (root t) k)
        (ports t ε (ports t ε (root t) l) m)) :
    ports t ε (ports t ε (root t) i) j = ports t ε (ports t ε (root t) l) m := by
  have h₁ := twoStepCoord_bound i j
  have h₂ := twoStepCoord_bound l m
  have e := twoStep_certificate i j l m (fun k => by
    have h₀ := rootPortCoord_bound k
    have hl := walkCount_transfer ht he 3 (rootPortCoord k) (twoStepCoord i j) (by omega)
    have hr := walkCount_transfer ht he 3 (rootPortCoord k) (twoStepCoord l m) (by omega)
    simp only [eval_rootPort, eval_twoStep] at hl hr
    exact hl.symm.trans ((h k).trans hr))
  have hb : |(twoStepCoord i j).2.1| + |(twoStepCoord l m).2.1| ≤ 16 := by omega
  rw [← eval_twoStep, ← eval_twoStep] at e ⊢
  exact (evalCoord_eq_iff ht he hb).mpr
    ((evalCoord_eq_iff (by decide : 3 ≤ 3) (Or.inr rfl) hb).mp e)

private def fixesStar {t : ℕ} {ε : ℤ} (g : NormalizedAut t ε) (x : Vertex (N t)) : Prop :=
  g.val x = x ∧ ∀ y, (G t ε).Adj x y → g.val y = y

private theorem root_extends {t : ℕ} {ε : ℤ} (ht : 3 ≤ t) (he : ε = 1 ∨ ε = -1)
    (hc : ε * (t : ℤ) ≡ 1 [ZMOD 4]) (g : NormalizedAut t ε)
    (hf : fixesStar g (root t)) {y : Vertex (N t)} (hy : (G t ε).Adj (root t) y) :
    fixesStar g y := by
  refine ⟨hf.2 y hy, ?_⟩
  obtain ⟨_, i, rfl⟩ := hy
  intro z hz
  obtain ⟨_, j, rfl⟩ := hz
  have hfix (k : Fin 4) := hf.2 _ ((port_regular hc (root t)).2 k)
  have e := portImage_spec hc g (ports t ε (root t) i) j
  rw [hfix i] at e
  rw [e]
  apply twoStep_transfer ht he
  intro k
  simpa only [hfix k, e] using
    walkCount_aut hc g 3 (ports t ε (root t) k) (ports t ε (ports t ε (root t) i) j)

private def moveTo {t : ℕ} {ε : ℤ} (hc : ε * (t : ℤ) ≡ 1 [ZMOD 4])
    (x : Vertex (N t)) : NormalizedAut t ε :=
  rotation x.2 * (if x.1 then exchange _ _ (s_square hc) (s_mul_a hc) else 1)

private theorem moveTo_root {t : ℕ} {ε : ℤ} (hc : ε * (t : ℤ) ≡ 1 [ZMOD 4])
    (x : Vertex (N t)) : (moveTo hc x).val (root t) = x := by
  rcases x with ⟨d, i⟩
  cases d
  · change (false, 0 + i) = (false, i)
    rw [zero_add]
  · change (true, -s t ε * 0 + i) = (true, i)
    rw [mul_zero, zero_add]

private theorem star_extends {t : ℕ} {ε : ℤ} (ht : 3 ≤ t) (he : ε = 1 ∨ ε = -1)
    (hc : ε * (t : ℤ) ≡ 1 [ZMOD 4]) (g : NormalizedAut t ε)
    {x y : Vertex (N t)} (hf : fixesStar g x) (hy : (G t ε).Adj x y) :
    fixesStar g y := by
  let m := moveTo hc x
  have hm : m.val (root t) = x := moveTo_root hc x
  let h := m⁻¹ * g * m
  have conjugate (v : Vertex (N t)) : m.val (h.val v) = g.val (m.val v) := by
    change m.val (m.val.symm (g.val (m.val v))) = g.val (m.val v)
    exact m.val.apply_symm_apply _
  have hroot : fixesStar h (root t) := by
    constructor
    · apply m.val.injective
      rw [conjugate, hm, hf.1]
    · intro v hv
      apply m.val.injective
      rw [conjugate]
      apply hf.2
      rw [← hm, aut_adj]
      exact hv
  have hpre : (G t ε).Adj (root t) (m.val.symm y) := by
    rw [← aut_adj m, hm, Equiv.apply_symm_apply]
    exact hy
  have hnext := root_extends ht he hc h hroot hpre
  refine ⟨hf.2 y hy, ?_⟩
  intro v hv
  have hp : (G t ε).Adj (m.val.symm y) (m.val.symm v) := by
    rw [← aut_adj m, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact hv
  have e := congrArg m.val (hnext.2 _ hp)
  rw [conjugate, Equiv.apply_symm_apply] at e
  exact e

private theorem root_star_rigid {t : ℕ} [NeZero t] {ε : ℤ}
    (ht : 3 ≤ t) (he : ε = 1 ∨ ε = -1) (hc : ε * (t : ℤ) ≡ 1 [ZMOD 4])
    (g : NormalizedAut t ε) (hg : fixesStar g (root t)) : g = 1 := by
  apply Subtype.ext
  apply Equiv.ext
  intro v
  have hp := (SimpleGraph.reachable_iff_reflTransGen (root t) v).mp
    ((rose_connected (a t ε) (s t ε)).preconnected (root t) v)
  have hv : fixesStar g v := by
    induction hp with
    | refl => exact hg
    | tail _ hadj ih => exact star_extends ht he hc g ih hadj
  exact hv.1

private abbrev RootAction := {f : Fin 4 → Fin 4 //
  Function.Injective f ∧ f 3 = oppositePort (f 0)}

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rootAction_card : Fintype.card RootAction = 8 := by decide +kernel

private noncomputable def encodeAut {t : ℕ} {ε : ℤ} (ht : 3 ≤ t) (he : ε = 1 ∨ ε = -1)
    (hc : ε * (t : ℤ) ≡ 1 [ZMOD 4]) (g : NormalizedAut t ε) : Vertex (N t) × RootAction := by
  let v := g.val (root t)
  let h := (moveTo hc v)⁻¹ * g
  let f := portImage hc h (root t)
  have hroot : h.val (root t) = root t := by
    change (moveTo hc v).val.symm v = root t
    exact (moveTo hc v).val.symm_apply_eq.mpr (moveTo_root hc v).symm
  refine (v, ⟨f, portImage_injective hc h (root t), ?_⟩)
  apply (matching_transfer ht he (f 0) (f 3)).mp
  have e := walkCount_aut hc h 6 (ports t ε (root t) 0) (ports t ε (root t) 3)
  rw [portImage_spec hc h (root t) 0, portImage_spec hc h (root t) 3, hroot] at e
  exact e.trans ((matching_transfer ht he 0 3).mpr rfl)

private theorem encodeAut_injective {t : ℕ} [NeZero t] {ε : ℤ}
    (ht : 3 ≤ t) (he : ε = 1 ∨ ε = -1) (hc : ε * (t : ℤ) ≡ 1 [ZMOD 4]) :
    Function.Injective (encodeAut ht he hc) := by
  intro g g' e
  have ev : g.val (root t) = g'.val (root t) := congrArg Prod.fst e
  have ep (i : Fin 4) : g.val (ports t ε (root t) i) = g'.val (ports t ε (root t) i) := by
    let m := moveTo hc (g.val (root t))
    have ef := congrArg (fun p => p.2.val i) e
    change portImage hc (m⁻¹ * g) (root t) i =
      portImage hc ((moveTo hc (g'.val (root t)))⁻¹ * g') (root t) i at ef
    rw [← ev] at ef
    have eg := portImage_spec hc (m⁻¹ * g) (root t) i
    have eg' := portImage_spec hc (m⁻¹ * g') (root t) i
    have h₁ : (m⁻¹ * g).val (root t) = root t := by
      exact m.val.symm_apply_eq.mpr (moveTo_root hc _).symm
    have h₂ : (m⁻¹ * g').val (root t) = root t := by
      exact m.val.symm_apply_eq.mpr (ev.symm.trans (moveTo_root hc _).symm)
    rw [h₁, ef] at eg
    rw [h₂] at eg'
    exact m.val.symm.injective (eg.trans eg'.symm)
  have h : g'⁻¹ * g = 1 := by
    apply root_star_rigid ht he hc
    refine ⟨?_, ?_⟩
    · change g'.val.symm (g.val (root t)) = root t
      rw [ev, Equiv.symm_apply_apply]
    · rintro y ⟨_, i, rfl⟩
      change g'.val.symm (g.val (ports t ε (root t) i)) = ports t ε (root t) i
      rw [ep, Equiv.symm_apply_apply]
  calc
    g = g' * (g'⁻¹ * g) := by group
    _ = g' := by rw [h, mul_one]

/-- The normalized graph has at most eight automorphisms per image of a root vertex. -/
theorem normalized_full_automorphism_order_upper_bound {t : ℕ} {ε : ℤ}
    (ho : Odd t) (he : ε = 1 ∨ ε = -1) (hc : ε * (t : ℤ) ≡ 1 [ZMOD 4]) :
    FullAutomorphismOrderUpperBound t ε := by
  by_cases ht : 3 ≤ t
  · let : NeZero t := ⟨by omega⟩
    unfold FullAutomorphismOrderUpperBound
    have h := Nat.card_le_card_of_injective (encodeAut ht he hc) (encodeAut_injective ht he hc)
    rw [Nat.card_eq_fintype_card (α := Vertex (N t) × RootAction), Fintype.card_prod, rootAction_card, Fintype.card_prod,
      Fintype.card_bool, ZMod.card] at h
    calc
      Nat.card (NormalizedAut t ε) ≤ 2 * N t * 8 := h
      _ = 384 * t := by unfold N; omega
  · have ht1 : t = 1 := by obtain ⟨k, hk⟩ := ho; omega
    subst t
    have he1 : ε = 1 := by
      rcases he with h | h
      · exact h
      · subst ε
        exact False.elim ((by decide : ¬ (-1 : ℤ) * ↑(1 : ℕ) ≡ 1 [ZMOD 4]) hc)
    subst ε
    change Nat.card (Aut Q) ≤ 384 * 1
    rw [quotient_aut_card]

/-- Every fixed-point-free involution belongs to one of the four lifted classes. -/
theorem normalized_all_involutions_of_odd_parameter {t : ℕ} {ε : ℤ}
    (ho : Odd t) (he : ε = 1 ∨ ε = -1) (hc : ε * (t : ℤ) ≡ 1 [ZMOD 4])
    (g : NormalizedAut t ε) (hg : g ^ 2 = 1) (hf : ∀ x, g.val x ≠ x) :
    ∃ (j : Fin 4) (k : NormalizedAut t ε), k * g * k⁻¹ = normalizedRepresentative hc j := by
  let : NeZero t := ⟨by obtain ⟨k, hk⟩ := ho; omega⟩
  exact normalized_all_involutions hc ho he (normalized_full_automorphism_order_upper_bound ho he hc)
    g hg hf

end Rozman
