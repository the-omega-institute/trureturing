/- GID: D5/S3/Combinatorics/Graph/UnicyclicMinimization/AttachmentGrow
   generality: I
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Assembles all the rooted attachments onto the unique cycle of a minimizer. -/

import Mathlib.Basic.Logic.Lemmas
import D5.S3.Combinatorics.Graph.UnicyclicMinimization.AttachmentExtension
import D5.S3.Combinatorics.Graph.UnicyclicMinimization.MultiPathCount

open SimpleGraph
open D5.S3.Combinatorics.Graph.UnicyclicMinimization.Score (AttachmentStage)

namespace D5.S3.Combinatorics.Graph.UnicyclicMinimization.AttachmentPath

variable {I : Type*} (x p q : I → ℕ)

/-- The cycle vertices, followed by the added vertices indexed by the listed roots. -/
abbrev ListedVertex (rs : List I) :=
  I ⊕ {v : Σ i, AddedVertex (x i) (p i) (q i) // v.1 ∈ rs}

private def atRoot {rs : List I} (i : I) (hi : i ∈ rs)
    (v : BundleVertex (x i) (p i) (q i)) : ListedVertex x p q rs :=
  (place i v).elim Sum.inl (fun z => .inr ⟨⟨i, z⟩, hi⟩)

private theorem atRoot_injective {rs : List I} (i : I) (hi : i ∈ rs) :
    Function.Injective (atRoot x p q i hi) := by
  intro a b h
  apply place_injective i
  unfold atRoot at h
  generalize ha : place i a = va at h ⊢
  generalize hb : place i b = vb at h ⊢
  rcases va with va | va <;> rcases vb with vb | vb
  · exact congrArg Sum.inl (Sum.inl.inj h)
  · cases h
  · cases h
  · exact congrArg Sum.inr ((Sigma.mk.inj_iff.mp (congrArg Subtype.val (Sum.inr.inj h))).2.eq)

/-- The same edge relation as `cycleBundles`, retaining the core and only the
listed fibers of added vertices. -/
def listedGraph (C : SimpleGraph I) (rs : List I) :
    SimpleGraph (ListedVertex x p q rs) where
  Adj v w :=
    (∃ i j : I, v = .inl i ∧ w = .inl j ∧ C.Adj i j) ∨
      (∃ (i : I) (hi : i ∈ rs) (s t : BundleVertex (x i) (p i) (q i)),
        v = atRoot x p q i hi s ∧ w = atRoot x p q i hi t ∧
          (bundleGraph (x i) (p i) (q i)).Adj s t)
  symm := ⟨by
    rintro v w (⟨i, j, hv, hw, h⟩ | ⟨i, hi, s, t, hv, hw, h⟩)
    · exact Or.inl ⟨j, i, hw, hv, h.symm⟩
    · exact Or.inr ⟨i, hi, t, s, hw, hv, h.symm⟩⟩
  loopless := ⟨by
    rintro v (⟨i, j, hv, hw, h⟩ | ⟨i, hi, s, t, hv, hw, h⟩)
    · exact h.ne (Sum.inl.inj (hv.symm.trans hw))
    · exact h.ne (atRoot_injective x p q i hi (hv.symm.trans hw))⟩

private def pushOld {rs : List I} (r : I) : ListedVertex x p q rs → ListedVertex x p q (r :: rs)
  | .inl v => .inl v
  | .inr ⟨v, hv⟩ => .inr ⟨v, List.mem_cons_of_mem r hv⟩

private def pushNew {rs : List I} (r : I) :
    ListedVertex x p q rs ⊕ AddedVertex (x r) (p r) (q r) → ListedVertex x p q (r :: rs)
  | .inl v => pushOld x p q r v
  | .inr z => .inr ⟨⟨r, z⟩, List.mem_cons_self⟩

private theorem pushNew_bijective {rs : List I} {r : I} (hr : r ∉ rs) :
    Function.Bijective (pushNew x p q (rs := rs) r) := by
  constructor
  · rintro ((i | ⟨⟨i, s⟩, hi⟩) | s) ((j | ⟨⟨j, t⟩, hj⟩) | t) h
    · exact congrArg (Sum.inl ∘ Sum.inl) (Sum.inl.inj h)
    · cases h
    · cases h
    · cases h
    · have he : (⟨i, s⟩ : Σ i, AddedVertex (x i) (p i) (q i)) = ⟨j, t⟩ :=
        congrArg Subtype.val (Sum.inr.inj h)
      exact congrArg (Sum.inl ∘ Sum.inr) (Subtype.ext he)
    · have h' := congrArg (fun w => w.val.1) (Sum.inr.inj h)
      change i = r at h'
      exact (hr (h' ▸ hi)).elim
    · cases h
    · have h' := congrArg (fun w => w.val.1) (Sum.inr.inj h)
      change r = j at h'
      exact (hr (h'.symm ▸ hj)).elim
    · have h' := congrArg Subtype.val (Sum.inr.inj h)
      exact congrArg Sum.inr (Sigma.mk.inj_iff.mp h').2.eq
  · rintro (i | ⟨⟨i, s⟩, hi⟩)
    · exact ⟨.inl (.inl i), rfl⟩
    · rcases List.mem_cons.mp hi with rfl | hi
      · exact ⟨.inr s, rfl⟩
      · exact ⟨.inl (.inr ⟨⟨i, s⟩, hi⟩), rfl⟩

private theorem pushOld_atRoot {rs : List I} (r i : I) (hi : i ∈ rs)
    (s : BundleVertex (x i) (p i) (q i)) :
    pushOld x p q r (atRoot x p q i hi s) =
      atRoot x p q i (List.mem_cons_of_mem r hi) s := by
  unfold atRoot
  cases place i s <;> rfl

private theorem pushNew_place {rs : List I} (r : I)
    (s : BundleVertex (x r) (p r) (q r)) :
    pushNew x p q (rs := rs) r (place (.inl r) s) =
      atRoot x p q r List.mem_cons_self s := by
  rcases s with i | l
  · exact Fin.cases rfl (fun _ => rfl) i
  · rfl

private noncomputable def listedStep (C : SimpleGraph I) (rs : List I) (r : I) (hr : r ∉ rs) :
    extendAt (listedGraph x p q C rs) (.inl r) (x r) (p r) (q r) ≃g
      listedGraph x p q C (r :: rs) := by
  let e := Equiv.ofBijective _ (pushNew_bijective x p q hr)
  refine ⟨e, ?_⟩
  intro v w
  change (listedGraph x p q C (r :: rs)).Adj (pushNew x p q r v) (pushNew x p q r w) ↔ _
  rw [extendAt, sup_adj, map_adj, map_adj]
  constructor
  · rintro (⟨i, j, hv, hw, h⟩ | ⟨i, hi, s, t, hv, hw, h⟩)
    · exact Or.inl ⟨.inl i, .inl j, Or.inl ⟨i, j, rfl, rfl, h⟩,
        e.injective hv.symm, e.injective hw.symm⟩
    · rcases List.mem_cons.mp hi with rfl | hi'
      · exact Or.inr ⟨s, t, h, e.injective ((pushNew_place x p q i s).trans hv.symm),
          e.injective ((pushNew_place x p q i t).trans hw.symm)⟩
      · exact Or.inl ⟨atRoot x p q i hi' s, atRoot x p q i hi' t,
          Or.inr ⟨i, hi', s, t, rfl, rfl, h⟩,
          e.injective ((pushOld_atRoot x p q r i hi' s).trans hv.symm),
          e.injective ((pushOld_atRoot x p q r i hi' t).trans hw.symm)⟩
  · rintro (⟨a, b, h, rfl, rfl⟩ | ⟨s, t, h, rfl, rfl⟩)
    · rcases h with ⟨i, j, rfl, rfl, h⟩ | ⟨i, hi, s, t, rfl, rfl, h⟩
      · exact Or.inl ⟨i, j, rfl, rfl, h⟩
      · exact Or.inr ⟨i, List.mem_cons_of_mem r hi, s, t,
          pushOld_atRoot x p q r i hi s, pushOld_atRoot x p q r i hi t, h⟩
    · exact Or.inr ⟨r, List.mem_cons_self, s, t,
        pushNew_place x p q r s, pushNew_place x p q r t, h⟩

private theorem extendAt_map_place {V W : Type*} (e : V ≃ W) (r : V) {x p q : ℕ}
    (s : BundleVertex x p q) : (e.sumCongr (Equiv.refl _)) (place r s) = place (e r) s := by
  rcases s with i | l
  · exact Fin.cases rfl (fun _ => rfl) i
  · rfl

private def extendAt_congr {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (r : V) (r' : W) (hr : e r = r') (x p q : ℕ) :
    extendAt G r x p q ≃g extendAt H r' x p q := by
  let f := e.toEquiv.sumCongr (Equiv.refl (AddedVertex x p q))
  refine ⟨f, ?_⟩
  intro v w
  have fplace (a : BundleVertex x p q) : f (place r a) = place r' a :=
    (extendAt_map_place e.toEquiv r a).trans (congrArg (fun w => place w a) hr)
  change (extendAt H r' x p q).Adj (f v) (f w) ↔ _
  simp only [extendAt, sup_adj]
  rw [map_adj, map_adj, map_adj, map_adj]
  constructor
  · rintro (⟨a, b, h, ha, hb⟩ | ⟨a, b, h, ha, hb⟩)
    · exact Or.inl ⟨e.symm a, e.symm b, e.symm.map_rel_iff.mpr h,
        f.injective (by simpa [f] using ha), f.injective (by simpa [f] using hb)⟩
    · exact Or.inr ⟨a, b, h, f.injective ((fplace a).trans ha),
        f.injective ((fplace b).trans hb)⟩
  · rintro (⟨a, b, h, rfl, rfl⟩ | ⟨a, b, h, rfl, rfl⟩)
    · exact Or.inl ⟨e a, e b, e.map_rel_iff.mpr h, rfl, rfl⟩
    · exact Or.inr ⟨a, b, h, (fplace a).symm,
        (fplace b).symm⟩

private def listedBase (C : SimpleGraph I) : listedGraph x p q C [] ≃g C where
  toEquiv :=
    { toFun := fun v => v.elim id (fun z => (List.not_mem_nil z.property).elim)
      invFun := Sum.inl
      left_inv := by rintro (v | z); exacts [rfl, (List.not_mem_nil z.property).elim]
      right_inv := fun _ => rfl }
  map_rel_iff' := by
    rintro (v | v) (w | w)
    · constructor
      · exact fun h => Or.inl ⟨v, w, rfl, rfl, h⟩
      · rintro (⟨i, j, hi, hj, h⟩ | ⟨i, hi, _, _, _⟩)
        · exact Sum.inl.inj hi ▸ Sum.inl.inj hj ▸ h
        · exact (List.not_mem_nil hi).elim
    · exact (List.not_mem_nil w.property).elim
    · exact (List.not_mem_nil v.property).elim
    · exact (List.not_mem_nil v.property).elim

variable [Fintype I] [DecidableEq I]

/-- Exact graph isomorphism to the existing iterative construction. It
preserves every label of the core. -/
noncomputable def listedGrowIso (C : SimpleGraph I) (rs : List I) (hnd : rs.Nodup) :
    {e : listedGraph x p q C rs ≃g (AttachmentStage.grow C x p q rs).graph //
      ∀ i, e (.inl i) = (AttachmentStage.grow C x p q rs).core i} := by
  induction rs with
  | nil => exact ⟨listedBase x p q C, fun _ => rfl⟩
  | cons r rs ih =>
    obtain ⟨hr, hnd'⟩ := List.nodup_cons.mp hnd
    let oldIso := ih hnd'
    let step := listedStep x p q C rs r hr
    let s := AttachmentStage.grow C x p q rs
    have hr' : oldIso.val (.inl r) = s.core r := oldIso.property r
    let next := extendAt_congr oldIso.val (.inl r) (s.core r) hr' (x r) (p r) (q r)
    have nextCore (i : I) : next (.inl (.inl i)) = .inl (s.core i) :=
      congrArg Sum.inl (oldIso.property i)
    let append := extendAt_iso_bundle s.graph (s.core r) (x r) (p r) (q r)
    refine ⟨step.symm.trans (next.trans append.val), fun i => ?_⟩
    have hi : step.symm (.inl i) = .inl (.inl i) := step.toEquiv.symm_apply_eq.mpr rfl
    change append.val (next (step.symm (.inl i))) =
      D5.S3.Combinatorics.Graph.UnicyclicMinimization.Score.bundleOld (s.core r) (x r) (p r) (q r) (s.core i)
    rw [hi, nextCore, append.property]

private def unplace {x p q : ℕ} : AddedVertex x p q → BundleVertex x p q
  | .inl j => .inl j.succ
  | .inr l => .inr l

private theorem unplace_ne_root {x p q : ℕ} (v : AddedVertex x p q) :
    unplace v ≠ .inl 0 := by
  rcases v with j | l
  · exact fun h => Fin.succ_ne_zero j (Sum.inl.inj h)
  · simp [unplace]

private theorem unplace_injective {x p q : ℕ} :
    Function.Injective (unplace : AddedVertex x p q → BundleVertex x p q) := by
  rintro (i | i) (j | j) h
  · exact congrArg Sum.inl (Fin.succ_injective _ (Sum.inl.inj h))
  · cases h
  · cases h
  · exact congrArg Sum.inr (Sum.inr.inj h)

private def toCycleBundles {rs : List I} :
    ListedVertex x p q rs → CycleBundleVertex x p q
  | .inl i => ⟨i, .inl 0⟩
  | .inr v => ⟨v.val.1, unplace v.val.2⟩

omit [Fintype I] [DecidableEq I] in
private theorem toCycleBundles_atRoot {rs : List I} (i : I) (hi : i ∈ rs)
    (v : BundleVertex (x i) (p i) (q i)) :
    toCycleBundles x p q (atRoot x p q i hi v) = ⟨i, v⟩ := by
  rcases v with j | l
  · exact Fin.cases rfl (fun _ => rfl) j
  · rfl

omit [Fintype I] [DecidableEq I] in
private theorem toCycleBundles_injective (rs : List I) :
    Function.Injective (toCycleBundles x p q (rs := rs)) := by
  rintro (i | ⟨⟨i, s⟩, hi⟩) (j | ⟨⟨j, t⟩, hj⟩) h
  · exact congrArg Sum.inl (Sigma.mk.inj_iff.mp h).1
  · have he : i = j := (Sigma.mk.inj_iff.mp h).1
    subst j
    exact (unplace_ne_root t (Sigma.mk.inj_iff.mp h).2.eq.symm).elim
  · have he : i = j := (Sigma.mk.inj_iff.mp h).1
    subst j
    exact (unplace_ne_root s (Sigma.mk.inj_iff.mp h).2.eq).elim
  · have he : i = j := (Sigma.mk.inj_iff.mp h).1
    subst j
    have he' : s = t := unplace_injective (Sigma.mk.inj_iff.mp h).2.eq
    subst t
    rfl

omit [Fintype I] [DecidableEq I] in
private theorem excluded_root_only {rs : List I}
    (hzero : ∀ i ∉ rs, x i = 0 ∧ p i = 0 ∧ q i = 0)
    (i : I) (hi : i ∉ rs) (s : BundleVertex (x i) (p i) (q i)) : s = .inl 0 := by
  obtain ⟨hx, hp, hq⟩ := hzero i hi
  rcases s with j | (l | l)
  · congr 1
    apply Fin.ext
    have := j.isLt
    change j.val = 0
    omega
  · exact Fin.elim0 (Fin.cast hp l)
  · exact Fin.elim0 (Fin.cast hq l)

omit [Fintype I] in
/-- Empty fibers contribute their core vertex, even when the iterative
construction only lists the active roots. -/
noncomputable def listedCycleIso (C : SimpleGraph I) (rs : List I)
    (hzero : ∀ i ∉ rs, x i = 0 ∧ p i = 0 ∧ q i = 0) :
    listedGraph x p q C rs ≃g cycleBundles C x p q := by
  let f := toCycleBundles x p q (rs := rs)
  have hf := toCycleBundles_injective x p q rs
  have hs : Function.Surjective f := by
    rintro ⟨i, v⟩
    by_cases hi : i ∈ rs
    · exact ⟨atRoot x p q i hi v, toCycleBundles_atRoot x p q i hi v⟩
    · rw [excluded_root_only x p q hzero i hi v]
      exact ⟨.inl i, rfl⟩
  refine ⟨Equiv.ofBijective f ⟨hf, hs⟩, ?_⟩
  intro v w
  change (cycleBundles C x p q).Adj (f v) (f w) ↔ (listedGraph x p q C rs).Adj v w
  constructor
  · rintro (⟨i, s, t, hv, hw, h⟩ | ⟨hv, hw, h⟩)
    · by_cases hi : i ∈ rs
      · exact Or.inr ⟨i, hi, s, t, hf (hv.trans (toCycleBundles_atRoot x p q i hi s).symm),
          hf (hw.trans (toCycleBundles_atRoot x p q i hi t).symm), h⟩
      · exact (h.ne ((excluded_root_only x p q hzero i hi s).trans
          (excluded_root_only x p q hzero i hi t).symm)).elim
    · have eqCore (z : ListedVertex x p q rs) (hz : (f z).2 = .inl 0) :
          z = .inl (f z).1 := by
        have eqSigma (v : CycleBundleVertex x p q) (hv : v.2 = .inl 0) :
            v = ⟨v.1, .inl 0⟩ := by
          rcases v with ⟨i, s⟩
          exact congrArg (Sigma.mk i) hv
        exact hf (eqSigma (f z) hz)
      exact Or.inl ⟨(f v).1, (f w).1, eqCore v hv, eqCore w hw, h⟩
  · rintro (⟨i, j, rfl, rfl, h⟩ | ⟨i, hi, s, t, rfl, rfl, h⟩)
    · exact Or.inr ⟨rfl, rfl, h⟩
    · exact Or.inl ⟨i, s, t, toCycleBundles_atRoot x p q i hi s,
        toCycleBundles_atRoot x p q i hi t, h⟩

/-- The structure theorem with the graph model used by the
counting and concentration theorems. The roots in the list are precisely
those with a positive tip bundle, including a merged bundle at length zero. -/
theorem minimizer_cycleAttachments {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : IsUnicyclic G) (hmin : IsMinimizer G) :
    ∃ (m : ℕ) (rs : List (Fin (m + 3))) (x p q : Fin (m + 3) → ℕ),
      rs.Nodup ∧ (∀ i, i ∈ rs ↔ 0 < q i) ∧
        (∀ i ∉ rs, x i = 0 ∧ p i = 0 ∧ q i = 0) ∧
        Nonempty (G ≃g (D5.S3.Combinatorics.Graph.UnicyclicMinimization.Score.cycleAttachments rs x p q).graph) := by
  classical
  obtain ⟨m, x, p, q, hz, ⟨old⟩⟩ := minimizer_cycleBundles hG hmin
  let rs := (List.finRange (m + 3)).filter (fun i => 0 < q i)
  have hn : rs.Nodup := (List.nodup_finRange _).filter _
  have hm (i : Fin (m + 3)) : i ∈ rs ↔ 0 < q i := by simp [rs]
  have hzero (i : Fin (m + 3)) (hi : i ∉ rs) : x i = 0 ∧ p i = 0 ∧ q i = 0 := by
    have he := Nat.eq_zero_of_not_pos (fun hh => hi ((hm i).mpr hh))
    exact ⟨(hz i he).1, (hz i he).2, he⟩
  let c := cycleGraph (m + 3)
  refine ⟨m, rs, x, p, q, hn, hm, hzero, ⟨?_⟩⟩
  exact old.symm.trans ((listedCycleIso x p q c rs hzero).symm.trans
    (listedGrowIso x p q c rs hn).val)

end D5.S3.Combinatorics.Graph.UnicyclicMinimization.AttachmentPath
