/- GID: D5/S3/Combinatorics/Poset/PreorderPolytope/RankSpecification
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Poset/PreorderPolytope/RankSpecification
   mirror-E: none(waiver:symbolic-preorder-polytope-proof)
   anchors: []
   utility: none
   digest: Measure rank by lengths of saturated chains from the least element. -/

import D5.S3.Combinatorics.Poset.PreorderPolytope.LayerOrder

/-! Measure rank by lengths of saturated chains from the least element. -/

namespace ClarkeDavisHigashitani

abbrev Saturated (α : Type*) [PartialOrder α] := RelSeries ({p : α × α | p.1 ⋖ p.2})

theorem exists_saturated {α : Type*} [PartialOrder α] [Finite α] {x y : α} (h : x ≤ y) :
    ∃ p : Saturated α, p.head = x ∧ p.last = y := by
  obtain ⟨f, hx, k, hy, hf⟩ := exists_covBy_seq_of_wellFoundedLT_wellFoundedGT_of_le h
  exact ⟨⟨k, fun i => f i, fun i => hf i i.isLt⟩, hx, hy⟩

theorem saturation_rank_difference {α : Type*} [PartialOrder α] (r : α → Nat)
    (dh : ∀ ⦃x y⦄, x ⋖ y → r y = r x + 1) (p : Saturated α) :
    r p.last = r p.head + p.length := by
  have h : ∀ i : Fin (p.length + 1), r (p i) = r p.head + i.val := by
    intro i
    induction i using Fin.induction with
    | zero => simp [RelSeries.head]
    | succ i hi => rw [dh (p.step i), hi]; rfl
  exact h (Fin.last p.length)

/-- The rank convention of Remark 4.4. The length of every saturated
chain from the minimum to a vertex is its rank, and each positive rank
through n+1 has exactly two vertices. -/
structure RemarkRanks (n : Nat) (α : Type*) [PartialOrder α] where
  minimum : α
  minimum_le : ∀ x, minimum ≤ x
  rank : α → Nat
  rank_from_chains : ∀ p : Saturated α, p.head = minimum → p.length = rank p.last
  rank_le : ∀ x, rank x ≤ n + 1
  two_at_rank (i : Fin (n + 1)) : Nonempty ({x : α // rank x = i.val + 1} ≃ Bool)

theorem orderIso_covBy_iff {α β : Type*} [PartialOrder α] [PartialOrder β]
    (f : α ≃o β) {x y : α} : f x ⋖ f y ↔ x ⋖ y := by
  constructor
  · intro h
    exact ⟨by simpa using f.symm.strictMono h.1,
      fun z hx hy => h.2 (f.strictMono hx) (f.strictMono hy)⟩
  · intro h
    refine ⟨f.strictMono h.1, fun z hx hy => h.2 (c := f.symm z) ?_ ?_⟩
    · simpa using f.symm.strictMono hx
    · simpa using f.symm.strictMono hy

namespace RemarkRanks

variable {α : Type*} [PartialOrder α] [Finite α] {n : Nat} (R : RemarkRanks n α)

omit [Finite α] in
theorem rank_minimum : R.rank R.minimum = 0 :=
  (R.rank_from_chains (RelSeries.singleton _ R.minimum) rfl).symm

theorem rank_covBy {x y : α} (h : x ⋖ y) : R.rank y = R.rank x + 1 := by
  obtain ⟨p, hp, hx⟩ := exists_saturated (R.minimum_le x)
  let q := p.snoc y (hx ▸ h)
  have hq := R.rank_from_chains q (by simpa [q] using hp)
  rw [show q.last = y by simp [q]] at hq
  rw [← hx, ← R.rank_from_chains p hp, ← hq]
  rfl

theorem rank_mono : Monotone R.rank := by
  intro x y h
  obtain ⟨p, hx, hy⟩ := exists_saturated h
  have hp := saturation_rank_difference R.rank (fun ⦃_ _⦄ h => R.rank_covBy h) p
  rw [hx, hy] at hp
  omega

theorem rank_strictMono : StrictMono R.rank := by
  intro x y h
  obtain ⟨p, hx, hy⟩ := exists_saturated h.le
  have hp := saturation_rank_difference R.rank (fun ⦃_ _⦄ h => R.rank_covBy h) p
  rw [hx, hy] at hp
  have hpos : p.length ≠ 0 := by
    intro hz
    apply h.ne
    rw [← hx, ← hy]
    exact congrArg p (Fin.ext (by simpa using hz.symm))
  omega

theorem rank_zero_iff {x : α} : R.rank x = 0 ↔ x = R.minimum := by
  constructor
  · intro hx
    by_contra he
    have hr := R.rank_strictMono (lt_of_le_of_ne (R.minimum_le x) (Ne.symm he))
    omega
  · rintro rfl
    exact R.rank_minimum

theorem covBy_of_lt_of_rank {x y : α} (h : x < y) (hr : R.rank y = R.rank x + 1) :
    x ⋖ y := by
  refine ⟨h, fun z hx hy => ?_⟩
  have h₁ := R.rank_strictMono hx
  have h₂ := R.rank_strictMono hy
  omega

/-- Every order isomorphism preserves the chain length from the least element. -/
theorem rank_iso {β : Type*} [PartialOrder β] (T : RemarkRanks m β) (f : α ≃o β) (x : α) :
    T.rank (f x) = R.rank x := by
  obtain ⟨p, hp, hx⟩ := exists_saturated (R.minimum_le x)
  have hmin : f R.minimum = T.minimum := by
    apply le_antisymm _ (T.minimum_le _)
    calc
      f R.minimum ≤ f (f.symm T.minimum) := f.monotone (R.minimum_le _)
      _ = T.minimum := f.apply_symm_apply _
  let q : Saturated β := p.map ⟨f, fun h => (orderIso_covBy_iff f).mpr h⟩
  have hq := T.rank_from_chains q (by simp [q, hp, hmin])
  calc
    T.rank (f x) = p.length := by simpa [q, hx] using hq.symm
    _ = R.rank x := hx ▸ R.rank_from_chains p hp

end RemarkRanks

namespace DiagramOrder

def labeled (d : CoverDiagram n) : Vertex n ≃ DiagramOrder d where
  toFun := DiagramOrder.mk
  invFun := DiagramOrder.vertex
  left_inv _ := rfl
  right_inv x := by cases x; rfl

def remarkRanks (d : CoverDiagram n) : RemarkRanks n (DiagramOrder d) where
  minimum := ⊥
  minimum_le _ := bot_le
  rank := rank
  rank_from_chains p hp := by
    have h := saturation_rank_difference rank (fun ⦃_ _⦄ h => rank_covBy h) p
    rw [hp] at h
    change p.last.rank = 0 + p.length at h
    simpa using h.symm
  rank_le x := by
    obtain ⟨v⟩ := x
    cases v with
    | none => exact Nat.zero_le _
    | some v => exact Nat.succ_le_of_lt v.1.isLt
  two_at_rank i := ⟨{
    toFun x := match x.val.vertex with
      | none => false
      | some (_, b) => b
    invFun b := ⟨⟨some (i, b)⟩, rfl⟩
    left_inv x := by
      obtain ⟨⟨v⟩, hv⟩ := x
      apply Subtype.ext
      cases v with
      | none => change 0 = i.val + 1 at hv; omega
      | some v =>
        obtain ⟨j, b⟩ := v
        change j.val + 1 = i.val + 1 at hv
        have e : j = i := Fin.ext (by omega)
        subst j
        rfl
    right_inv _ := rfl }⟩

end DiagramOrder

/-- A map preserving and reflecting covers is an order isomorphism on finite
posets because their orders are generated by covers. -/
noncomputable def orderIsoOfCovers {α β : Type*} [PartialOrder α] [PartialOrder β]
    [Finite α] [Finite β] (f : α ≃ β) (hf : ∀ x y, f x ⋖ f y ↔ x ⋖ y) : α ≃o β := by
  classical
  letI : LocallyFiniteOrder α := LocallyFiniteOrder.ofFiniteIcc (fun _ _ => Set.toFinite _)
  letI : LocallyFiniteOrder β := LocallyFiniteOrder.ofFiniteIcc (fun _ _ => Set.toFinite _)
  refine { toEquiv := f, map_rel_iff' := ?_ }
  intro x y
  constructor
  · intro h
    exact le_iff_reflTransGen_covBy.mpr (by
      simpa only [Function.onFun, Equiv.symm_apply_apply] using
        Relation.ReflTransGen.lift f.symm
          (fun a b hab => (hf (f.symm a) (f.symm b)).mp (by simpa using hab))
          (f x) (f y) (le_iff_reflTransGen_covBy.mp h))
  · intro h
    exact le_iff_reflTransGen_covBy.mpr
      (Relation.ReflTransGen.lift f (fun a b hab => (hf a b).mpr hab) x y
        (le_iff_reflTransGen_covBy.mp h))

end ClarkeDavisHigashitani
