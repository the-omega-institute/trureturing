/- GID: D5/S3/Combinatorics/Partitions/SaganSundaramShelling/RemainderOneOrdering
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Partitions/SaganSundaramShelling/RemainderOneOrdering
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Lexicographic singleton atoms extend to recursive orders with explicit cover ranks. -/
import D5.S3.Combinatorics.Partitions.SaganSundaramShelling.RemainderOneAtoms
import D5.S3.Combinatorics.Poset.RecursiveAtomOrdering
import Mathlib.Data.Fintype.WithTopBot

namespace Rossi.RemainderOne

open AtomOrdering D5.S3.Combinatorics.Graph.PrefixHamming
variable {n d : ℕ}

instance : Finite (Partition d n) :=
  Finite.of_injective (fun p : Partition d n => p.val.toCuts.cuts)
    (fun _ _ h => ofPartition_injective (CutChain.ext_cuts h))

private theorem paper_local_of_ne_bot {p : PaperPoset d n} (hd : 0 < d) (hp : p ≠ ⊥) : Local p := by
  obtain ⟨p, rfl⟩ := WithBot.ne_bot_iff_exists.mp hp
  intro a b q ha hb hne haq hbq
  obtain ⟨a, rfl⟩ := WithBot.ne_bot_iff_exists.mp (ne_bot_of_gt ha.lt)
  obtain ⟨b, rfl⟩ := WithBot.ne_bot_iff_exists.mp (ne_bot_of_gt hb.lt)
  obtain ⟨q, rfl⟩ := WithBot.ne_bot_iff_exists.mp (ne_bot_of_gt (lt_of_lt_of_le ha.lt haq))
  obtain ⟨z, hz₁, hz₂, hz₃⟩ := local_semimodular_partition hd (WithBot.coe_covBy_coe.mp ha)
    (WithBot.coe_covBy_coe.mp hb) (fun e => hne (congrArg _ e))
    (WithBot.coe_le_coe.mp haq) (WithBot.coe_le_coe.mp hbq)
  exact ⟨(z : PaperPoset d n), WithBot.coe_covBy_coe.mpr hz₁,
    WithBot.coe_covBy_coe.mpr hz₂, WithBot.coe_le_coe.mpr hz₃⟩

private theorem completed_local_of_ne_bot {p : CompletedPoset d n} (hd : 0 < d) (hp : p ≠ ⊥) : Local p := by
  obtain ⟨p, rfl⟩ := WithBot.ne_bot_iff_exists.mp hp
  intro a b q ha hb hne haq hbq
  obtain ⟨a, rfl⟩ := WithBot.ne_bot_iff_exists.mp (ne_bot_of_gt ha.lt)
  obtain ⟨b, rfl⟩ := WithBot.ne_bot_iff_exists.mp (ne_bot_of_gt hb.lt)
  obtain ⟨q, rfl⟩ := WithBot.ne_bot_iff_exists.mp (ne_bot_of_gt (lt_of_lt_of_le ha.lt haq))
  cases p with
  | top => exact (WithTop.not_top_lt _ (WithBot.coe_lt_coe.mp ha.lt)).elim
  | coe p =>
    obtain ⟨z, hz₁, hz₂, hz₃⟩ := local_semimodular_withTop hd (WithBot.coe_covBy_coe.mp ha)
      (WithBot.coe_covBy_coe.mp hb) (fun e => hne (congrArg _ e))
      (WithBot.coe_le_coe.mp haq) (WithBot.coe_le_coe.mp hbq)
    exact ⟨(z : CompletedPoset d n), WithBot.coe_covBy_coe.mpr hz₁,
      WithBot.coe_covBy_coe.mpr hz₂, WithBot.coe_le_coe.mpr hz₃⟩

end Rossi.RemainderOne

namespace Rossi.RemainderOne

open AtomOrdering
variable {n d : ℕ}

private theorem permPartition_injective : Function.Injective (permPartition d (n := n)) := by
  intro s t h
  suffices h' : s.symm = t.symm from congrArg Equiv.symm h'
  apply Equiv.ext
  intro a
  exact congrArg (fun (p : Partition d (n+1)) => (p.val.blockOf a).val) h |> Fin.ext

section
variable {α : Type*} [PartialOrder α] [OrderBot α]

@[instance_reducible] noncomputable def lexOrder
    (e : Equiv.Perm (Fin (n+1)) ≃ Atoms (⊥ : α)) : LinearOrder (Atoms (⊥ : α)) :=
  LinearOrder.lift' (fun a => toLex (fun i => e.symm a i)) (fun _ _ h =>
    e.symm.injective (Equiv.ext (fun i => congrFun (toLex.injective h) i)))

private theorem before_lexOrder (e : Equiv.Perm (Fin (n+1)) ≃ Atoms (⊥ : α)) (s t : Equiv.Perm (Fin (n+1))) :
    Before (lexOrder e) (e s) (e t) ↔ LexBefore s t := by
  change LexBefore (e.symm (e s)) (e.symm (e t)) ↔ _
  rw [e.symm_apply_apply, e.symm_apply_apply]

private theorem lexOrder_r2 (e : Equiv.Perm (Fin (n+1)) ≃ Atoms (⊥ : α))
    (witness : ∀ s t, LexBefore s t → ∀ y, (e s).val < y → (e t).val < y →
      ∃ u z, LexBefore u t ∧ (e u).val ⋖ z ∧ (e t).val ⋖ z ∧ z ≤ y) :
    R2 (lexOrder e) := by
  intro a b hab y hay hby
  obtain ⟨s, rfl⟩ := e.surjective a
  obtain ⟨t, rfl⟩ := e.surjective b
  obtain ⟨u, z, hu, huz, htz, hzy⟩ := witness s t ((before_lexOrder e s t).mp hab) y hay hby
  exact ⟨e u, (before_lexOrder e u t).mpr hu, z, htz, huz.lt, hzy⟩

end

private def paperAtom (d : ℕ) (s : Equiv.Perm (Fin (n+1))) : Atoms (⊥ : PaperPoset d (n+1)) :=
  ⟨↑(permPartition d s), WithBot.bot_covBy_coe.mpr (perm_isMin s)⟩

noncomputable def paperAtomEquiv : Equiv.Perm (Fin (n+1)) ≃ Atoms (⊥ : PaperPoset d (n+1)) :=
  Equiv.ofBijective (paperAtom d)
    ⟨fun _ _ h => permPartition_injective (WithBot.coe_injective (congrArg Subtype.val h)),
      fun a => by
        obtain ⟨s, hs⟩ := (paper_atoms_iff a.val).mp a.property.isAtom
        exact ⟨s, Subtype.ext hs.symm⟩⟩

theorem paper_lex_recursive (hd : 0 < d) :
    Recursive (⊥ : PaperPoset d (n+1)) (lexOrder paperAtomEquiv) := by
  apply recursive_of_r2 (lexOrder paperAtomEquiv) _ (fun p hp => paper_local_of_ne_bot hd hp.ne')
  apply lexOrder_r2
  intro s t hlex y hsy hty
  obtain ⟨q, rfl⟩ := WithBot.ne_bot_iff_exists.mp (ne_bot_of_gt hty)
  obtain ⟨u, z, hu, huz, htz, hzq⟩ := r2_partition hd hlex
    (WithBot.coe_le_coe.mp hsy.le) (WithBot.coe_le_coe.mp hty.le)
  exact ⟨u, (z : PaperPoset d (n+1)), hu, WithBot.coe_covBy_coe.mpr huz,
    WithBot.coe_covBy_coe.mpr htz, WithBot.coe_le_coe.mpr hzq⟩

private def completedAtom (d : ℕ) (s : Equiv.Perm (Fin (n+1))) : Atoms (⊥ : CompletedPoset d (n+1)) :=
  ⟨↑(↑(permPartition d s) : WithTop (Partition d (n+1))), WithBot.bot_covBy_coe.mpr (by
    intro a ha
    cases a with
    | top => exact (WithTop.not_top_le_coe _ ha).elim
    | coe a => exact WithTop.coe_le_coe.mpr (perm_isMin s (WithTop.coe_le_coe.mp ha)))⟩

private noncomputable def completedAtomEquiv :
    Equiv.Perm (Fin (n+1)) ≃ Atoms (⊥ : CompletedPoset d (n+1)) :=
  Equiv.ofBijective (completedAtom d) ⟨fun _ _ h => permPartition_injective
    (WithTop.coe_injective (WithBot.coe_injective (congrArg Subtype.val h))), fun a => by
    obtain ⟨x, hx⟩ := WithBot.ne_bot_iff_exists.mp (ne_bot_of_gt a.property.lt)
    have ha := WithBot.bot_covBy_coe.mp (hx ▸ a.property)
    cases x with
    | top =>
      have h := ha (b := (permPartition d (Equiv.refl (Fin (n+1))) : WithTop (Partition d (n+1)))) le_top
      exact (WithTop.not_top_le_coe _ h).elim
    | coe p =>
      obtain ⟨s, hs⟩ := exists_permutation_below p
      have he := hs.antisymm (WithTop.coe_le_coe.mp (ha (WithTop.coe_le_coe.mpr hs)))
      exact ⟨s, Subtype.ext (by change (((permPartition d s : Partition d (n+1)) :
        WithTop (Partition d (n+1))) : CompletedPoset d (n+1)) = a.val; rw [he, hx])⟩⟩

theorem completed_lex_recursive (hd : 0 < d) :
    Recursive (⊥ : CompletedPoset d (n+1)) (lexOrder completedAtomEquiv) := by
  apply recursive_of_r2 (lexOrder completedAtomEquiv) _ (fun p hp => completed_local_of_ne_bot hd hp.ne')
  apply lexOrder_r2
  intro s t hlex y hsy hty
  obtain ⟨q, rfl⟩ := WithBot.ne_bot_iff_exists.mp (ne_bot_of_gt hty)
  cases q with
  | top =>
    obtain ⟨u, z, hu, huz, htz⟩ := r2_dummy hd hlex
    exact ⟨u, (z : CompletedPoset d (n+1)), hu, WithBot.coe_covBy_coe.mpr huz,
      WithBot.coe_covBy_coe.mpr htz, WithBot.coe_le_coe.mpr le_top⟩
  | coe q =>
    obtain ⟨u, z, hu, huz, htz, hzq⟩ := r2_partition hd hlex
      (WithTop.coe_le_coe.mp (WithBot.coe_le_coe.mp hsy.le))
      (WithTop.coe_le_coe.mp (WithBot.coe_le_coe.mp hty.le))
    exact ⟨u, ((z : WithTop (Partition d (n+1))) : CompletedPoset d (n+1)), hu,
      WithBot.coe_covBy_coe.mpr (WithTop.coe_covBy_coe.mpr huz),
      WithBot.coe_covBy_coe.mpr (WithTop.coe_covBy_coe.mpr htz),
      WithBot.coe_le_coe.mpr (WithTop.coe_le_coe.mpr hzq)⟩


end Rossi.RemainderOne

namespace Rossi.RemainderOne

variable {n d : ℕ}

/-- The proper part of the completed carrier consists exactly of the native partitions. -/
noncomputable def completedProper : Partition d n ≃o Set.Ioo (⊥ : CompletedPoset d n)
    ((⊤ : WithTop (Partition d n)) : CompletedPoset d n) := by
  let f (p : Partition d n) : Set.Ioo (⊥ : CompletedPoset d n)
      ((⊤ : WithTop (Partition d n)) : CompletedPoset d n) :=
    ⟨((p : WithTop (Partition d n)) : CompletedPoset d n),
      WithBot.bot_lt_coe _, WithBot.coe_lt_coe.mpr (WithTop.coe_lt_top _)⟩
  refine { Equiv.ofBijective f ⟨?_, ?_⟩ with
    map_rel_iff' := fun {p q} => WithBot.coe_le_coe.trans WithTop.coe_le_coe }
  · intro p q h
    exact WithTop.coe_injective (WithBot.coe_injective (congrArg Subtype.val h))
  · intro x
    have hx : x.val ≠ ⊥ := ne_bot_of_gt x.property.1
    obtain ⟨y, hy⟩ := WithBot.ne_bot_iff_exists.mp hx
    obtain ⟨p, hp⟩ := WithTop.ne_top_iff_exists.mp
      ((WithTop.lt_top_iff_ne_top).mp (WithBot.coe_lt_coe.mp (hy ▸ x.property.2)))
    exact ⟨p, Subtype.ext ((congrArg (fun z : WithTop (Partition d n) =>
      (z : CompletedPoset d n)) hp).trans hy)⟩

theorem zero_paper_bottom (x : PaperPoset d 0) : x = ⊥ := by
  cases x using WithBot.recBotCoe
  · rfl
  · exact isEmptyElim (by assumption : Partition d 0)

def paperRank (d : ℕ) : PaperPoset d (n+1) → ℕ :=
  WithBot.recBotCoe 0 fun p => (n-p.val.separators)/d + 1

private theorem rank_increases_on_cover {p q : PaperPoset d (n+1)} (hd : 0 < d) (h : p ⋖ q) :
    paperRank d q = paperRank d p + 1 := by
  obtain ⟨q, rfl⟩ := WithBot.ne_bot_iff_exists.mp (ne_bot_of_gt h.lt)
  cases p using WithBot.recBotCoe
  · obtain ⟨s, hs⟩ := (paper_atoms_iff (q : PaperPoset d (n+1))).mp h.isAtom
    rw [hs]
    change (n-n)/d + 1 = 0+1
    simp
  · rename_i p
    obtain ⟨i, ⟨hi, rfl⟩, _⟩ := (covBy_iff_merge hd).mp (WithBot.coe_covBy_coe.mp h)
    have hpn := Fintype.card_le_of_surjective p.val.blockOf p.val.onto
    simp only [Fintype.card_fin] at hpn
    change (n - (p.val.separators - d))/d + 1 = (n-p.val.separators)/d + 1 + 1
    rw [show n - (p.val.separators - d) = (n-p.val.separators)+d by omega,
      Nat.add_div_of_dvd_left (dvd_refl d), Nat.div_self hd]

end Rossi.RemainderOne

noncomputable section

namespace Rossi.RemainderOne

variable {d k : ℕ}

/-- The bottom-adjoined source with its genuine greatest partition. -/
@[instance_reducible] def genuineBoundedOrder (h : k+1 ≡ 1 [MOD d]) : BoundedOrder (PaperPoset d (k+1)) where
  top := ↑(genuineTop (Nat.zero_lt_succ k) h)
  le_top := by
    intro x
    cases x using WithBot.recBotCoe
    · exact bot_le
    · exact WithBot.coe_le_coe.mpr (le_genuineTop _ _ _)
  bot := ⊥
  bot_le := fun _ => bot_le

theorem paperRank_genuine_top (h : k+1 ≡ 1 [MOD d]) :
    letI := genuineBoundedOrder h
    paperRank d (⊤ : PaperPoset d (k+1)) = k/d + 1 := by
  rfl

/-- The artificial top sits one rank above every maximal native partition. -/
def completedRank (d : ℕ) : CompletedPoset d (k+1) → ℕ :=
  WithBot.recBotCoe 0 (WithTop.recTopCoe (k/d+2) fun p => (k-p.val.separators)/d+1)

private theorem paperRank_maximal_partition (hd : 0 < d) {p : Partition d (k+1)} (hp : IsMax p) :
    paperRank d (p : PaperPoset d (k+1)) = k/d + 1 := by
  have hs := (isMax_iff_sep_lt hd).mp hp
  have hm : k ≡ p.val.separators [MOD d] := by
    have hc := count_modEq p
    exact Nat.ModEq.add_right_cancel' 1 hc
  have hrem : k % d = p.val.separators := (show k % d = p.val.separators % d from hm).trans (Nat.mod_eq_of_lt hs)
  have hk : k - p.val.separators = d * (k/d) := by
    have h := Nat.mod_add_div k d
    omega
  change (k-p.val.separators)/d+1 = _
  rw [hk, Nat.mul_div_cancel_left _ hd]

theorem completedRank_cover (hd : 0 < d) {x y : CompletedPoset d (k+1)} (h : x ⋖ y) :
    completedRank d y = completedRank d x + 1 := by
  obtain ⟨q, rfl⟩ := WithBot.ne_bot_iff_exists.mp (ne_bot_of_gt h.lt)
  cases x using WithBot.recBotCoe with
  | bot =>
    obtain ⟨s, hs⟩ := completedAtomEquiv.surjective ⟨(q : CompletedPoset d (k+1)), h⟩
    have he := congrArg Subtype.val hs
    change (((permPartition d s : Partition d (k+1)) : WithTop (Partition d (k+1))) :
      CompletedPoset d (k+1)) = (q : CompletedPoset d (k+1)) at he
    rw [← he]
    change (k-k)/d + 1 = 0 + 1
    simp
  | coe p =>
    have hc := WithBot.coe_covBy_coe.mp h
    cases p with
    | top => exact (WithTop.not_top_lt _ hc.lt).elim
    | coe p =>
      cases q with
      | top =>
        have hr := paperRank_maximal_partition hd (WithTop.coe_covBy_top.mp hc)
        change k/d+2 = paperRank d (p : PaperPoset d (k+1)) + 1
        omega
      | coe q =>
        exact rank_increases_on_cover hd
          (WithBot.coe_covBy_coe.mpr (WithTop.coe_covBy_coe.mp hc))

theorem paperRank_is_grading (hd : 0 < d) :
    paperRank d (⊥ : PaperPoset d (k+1)) = 0 ∧
      (∀ ⦃x y : PaperPoset d (k+1)⦄, x ⋖ y → paperRank d y = paperRank d x + 1) ∧
      (∀ x : PaperPoset d (k+1), IsMax x → paperRank d x = k/d+1) := by
  refine ⟨rfl, fun _ _ h => rank_increases_on_cover hd h, ?_⟩
  intro x hx
  cases x using WithBot.recBotCoe with
  | bot =>
    have h := WithBot.bot_lt_coe (permPartition d (Equiv.refl (Fin (k+1))))
    exact (h.not_ge (hx h.le)).elim
  | coe p =>
    apply paperRank_maximal_partition hd
    intro q h
    exact WithBot.coe_le_coe.mp (hx (WithBot.coe_le_coe.mpr h))

end Rossi.RemainderOne
