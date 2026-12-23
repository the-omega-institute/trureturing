/- GID: D5/S3/Combinatorics/Partitions/SaganSundaramShelling/RemainderOneAtoms
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Partitions/SaganSundaramShelling/RemainderOneAtoms
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A lexicographic descent exchanges singleton atoms below a common upper bound. -/
import D5.S3.Combinatorics.Partitions.SaganSundaramShelling.RemainderOneCompletion
import D5.S3.Combinatorics.Geometry.Permutohedra.RossiBottomIntervals
import Mathlib.Order.PiLex

namespace Rossi.RemainderOne
open Finset D5.S3.Combinatorics.Graph.PrefixHamming
variable {n d : ℕ}

def permPartition (d : ℕ) (s : Equiv.Perm (Fin (n+1))) : Partition d (n+1) :=
  ⟨⟨n, s.symm, s.symm.surjective⟩, by
    intro i
    have he : block ⟨n, s.symm, s.symm.surjective⟩ i = {s i} := by
      ext a
      change a ∈ univ.filter (fun x => s.symm x = i) ↔ a ∈ ({s i} : Finset _)
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      exact s.symm_apply_eq
    rw [he, card_singleton]⟩

private theorem perm_toCuts (s : Equiv.Perm (Fin (n+1))) :
    (permPartition d s).val.toCuts = flag s :=
  Rossi.BottomIntervals.atomPartition_toCuts (Nat.zero_lt_succ n) s

theorem exists_permutation_below (p : Partition d (n+1)) :
    ∃ s : Equiv.Perm (Fin (n+1)), permPartition d s ≤ p := by
  obtain ⟨s, hs⟩ := exists_flag_extension p.val.toCuts
  apply Exists.intro s
  rw [le_iff_cuts, perm_toCuts]
  exact hs

theorem perm_isMin (s : Equiv.Perm (Fin (n+1))) : IsMin (permPartition d s) := by
  rw [isMin_iff_forall_not_lt]
  intro p hp
  have h := sep_lt hp
  change n < p.val.separators at h
  have hle := Fintype.card_le_of_surjective p.val.blockOf p.val.onto
  simp only [Fintype.card_fin] at hle
  omega

theorem paper_atoms_iff (x : PaperPoset d (n+1)) :
    IsAtom x ↔ ∃ s : Equiv.Perm (Fin (n+1)), x = (permPartition d s : PaperPoset d (n+1)) := by
  rw [← bot_covBy_iff]
  cases x using WithBot.recBotCoe
  · simp
  · rename_i p
    rw [WithBot.bot_covBy_coe]
    constructor
    · intro hp
      obtain ⟨s, hs⟩ := exists_permutation_below p
      exact ⟨s, congrArg (fun x : Partition d (n+1) => (x : PaperPoset d (n+1)))
        (hs.antisymm (hp hs)).symm⟩
    · rintro ⟨s, hs⟩
      exact (WithBot.coe_injective hs).symm ▸ perm_isMin s

private theorem perm_le_iff_monotone (s : Equiv.Perm (Fin (n+1))) (p : Partition d (n+1)) :
    permPartition d s ≤ p ↔ Monotone (fun i => p.val.blockOf (s i)) := by
  rw [le_iff]
  constructor
  · rintro ⟨f, hm, _, hf⟩
    have hg (i : Fin (n+1)) : f i = p.val.blockOf (s i) := by simpa [permPartition] using hf (s i)
    intro i j hij
    change p.val.blockOf (s i) ≤ p.val.blockOf (s j)
    rw [← hg i, ← hg j]
    exact hm hij
  · intro hm
    refine ⟨fun i => p.val.blockOf (s i), hm, p.val.onto.comp s.surjective, ?_⟩
    intro a
    change p.val.blockOf (s (s.symm a)) = p.val.blockOf a
    simp

private theorem assignments_equal {s t : Equiv.Perm (Fin (n+1))} {p : Partition d (n+1)}
    (hs : permPartition d s ≤ p) (ht : permPartition d t ≤ p) (i : Fin (n+1)) :
    p.val.blockOf (s i) = p.val.blockOf (t i) := by
  have oneDirection (s t : Equiv.Perm (Fin (n+1))) (hs : permPartition d s ≤ p)
      (ht : permPartition d t ≤ p)
      (hlt : p.val.blockOf (s i) < p.val.blockOf (t i)) : False := by
    let j : Fin p.val.separators := ⟨(p.val.blockOf (s i)).val, by
      have hr := (p.val.blockOf (t i)).isLt
      change (p.val.blockOf (s i)).val < (p.val.blockOf (t i)).val at hlt
      omega⟩
    let c := p.val.cut j
    have hc : c ∈ p.val.toCuts.cuts := mem_image_of_mem _ (mem_univ _)
    have hcs := le_iff_cuts.mp hs hc
    have hct := le_iff_cuts.mp ht hc
    rw [perm_toCuts] at hcs hct
    obtain ⟨hpos, hlt'⟩ := p.val.toCuts.proper _ hc
    have hsc := (mem_flag s hlt' hpos).mp hcs
    have htc := (mem_flag t hlt' hpos).mp hct
    have hsi : s i ∈ c := by simp [c, OrderedPartition.cut, j]
    have hin : i.val < c.card := by
      rw [← hsc, mem_prefix] at hsi
      simpa using hsi
    have hti : t i ∈ c := by
      rw [← htc, mem_prefix]
      simpa using hin
    have htti : (p.val.blockOf (t i)).val ≤ (p.val.blockOf (s i)).val := by
      simpa [c, j, OrderedPartition.cut] using hti
    exact (not_le_of_gt hlt) htti
  exact (lt_trichotomy _ _).elim (fun h => (oneDirection s t hs ht h).elim)
    (fun h => h.elim id (fun h => (oneDirection t s ht hs h).elim))

theorem no_greatest_when_not_modEq (h : ¬ n+1 ≡ 1 [MOD d]) :
    ¬ ∃ p : Partition d (n+1), ∀ q, q ≤ p := by
  rintro ⟨p, hp⟩
  have hs : 0 < p.val.separators := by
    by_contra! hz
    apply h
    simpa [Nat.eq_zero_of_le_zero hz] using count_modEq p
  let i : Fin (n+1) := 0
  obtain ⟨a, ha⟩ := p.val.onto 0
  obtain ⟨b, hb⟩ := p.val.onto ⟨p.val.separators, Nat.lt_succ_self _⟩
  have he (x : Fin (n+1)) : Equiv.swap i x i = x := Equiv.swap_apply_left i x
  have hh := assignments_equal (hp (permPartition d (Equiv.swap i a)))
    (hp (permPartition d (Equiv.swap i b))) i
  rw [he, he, ha, hb, ← Fin.val_inj] at hh
  change 0 = p.val.separators at hh
  omega

end Rossi.RemainderOne

namespace Rossi.RemainderOne
open Finset D5.S3.Combinatorics.Graph.PrefixHamming
variable {n d : ℕ}

abbrev LexBefore (s t : Equiv.Perm (Fin (n+1))) : Prop :=
  (toLex (fun i => s i)) < (toLex (fun i => t i))

private theorem lex_inversion {s t : Equiv.Perm (Fin (n+1))} (h : LexBefore s t) :
    ∃ a b : Fin (n+1), a < b ∧ s a = t b ∧ t b < t a := by
  obtain ⟨a, hprev, hlt⟩ := h
  change s a < t a at hlt
  let b := t.symm (s a)
  have hbe : s a = t b := (t.apply_symm_apply _).symm
  have hab : a < b := by
    rcases lt_trichotomy a b with hab | hab | hba
    · exact hab
    · exact (hlt.ne (hbe.trans (congrArg (fun x => t x) hab.symm))).elim
    · have hsame : s b = t b := hprev b hba
      have hab' := s.injective (hbe.trans hsame.symm)
      exact (hba.ne hab'.symm).elim
  exact ⟨a, b, hab, hbe, hbe ▸ hlt⟩

private theorem le_of_adjacent_le {f : Fin (n+1) → Fin (n+1)} (a b : Fin (n+1))
    (hab : a ≤ b)
    (h : ∀ k : Fin n, a ≤ k.castSucc → k.succ ≤ b → f k.castSucc ≤ f k.succ) :
    f a ≤ f b := by
  by_cases he : a = b
  · exact he ▸ le_rfl
  have hab' : a.val < b.val := show a < b from lt_of_le_of_ne hab he
  let k : Fin n := ⟨b.val - 1, by have := b.isLt; omega⟩
  have hkb : k.succ = b := by apply Fin.ext; change b.val-1+1 = b.val; omega
  have hak : a ≤ k.castSucc := by change a.val ≤ b.val-1; omega
  have hak' := le_of_adjacent_le a k.castSucc hak (fun j hj hj' =>
    h j hj (hj'.trans ((Fin.castSucc_le_succ k).trans (le_of_eq hkb))))
  rw [← hkb]
  exact hak'.trans (h k hak (le_of_eq hkb))
termination_by b.val
decreasing_by change b.val-1 < b.val; omega

private theorem adjacent_descent {t : Equiv.Perm (Fin (n+1))} {a b : Fin (n+1)}
    (hab : a < b) (hinv : t b < t a) :
    ∃ k : Fin n, a ≤ k.castSucc ∧ k.succ ≤ b ∧ t k.succ < t k.castSucc := by
  by_contra! h
  exact (not_le_of_gt hinv) (le_of_adjacent_le a b hab.le (fun k hka hkb => h k hka hkb))

private def swapped (t : Equiv.Perm (Fin (n+1))) (k : Fin n) : Equiv.Perm (Fin (n+1)) :=
  (Equiv.swap k.castSucc k.succ).trans t

private theorem swapped_earlier {t : Equiv.Perm (Fin (n+1))} {k : Fin n}
    (h : t k.succ < t k.castSucc) : LexBefore (swapped t k) t := by
  refine ⟨k.castSucc, ?_, ?_⟩
  · intro i hi
    change i.val < k.val at hi
    have h₁ : i ≠ k.castSucc := fun he => by have := congrArg Fin.val he; simp at this; omega
    have h₂ : i ≠ k.succ := fun he => by have := congrArg Fin.val he; simp at this; omega
    simp [swapped, Equiv.swap_apply_of_ne_of_ne h₁ h₂]
  · simpa [swapped] using h

private theorem swapped_le {t : Equiv.Perm (Fin (n+1))} {k : Fin n} {z : Partition d (n+1)}
    (ht : permPartition d t ≤ z) (he : z.val.blockOf (t k.castSucc) = z.val.blockOf (t k.succ)) :
    permPartition d (swapped t k) ≤ z := by
  rw [perm_le_iff_monotone] at ht ⊢
  have hg : (fun i => z.val.blockOf (swapped t k i)) = fun i => z.val.blockOf (t i) := by
    funext i
    simp only [swapped, Equiv.trans_apply, Equiv.swap_apply_def]
    split
    · rename_i h₁
      simpa [h₁] using he.symm
    · split
      · rename_i h₂
        simpa [h₂] using he
      · rfl
  rw [hg]
  exact ht

private theorem swapped_le_merge {t : Equiv.Perm (Fin (n+1))} {k : Fin n}
    {j : ℕ} (hj : j+d ≤ n) (h₁ : j ≤ k.val) (h₂ : k.val+1 ≤ j+d) :
    permPartition d (swapped t k) ≤ merge (permPartition d t) j d hj (dvd_refl d) := by
  apply swapped_le (le_merge (permPartition d t) j d hj (dvd_refl d))
  change collapse j d hj (t.symm (t k.castSucc)) = collapse j d hj (t.symm (t k.succ))
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  apply (collapse_eq_iff hj _ _).mpr
  exact Or.inr ⟨⟨h₁, by change k.val ≤ j+d; omega⟩, ⟨by change j ≤ k.val+1; omega, h₂⟩⟩

theorem r2_partition {s t : Equiv.Perm (Fin (n+1))} {q : Partition d (n+1)}
    (hd : 0 < d) (hlex : LexBefore s t)
    (hs : permPartition d s ≤ q) (ht : permPartition d t ≤ q) :
    ∃ (u : Equiv.Perm (Fin (n+1))) (z : Partition d (n+1)), LexBefore u t ∧
      permPartition d u ⋖ z ∧ permPartition d t ⋖ z ∧ z ≤ q := by
  obtain ⟨a, b, hab, he, hinv⟩ := lex_inversion hlex
  let f := fun i => q.val.blockOf (t i)
  have hf (x : Fin (n+1)) : f ((permPartition d t).val.blockOf x) = q.val.blockOf x := by
    change q.val.blockOf (t (t.symm x)) = q.val.blockOf x
    simp
  have hfa : f a = f b := (assignments_equal hs ht a).symm.trans (congrArg q.val.blockOf he)
  have hfm : Monotone f := (perm_le_iff_monotone t q).mp ht
  obtain ⟨l, r, ⟨hl, _⟩, ⟨_, hr⟩, hdvd, hc⟩ := fiber_span (p := permPartition d t) (q := q) hf hfm hfa
  obtain ⟨k, hka, hkb, hdes⟩ := adjacent_descent hab hinv
  have hl' : l.val ≤ k.val := hl.trans hka
  have hr' : k.val+1 ≤ r.val := hkb.trans hr
  have hlen : d ≤ r.val - l.val := Nat.le_of_dvd (by omega) hdvd
  let j := min k.val (r.val-d)
  have hrt : r.val < n+1 := r.isLt
  have hj : j+d ≤ n := by dsimp [j]; omega
  have hleft : l.val ≤ j := le_min hl' (by omega)
  have hright : j+d ≤ r.val := by dsimp [j]; omega
  have hcontains : k.val+1 ≤ j+d := by dsimp [j]; omega
  let z := merge (permPartition d t) j d hj (dvd_refl d)
  have hz : z ≤ q := (merge_le_iff hj (dvd_refl d) ht hf).mpr (by
    intro x y hxl hxu hyl hyu
    exact (hc x (show l.val ≤ x.val by omega) (show x.val ≤ r.val by omega)).trans
      (hc y (show l.val ≤ y.val by omega) (show y.val ≤ r.val by omega)).symm)
  have hw := swapped_le_merge (t := t) (k := k) hj (min_le_left _ _) hcontains
  refine ⟨swapped t k, z, swapped_earlier hdes, covBy_of_drop hd hw ?_,
    covBy_merge (permPartition d t) hd j hj, hz⟩
  change n-d+d = n
  omega

theorem r2_dummy {s t : Equiv.Perm (Fin (n+1))} (hd : 0 < d) (hlex : LexBefore s t) :
    ∃ (u : Equiv.Perm (Fin (n+1))) (z : WithTop (Partition d (n+1))), LexBefore u t ∧
      (permPartition d u : WithTop (Partition d (n+1))) ⋖ z ∧
      (permPartition d t : WithTop (Partition d (n+1))) ⋖ z := by
  by_cases hnd : d ≤ n
  · obtain ⟨a, b, hab, _, hinv⟩ := lex_inversion hlex
    obtain ⟨k, _, _, hdes⟩ := adjacent_descent hab hinv
    let j := min k.val (n-d)
    have hj : j+d ≤ n := by dsimp [j]; omega
    have hcontains : k.val+1 ≤ j+d := by have := k.isLt; dsimp [j]; omega
    have hu := swapped_le_merge (t := t) (k := k) hj (min_le_left _ _) hcontains
    have hc := covBy_of_drop hd hu (show n-d+d = n by omega)
    exact ⟨swapped t k, ↑(merge (permPartition d t) j d hj (dvd_refl d)), swapped_earlier hdes,
      WithTop.coe_covBy_coe.mpr hc, WithTop.coe_covBy_coe.mpr (covBy_merge (permPartition d t) hd j hj)⟩
  · exact ⟨s, ⊤, hlex, (covBy_dummy_iff hd).mpr (by change n < d; omega),
      (covBy_dummy_iff hd).mpr (by change n < d; omega)⟩

end Rossi.RemainderOne
