/- GID: D5/S1/Words/HughesDegreeErasure
   generality: I
   mirror-B: D5/B/S1/Words/HughesDegreeErasure
   mirror-E: none(waiver:kernel-checked-refutation)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S1/Words/HughesDegreeErasure.claim; result=D5/S1/Words/HughesDegreeErasure.result; claim=D5/S1/Words/HughesDegreeErasure.claim
   digest: Finite host ambiguity erases degree two while preserving degree three. -/

import D5.S1.Words.HughesUnaryInsertion
import D5.S1.Words.IterationDepthNoGap

/-!
# A gap in minimum insertion degrees

The theorem `result` refutes a consequence of Hughes, arXiv:2608.27755v2,
§11, Conjecture 1. With source `aaa` and finite binary hosts, every
individual spectrum can be {1, 2, 3} even when the first two bounded
insertion stages coincide and the third adds a word.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S1.Words.HughesDegreeErasure

open D5.S1.Words.HughesBlockExchange
open D5.S1.Words.HughesUnaryInsertion
open D5.S1.Words.UnaryGapWords
open D5.S1.Words.IterationDepthNoGap
open D5.S1.Words.Complexity.ShuffleOrders.Binary.BinaryScheduleOrder

/-- A necessary consequence of Hughes's degree No - Gap conjecture, even restricted
to finite binary languages with a unary triple as source and gapless individual
spectra. The singleton spectra are the minima over actual source masks. -/
def claim : Prop :=
  ∀ B : Set (List Bool), B.Finite →
    (∀ v ∈ B, spectrum [true, true, true] v = {r | 1 ≤ r ∧ r ≤ 3}) →
    let A : Set (List Bool) := {[true, true, true]}
    fixedDegreeInsertion 1 A B = fixedDegreeInsertion 2 A B →
    fixedDegreeInsertion 3 A B ⊆ fixedDegreeInsertion 2 A B

private abbrev Pieces := List (List Bool × List Bool)

-- The factor representation used by fixedDegreeInsertion.
private def cut (ps : Pieces) (t u v w : List Bool) : Prop :=
  (ps.map Prod.snd).flatten = u ∧
  (ps.map Prod.fst).flatten ++ t = v ∧
  (ps.map (fun p => p.1 ++ p.2)).flatten ++ t = w

private theorem join_cut {ps : Pieces} {t u v w : List Bool} (h : cut ps t u v w)
    (x y : List Bool) : cut ((x, y) :: ps) t (y ++ u) (x ++ v) (x ++ y ++ w) := by
  rcases h with ⟨rfl, rfl, rfl⟩
  simp [cut, List.append_assoc]

private theorem prepend_base {ps : Pieces} {t u v w : List Bool} (h : cut ps t u v w)
    (x : Bool) : ∃ qs : Pieces, qs.length = ps.length ∧
      ∃ r, cut qs r u (x :: v) (x :: w) := by
  rcases h with ⟨rfl, rfl, rfl⟩
  match ps with
  | [] => exact ⟨[], rfl, x :: t, by simp [cut]⟩
  | (a, b) :: ps => exact ⟨(x :: a, b) :: ps, rfl, t, by simp [cut]⟩

private theorem proj_cons (p q : Side) (a : Bool) (w : List Bool) (s : List Side) :
    projection p (a :: w) (q :: s) =
      if q = p then a :: projection p w s else projection p w s := by
  cases p <;> cases q <;> simp [projection]

-- A preceding source position allows an uncharged continuation before the
-- next host block. A preceding host position forces that continuation empty.
private theorem split_runs (s : List Side) (w : List Bool) (p : Side) (k : Nat)
    (hl : s.length = w.length) (hk : starts p s ≤ k) :
    ∃ (pre : List Bool) (ps : Pieces) (t u z : List Bool),
      (p = .second → pre = []) ∧ ps.length = k ∧
      projection .first w s = pre ++ u ∧ w = pre ++ z ∧
      cut ps t u (projection .second w s) z := by
  induction s generalizing w p k with
  | nil =>
    cases w with
    | cons => simp at hl
    | nil =>
      refine ⟨[], List.replicate k ([], []), [], [], [], by simp, by simp, rfl, rfl, ?_⟩
      simp [cut, projection]
  | cons q s ih =>
    cases w with
    | nil => simp at hl
    | cons a w =>
      have he := Nat.succ.inj hl
      cases q with
      | second =>
        obtain ⟨pre, ps, t, u, z, hp, hk', hf, hw, h⟩ := ih w .second k he
          (by cases p <;> simpa [starts, step] using hk)
        specialize hp rfl
        subst pre
        simp only [List.nil_append] at hf hw
        subst z
        obtain ⟨qs, hlen, r, hc⟩ := prepend_base h a
        refine ⟨[], qs, r, u, a :: w, by simp, hlen.trans hk', ?_, rfl, ?_⟩
        · simpa [proj_cons] using hf
        · simpa [proj_cons] using hc
      | first =>
        cases p with
        | first =>
          obtain ⟨pre, ps, t, u, z, _, hk', hf, hw, h⟩ := ih w .first k he
            (by simpa [starts, step] using hk)
          refine ⟨a :: pre, ps, t, u, z, by simp, hk', ?_, ?_, ?_⟩
          · simp [proj_cons, hf]
          · exact congrArg (a :: ·) hw
          · simpa [proj_cons] using h
        | second =>
          change 1 + starts .first s ≤ k at hk
          obtain ⟨pre, ps, t, u, z, _, hk', hf, hw, h⟩ := ih w .first (k - 1) he (by omega)
          refine ⟨[], ([], a :: pre) :: ps, t, (a :: pre) ++ u, a :: w, by simp,
            by simp only [List.length_cons]; omega, ?_, rfl, ?_⟩
          · simp [proj_cons, hf]
          · have hc := join_cut h [] (a :: pre)
            simp only [List.nil_append, List.cons_append] at hc
            rw [← hw] at hc
            simpa [proj_cons] using hc

private theorem mask_to_stage {A B : Set (List Bool)} {u v w : List Bool}
    (hu : u ∈ A) (hv : v ∈ B) {s : List Side} {k : Nat}
    (hs : ValidMask u v w s) (hk : rho s ≤ k) :
    w ∈ fixedDegreeInsertion k A B := by
  rw [rho_starts] at hk
  obtain ⟨hl, rfl, rfl⟩ := (mask_projections _ _ _ _).mp hs
  obtain ⟨pre, ps, t, x, z, hp, he, hf, hw, hu', hv', hz⟩ := split_runs s w .second k hl hk
  specialize hp rfl
  subst pre
  simp only [List.nil_append] at hf hw
  refine ⟨ps, he, t, ?_, ?_, ?_⟩
  · exact Set.mem_of_eq_of_mem hv' hv
  · exact Set.mem_of_eq_of_mem (hu'.trans hf.symm) hu
  · exact hz.trans hw.symm

private theorem pure_bound (p q : Side) (n : Nat) :
    starts p (List.replicate n q) ≤ if q = .first then 1 else 0 := by
  by_cases hn : 0 < n
  · rw [starts_pure p q n hn]
    cases p <;> cases q <;> decide
  · have : n = 0 := by omega
    simp [this, starts]

private theorem make_mask (ps : Pieces) (t : List Bool) :
    ∃ s : List Side,
      ValidMask (ps.map Prod.snd).flatten ((ps.map Prod.fst).flatten ++ t)
        ((ps.map (fun p => p.1 ++ p.2)).flatten ++ t) s ∧
      ∀ p : Side, starts p s ≤ ps.length := by
  induction ps with
  | nil =>
    refine ⟨List.replicate t.length .second, ?_, fun p => pure_bound p .second _⟩
    rw [mask_projections]
    simp [projection_pure]
  | cons xy ps ih =>
    rcases xy with ⟨x, y⟩
    obtain ⟨s, hs, hr⟩ := ih
    let a := List.replicate x.length Side.second
    let b := List.replicate y.length Side.first
    refine ⟨a ++ (b ++ s), ?_, ?_⟩
    · obtain ⟨hl, hf, hh⟩ := (mask_projections _ _ _ _).mp hs
      rw [mask_projections]
      simp only [List.map_cons, List.flatten_cons, List.append_assoc]
      refine ⟨by simp [a, b, hl], ?_, ?_⟩
      · rw [projection_append .first x _ a _ (by simp [a]),
            projection_append .first y _ b _ (by simp [b]), hf]
        simp [a, b, projection_pure]
      · rw [projection_append .second x _ a _ (by simp [a]),
            projection_append .second y _ b _ (by simp [b]), hh]
        simp [a, b, projection_pure]
    · intro p
      rw [starts_append, starts_append, List.length_cons]
      have ha : starts p a ≤ 0 := pure_bound p .second _
      have hb : starts (lastSide p a) b ≤ 1 := pure_bound _ .first _
      have := hr (lastSide (lastSide p a) b)
      omega

private theorem stage_to_mask {A B : Set (List Bool)} {w : List Bool} {k : Nat}
    (hw : w ∈ fixedDegreeInsertion k A B) :
    ∃ u ∈ A, ∃ v ∈ B, ∃ s, ValidMask u v w s ∧ rho s ≤ k := by
  obtain ⟨ps, rfl, t, hv, hu, rfl⟩ := hw
  obtain ⟨s, hs, hr⟩ := make_mask ps t
  exact ⟨_, hu, _, hv, s, hs, by rw [rho_starts]; exact hr .second⟩

private def src : Set (List Bool) := {[true, true, true]}

private noncomputable def word (x y z : ℕ) := gap true [false, false] [x, y, z]

-- All triples of total mass 15 outside the target's deletion region,
-- together with the single balanced predecessor.
private def keep (x y z : ℕ) : Prop :=
  x + y + z = 15 ∧ (6 < x ∨ 6 < y ∨ 6 < z ∨ x = 5 ∧ y = 5 ∧ z = 5)

private def hosts : Set (List Bool) :=
  {v | ∃ x y z, keep x y z ∧ v = word x y z}

private theorem hosts_finite : hosts.Finite := by
  let box := (Set.Iic (15 : Nat)) ×ˢ ((Set.Iic (15 : Nat)) ×ˢ Set.Iic (15 : Nat))
  have hb : box.Finite := (Set.finite_Iic _).prod ((Set.finite_Iic _).prod (Set.finite_Iic _))
  apply (hb.image (fun t => word t.1 t.2.1 t.2.2)).subset
  rintro v ⟨x, y, z, ⟨hs, _⟩, rfl⟩
  exact ⟨(x, y, z), ⟨show x ≤ 15 by omega, show y ≤ 15 by omega, show z ≤ 15 by omega⟩, rfl⟩

private theorem single_spectra (v : List Bool) (hv : v ∈ hosts) :
    spectrum [true, true, true] v = {r | 1 ≤ r ∧ r ≤ 3} := by
  obtain ⟨x, y, z, _, rfl⟩ := hv
  exact inserted_spectrum true 3 [false, false] [x, y, z] (by simp) rfl (by decide)

private theorem put {x y z : Nat} (hk : keep x y z) (i j k d : Nat)
    (hm : i + j + k = 3) (hr : occupied [i, j, k] ≤ d) :
    word (x + i) (y + j) (z + k) ∈ fixedDegreeInsertion d src hosts := by
  have he : [i, j, k].sum = 3 := by simpa [List.sum_cons, Nat.add_assoc] using hm
  obtain ⟨⟨hs, hc, _⟩, _⟩ :=
    inserted_degree true 3 [false, false] [x, y, z] [i, j, k] (by simp) rfl rfl he
  exact mask_to_stage (A := src) (B := hosts) (k := d)
    (u := List.replicate 3 true) (v := word x y z) (by exact Set.mem_singleton _)
    ⟨x, y, z, hk, rfl⟩ hs (hc.trans_le hr)

private theorem off_center (x y z : Nat) (hm : x + y + z = 18)
    (h : ¬ (x = 6 ∧ y = 6 ∧ z = 6)) :
    word x y z ∈ fixedDegreeInsertion 1 src hosts := by
  have choice : (3 ≤ x ∧ keep (x - 3) y z) ∨ (3 ≤ y ∧ keep x (y - 3) z) ∨
      (3 ≤ z ∧ keep x y (z - 3)) := by
    unfold keep
    omega
  rcases choice with ⟨hx, hk⟩ | ⟨hy, hk⟩ | ⟨hz, hk⟩
  · simpa [Nat.sub_add_cancel hx] using put hk 3 0 0 1 rfl (by decide)
  · simpa [Nat.sub_add_cancel hy] using put hk 0 3 0 1 rfl (by decide)
  · simpa [Nat.sub_add_cancel hz] using put hk 0 0 3 1 rfl (by decide)

private theorem lower {k : Nat} {w : List Bool}
    (hw : w ∈ fixedDegreeInsertion k src hosts) :
    ∃ x y z, x + y + z = 18 ∧ w = word x y z ∧
      (x = 6 → y = 6 → z = 6 → 3 ≤ k) := by
  obtain ⟨u, hu, v, ⟨x, y, z, ⟨hm, hk⟩, rfl⟩, s, hs, hr⟩ := stage_to_mask hw
  have hu' : u = List.replicate 3 true := hu
  subst u
  obtain ⟨e, ⟨he, ht, hw'⟩, _⟩ :=
    (inserted_gap_iff true 3 [false, false] [x, y, z] w (by simp) rfl).mp ⟨s, hs⟩
  have ho : occupied e ≤ k := by
    have hd := (inserted_degree true 3 [false, false] [x, y, z] e (by simp) rfl he ht).1
    rw [← hw'] at hd
    exact (hd.2.2 s hs).trans hr
  match e with
  | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => simp at he
  | [i, j, l] =>
    simp only [List.sum_cons, List.sum_nil] at ht
    refine ⟨x + i, y + j, z + l, by omega, hw', ?_⟩
    intro hx hy hz
    have hi : i = 1 := by omega
    have hj : j = 1 := by omega
    have hl : l = 1 := by omega
    subst i
    subst j
    subst l
    exact (show 3 = occupied [1, 1, 1] by decide).trans_le ho

private theorem one_eq_two :
    fixedDegreeInsertion 1 src hosts = fixedDegreeInsertion 2 src hosts := by
  apply Set.Subset.antisymm
  · intro w hw
    obtain ⟨u, hu, v, hv, s, hs, hr⟩ := stage_to_mask hw
    exact mask_to_stage hu hv hs (hr.trans (by decide))
  · intro w hw
    obtain ⟨x, y, z, hm, rfl, hk⟩ := lower hw
    exact off_center x y z hm (fun h => by have := hk h.1 h.2.1 h.2.2; omega)

private theorem center_late : word 6 6 6 ∉ fixedDegreeInsertion 2 src hosts := by
  intro hw
  obtain ⟨x, y, z, _, he, hk⟩ := lower hw
  have eq := (gap_injective true [false, false] [false, false] [6, 6, 6] [x, y, z]
    (by simp) (by simp) rfl rfl he).2
  simp only [List.cons.injEq] at eq
  have := hk eq.1.symm eq.2.1.symm eq.2.2.1.symm
  omega

/-- Competing hosts eliminate all representatives of minimum degree two. -/
theorem result : ¬ claim := by
  intro h
  have center : word 6 6 6 ∈ fixedDegreeInsertion 3 src hosts :=
    put (x := 5) (y := 5) (z := 5) (by norm_num [keep]) 1 1 1 3 rfl (by decide)
  exact center_late (h hosts hosts_finite single_spectra one_eq_two center)

end D5.S1.Words.HughesDegreeErasure
