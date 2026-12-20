/- GID: D5/S3/Combinatorics/HexagonalCirclePacking/PeaklessMotzkin
   generality: G
   mirror-B: D5/B/S3/Combinatorics/HexagonalCirclePacking/PeaklessMotzkin
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Four-coloured peakless Motzkin paths correspond to native Schroeder pairs. -/

import D5.S3.Combinatorics.HexagonalCirclePacking.SchroderFirstReturn
import Mathlib.Data.Fin.Basic

/-! Four-coloured peakless Motzkin paths correspond to native Schroeder pairs. -/

set_option autoImplicit false
set_option warningAsError true

namespace D5.S3.Combinatorics.HexagonalCirclePacking

open D5.S3.Combinatorics.VincularStack.SchroderPathEnumeration
open DyckStep

/-- The Boolean index says whether the path is nonempty.
    Only a nonempty path can appear inside an arch. -/
inductive Motzkin : Bool → Type where
  | empty : Motzkin false
  | flat {b : Bool} (color : Fin 4) (tail : Motzkin b) : Motzkin true
  | arch {b : Bool} (interior : Motzkin true) (tail : Motzkin b) : Motzkin true

def Motzkin.grade {b : Bool} : Motzkin b → Nat
  | .empty => 0
  | .flat _ t => 1 + t.grade
  | .arch i t => 2 + i.grade + t.grade

theorem Motzkin.positive (m : Motzkin true) : 0 < m.grade := by
  cases m <;> simp [grade]

abbrev ColoredMotzkin := Σ b, Motzkin b
abbrev ColoredMotzkin.grade (m : ColoredMotzkin) := m.2.grade
abbrev ColoredMotzkin.empty : ColoredMotzkin := ⟨false, .empty⟩
abbrev ColoredMotzkin.flat (c : Fin 4) (t : ColoredMotzkin) : ColoredMotzkin :=
  ⟨true, .flat c t.2⟩
abbrev ColoredMotzkin.arch (i : Motzkin true) (t : ColoredMotzkin) : ColoredMotzkin :=
  ⟨true, .arch i t.2⟩

def ColoredMotzkin.interior (m : ColoredMotzkin) (h : 0 < m.grade) : Motzkin true :=
  match m with
  | ⟨true, i⟩ => i
  | ⟨false, .empty⟩ => False.elim (by simp [ColoredMotzkin.grade, Motzkin.grade] at h)

@[simp] theorem ColoredMotzkin.interior_grade (m : ColoredMotzkin) (h : 0 < m.grade) :
    (m.interior h).grade = m.grade := by
  rcases m with ⟨b, m⟩
  cases b
  · cases m
    exact False.elim (by simp [ColoredMotzkin.grade, Motzkin.grade] at h)
  · rfl

abbrev SchroderPair := Schroder × Schroder
abbrev SchroderPair.grade (p : SchroderPair) := p.1.grade + p.2.grade

private def flatPair (c : Fin 4) (p : SchroderPair) : SchroderPair :=
  if c = 0 then (.h p.1, p.2)
  else if c = 1 then (.arch .empty p.1, p.2)
  else if c = 2 then (.empty, .arch p.1 p.2)
  else if p.1 = .empty then (.empty, .h p.2)
  else (.arch p.1 p.2, .empty)

private def archPair (i t : SchroderPair) : SchroderPair :=
  match i.2 with
  | .empty => (.arch (.h t.1) t.2, i.1)
  | .h _ | .arch _ _ => (.arch (.arch i.1 t.1) t.2, i.2)

def Motzkin.toSchroderPair {b : Bool} : Motzkin b → SchroderPair
  | .empty => (.empty, .empty)
  | .flat c t => flatPair c t.toSchroderPair
  | .arch i t => archPair i.toSchroderPair t.toSchroderPair

@[simp] private theorem flatPair_grade (c : Fin 4) (p : SchroderPair) :
    (flatPair c p).grade = 1 + p.grade := by
  rcases p with ⟨x, y⟩
  unfold flatPair
  split_ifs with _ _ _ h <;> simp_all [SchroderPair.grade, Schroder.grade] <;> omega

@[simp] private theorem archPair_grade (i t : SchroderPair) :
    (archPair i t).grade = 2 + i.grade + t.grade := by
  rcases i with ⟨x, y⟩
  rcases t with ⟨v, w⟩
  cases y <;> simp [archPair, SchroderPair.grade, Schroder.grade] <;> omega

theorem Motzkin.toSchroderPair_grade {b : Bool} (m : Motzkin b) :
    m.toSchroderPair.grade = m.grade := by
  induction m <;> simp_all [toSchroderPair, grade, Schroder.grade]

private theorem Schroder.grade_positive {s : Schroder} (h : s ≠ .empty) : 0 < s.grade := by
  cases s <;> simp_all [Schroder.grade]

private theorem ColoredMotzkin.positive_of_pair (m : ColoredMotzkin) (p : SchroderPair)
    (hm : m.2.toSchroderPair = p) (hp : 0 < p.grade) : 0 < m.grade := by
  rwa [← hm, Motzkin.toSchroderPair_grade] at hp

@[simp] private theorem ColoredMotzkin.interior_pair (m : ColoredMotzkin) (h : 0 < m.grade) :
    (m.interior h).toSchroderPair = m.2.toSchroderPair := by
  rcases m with ⟨b, m⟩
  cases b
  · cases m
    exact False.elim (by simp [ColoredMotzkin.grade, Motzkin.grade] at h)
  · rfl

private abbrev Preimage (s t : Schroder) :=
  {m : ColoredMotzkin // m.2.toSchroderPair = (s, t)}

private def decodeFlat (c : Fin 4) {x y s t : Schroder} (m : Preimage x y)
    (h : flatPair c (x, y) = (s, t)) : Preimage s t :=
  ⟨ColoredMotzkin.flat c m.1, by
    change flatPair c m.1.2.toSchroderPair = (s, t)
    rw [m.2, h]⟩

private def decodeArch {v w x y s t : Schroder} (i : Preimage v w) (tail : Preimage x y)
    (pos : 0 < SchroderPair.grade (v, w)) (h : archPair (v, w) (x, y) = (s, t)) : Preimage s t :=
  ⟨ColoredMotzkin.arch (i.1.interior (i.1.positive_of_pair _ i.2 pos)) tail.1, by
    change archPair _ tail.1.2.toSchroderPair = (s, t)
    rw [ColoredMotzkin.interior_pair, i.2, tail.2, h]⟩

/-- The seven positive - degree inverse cases, with the zero pair as a base case. -/
private def decode (s t : Schroder) : Preimage s t :=
  match s, t with
  | .empty, .empty => ⟨ColoredMotzkin.empty, rfl⟩
  -- Row 1
  | .h x, y => decodeFlat 0 (decode x y) (by simp [flatPair])
  -- Row 2
  | .arch .empty x, y => decodeFlat 1 (decode x y) (by simp [flatPair])
  -- Row 3
  | .empty, .arch x y => decodeFlat 2 (decode x y) (by simp [flatPair])
  -- Row 4
  | .empty, .h y => decodeFlat 3 (decode .empty y) (by simp [flatPair])
  | .arch (.h x) y, v =>
    if hv : v = .empty then
      -- Row 5, with horizontal first step in the interior
      decodeFlat 3 (decode (.h x) y) (by simp [flatPair, hv])
    else
      -- Row 6
      decodeArch (decode v .empty) (decode x y)
        (by simpa [SchroderPair.grade, Schroder.grade] using Schroder.grade_positive hv) rfl
  | .arch (.arch v x) y, w =>
    if hw : w = .empty then
      -- Row 5, with up first step in the interior
      decodeFlat 3 (decode (.arch v x) y) (by simp [flatPair, hw])
    else
      -- Row 7
      decodeArch (decode v w) (decode x y)
        (by have := Schroder.grade_positive hw
            change 0 < v.grade + w.grade
            omega)
        (by cases w <;> simp_all [archPair])
termination_by s.grade + t.grade
decreasing_by
  all_goals simp only [Schroder.grade]
  all_goals omega

private theorem ColoredMotzkin.interior_eq_of_eq {m : ColoredMotzkin} {i : Motzkin true}
    {h : 0 < m.grade} (hm : m = ⟨true, i⟩) : m.interior h = i := by
  subst m
  rfl

private theorem decode_encode {b : Bool} (m : Motzkin b) :
    (decode m.toSchroderPair.1 m.toSchroderPair.2).1 = ⟨b, m⟩ := by
  induction m with
  | empty => rw [Motzkin.toSchroderPair, decode]
  | @flat b c t iht =>
    rcases ht : t.toSchroderPair with ⟨x, y⟩
    rw [ht] at iht
    rw [Motzkin.toSchroderPair, ht]
    fin_cases c
    · simp [flatPair, decode, decodeFlat, iht]
    · simp [flatPair, decode, decodeFlat, iht]
    · simp [flatPair, decode, decodeFlat, iht]
    · cases x with
      | empty => simp [flatPair, decode, decodeFlat, iht]
      | h x =>
        have ih : (decode (.h x) y).1 = ⟨b, t⟩ := iht
        have hrow : (decode (.arch (.h x) y) .empty).1 =
            ColoredMotzkin.flat 3 (decode (.h x) y).1 := by
          conv_lhs => rw [decode]
          rfl
        simpa [flatPair] using hrow.trans (congrArg (ColoredMotzkin.flat 3) ih)
      | arch v x => simp [flatPair, decode, decodeFlat, iht]
  | @arch b i t ihi iht =>
    rcases hi : i.toSchroderPair with ⟨v, w⟩
    rcases ht : t.toSchroderPair with ⟨x, y⟩
    rw [hi] at ihi
    rw [ht] at iht
    rw [Motzkin.toSchroderPair, hi, ht]
    have nz : 0 < SchroderPair.grade (v, w) := by
      rw [← hi, Motzkin.toSchroderPair_grade]
      exact i.positive
    have recover {h : 0 < (decode v w).1.grade} :
        (decode v w).1.interior h = i := ColoredMotzkin.interior_eq_of_eq ihi
    cases w with
    | empty =>
      have hv : v ≠ .empty := by
        rintro rfl
        change 0 < 0 at nz
        omega
      simp [archPair, decode, hv, decodeArch, recover, iht]
    | h w =>
      simp [archPair, decode, decodeArch, recover, iht]
    | arch a b =>
      simp [archPair, decode, decodeArch, recover, iht]

def motzkinSchroderEquiv : ColoredMotzkin ≃ SchroderPair where
  toFun m := m.2.toSchroderPair
  invFun p := (decode p.1 p.2).1
  left_inv m := decode_encode m.2
  right_inv p := (decode p.1 p.2).2

theorem motzkinSchroderEquiv_grade (m : ColoredMotzkin) :
    (motzkinSchroderEquiv m).grade = m.grade :=
  m.2.toSchroderPair_grade


abbrev NativePair := Native × Native

def nativePairGrade (p : NativePair) : Nat := pathSize p.1.1 + pathSize p.2.1

def motzkinNativeEquiv : ColoredMotzkin ≃ NativePair :=
  motzkinSchroderEquiv.trans (Equiv.prodCongr schroderEquivNative schroderEquivNative)

theorem motzkinNativeEquiv_grade (m : ColoredMotzkin) :
    nativePairGrade (motzkinNativeEquiv m) = m.grade := by
  change pathSize (schroderEquivNative (motzkinSchroderEquiv m).1).1 +
    pathSize (schroderEquivNative (motzkinSchroderEquiv m).2).1 = m.grade
  rw [schroderEquivNative_grade, schroderEquivNative_grade]
  exact motzkinSchroderEquiv_grade m

def gradeFiberCongr {α β : Type} (e : α ≃ β) (a : α → Nat) (b : β → Nat)
    (grade : ∀ x, b (e x) = a x) (n : Nat) :
    {x : α // a x = n} ≃ {y : β // b y = n} where
  toFun x := ⟨e x.1, (grade x.1).trans x.2⟩
  invFun y := ⟨e.symm y.1, by rw [← grade, e.apply_symm_apply]; exact y.2⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.1)
  right_inv y := Subtype.ext (e.apply_symm_apply y.1)

private def nativePairFiberEquiv (n : Nat) :
    {p : NativePair // nativePairGrade p = n} ≃
      (Σ i : Fin (n + 1), Paths i.val × Paths (n - i.val)) where
  toFun p := by
    have h := p.2
    unfold nativePairGrade at h
    exact ⟨⟨pathSize p.1.1.1, by omega⟩,
      ⟨p.1.1.1, p.1.1.2, rfl⟩, ⟨p.1.2.1, p.1.2.2, by
        change pathSize p.1.2.1 = n - pathSize p.1.1.1
        omega⟩⟩
  invFun := fun ⟨i, p, q⟩ => by
    refine ⟨(⟨p.1, p.2.1⟩, ⟨q.1, q.2.1⟩), ?_⟩
    have hp := p.2.2
    have hq := q.2.2
    have hi := i.isLt
    unfold nativePairGrade
    dsimp
    omega
  left_inv := by rintro ⟨⟨⟨p, hp⟩, ⟨q, hq⟩⟩, hg⟩; rfl
  right_inv := by
    rintro ⟨⟨i, hi⟩, ⟨p, hp, hsize⟩, ⟨q, hq, hqsize⟩⟩
    change pathSize p = i at hsize
    subst i
    rfl

def motzkinPathsEquiv (n : Nat) :
    {m : ColoredMotzkin // m.grade = n} ≃
      (Σ i : Fin (n + 1), Paths i.val × Paths (n - i.val)) :=
  (gradeFiberCongr motzkinNativeEquiv ColoredMotzkin.grade
    nativePairGrade motzkinNativeEquiv_grade n).trans (nativePairFiberEquiv n)

end D5.S3.Combinatorics.HexagonalCirclePacking
