/- GID: D5/S3/ConceptDynamics/GraphColoring/RoseWindow/RoseCover
   generality: G
   mirror-B: none(waiver:explained-by-rozman-self-reverse-blueprint)
   mirror-E: none(waiver:unbounded-constructive-proof)
   anchors: []
   utility: none
   digest: Supporting results for the self-reverse distance magic obstruction for Rose window graphs. -/

import D5.S3.ConceptDynamics.GraphColoring.RoseWindow.OddFibre
import Mathlib.Data.ZMod.Basic

namespace Rozman

open D5.S3.ConceptDynamics.GraphColoring.GraphCoverDomination (IsCover)

abbrev Vertex (n : ℕ) := Bool × ZMod n

/-- The four ports at a rim or hub vertex, in order. -/
def port {n : ℕ} (a s : ZMod n) (x : Vertex n) : Fin 4 → Vertex n :=
  ![ (x.1, x.2 + (if x.1 then s else 1)),
     (x.1, x.2 - (if x.1 then s else 1)),
     (!x.1, x.2),
     (!x.1, if x.1 then x.2 + a else x.2 - a) ]

/-- The spoke coordinates are `uᵢ—vᵢ` and `vᵢ—uᵢ₊ₐ`.
A coincident or loop port is collapsed by the simple graph convention. -/
def rose {n : ℕ} (a s : ZMod n) : SimpleGraph (Vertex n) where
  Adj x y := y ≠ x ∧ ∃ i, port a s x i = y
  symm := ⟨by
    rintro ⟨b, x⟩ y ⟨hne, i, rfl⟩
    refine ⟨Ne.symm hne, ?_⟩
    fin_cases i
    · exact ⟨1, by simp [port]⟩
    · exact ⟨0, by simp [port]⟩
    · exact ⟨2, by simp [port]⟩
    · exact ⟨3, by cases b <;> simp [port]⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance roseDecidableAdj {n : ℕ} (a s : ZMod n) :
    DecidableRel (rose a s).Adj := fun x y => inferInstanceAs
      (Decidable (y ≠ x ∧ ∃ i, port a s x i = y))

theorem rose_connected {n : ℕ} [NeZero n] (a s : ZMod n) : (rose a s).Connected := by
  have hrim (j : ℕ) : (rose a s).Reachable (false, 0) (false, (j : ZMod n)) := by
    induction j with
    | zero => simpa only [Nat.cast_zero] using (SimpleGraph.Reachable.refl (G := rose a s) (false, 0))
    | succ j ih =>
      rw [Nat.cast_succ]
      by_cases h : ((j : ZMod n) + 1) = (j : ZMod n)
      · rwa [h]
      · exact ih.trans (SimpleGraph.Adj.reachable ⟨fun he => h (congrArg Prod.snd he),
          ⟨0, rfl⟩⟩)
  have hroot (x : Vertex n) : (rose a s).Reachable (false, 0) x := by
    rcases x with ⟨b, j⟩
    have hj := hrim j.val
    rw [ZMod.natCast_zmod_val] at hj
    cases b
    · exact hj
    · exact hj.trans (SimpleGraph.Adj.reachable ⟨by simp, ⟨2, rfl⟩⟩)
  exact ⟨fun x y => (hroot x).symm.trans (hroot y)⟩

def N (t : ℕ) : ℕ := 24 * t

instance n_neZero (t : ℕ) [NeZero t] : NeZero (N t) :=
  ⟨Nat.mul_ne_zero (by decide) (NeZero.ne t)⟩

def index24 (t : ℕ) : ZMod (N t) →+* ZMod 24 := ZMod.castHom (dvd_mul_right 24 t) _

def project {t : ℕ} (x : Vertex (N t)) : Vertex 24 := (x.1, index24 t x.2)

theorem project_surjective (t : ℕ) : Function.Surjective (project (t := t)) := by
  rintro ⟨b, i⟩
  obtain ⟨j, hj⟩ := ZMod.castHom_surjective (dvd_mul_right 24 t) i
  exact ⟨(b, j), congrArg (b, ·) hj⟩

theorem project_port {t : ℕ} (a s : ZMod (N t)) (x : Vertex (N t)) (i : Fin 4) :
    project (port a s x i) = port (index24 t a) (index24 t s) (project x) i := by
  rcases x with ⟨b, j⟩
  cases b <;> fin_cases i <;> simp [port, project]

theorem index24_val {t : ℕ} [NeZero t] (x : ZMod (N t)) :
    (index24 t x).val = x.val % 24 := by
  rw [← ZMod.natCast_zmod_val x, map_natCast, ZMod.val_natCast, ZMod.val_natCast]
  exact (Nat.mod_mod_of_dvd _ (dvd_mul_right 24 t)).symm

def index24_fibre_equiv {t : ℕ} [NeZero t] (j : ZMod 24) :
    {x : ZMod (N t) // index24 t x = j} ≃ Fin t where
  toFun x := ⟨x.val.val / 24, by
    have h : x.val.val < N t := ZMod.val_lt x.val
    exact (Nat.div_lt_iff_lt_mul (by decide)).mpr (by simpa [N, Nat.mul_comm] using h)⟩
  invFun k := ⟨(j.val + 24 * k.val : ℕ), by
    rw [map_natCast, Nat.cast_add, Nat.cast_mul]
    rw [ZMod.natCast_zmod_val]
    change j + (24 : ZMod 24) * _ = j
    rw [show (24 : ZMod 24) = 0 by decide, zero_mul, add_zero]⟩
  left_inv x := by
    have hj := congrArg ZMod.val x.prop
    rw [index24_val] at hj
    apply Subtype.ext
    change ((j.val + 24 * (x.val.val / 24) : ℕ) : ZMod (N t)) = x.val
    rw [← hj, Nat.mod_add_div, ZMod.natCast_zmod_val]
  right_inv k := by
    apply Fin.ext
    change (((j.val + 24 * k.val : ℕ) : ZMod (N t)).val / 24) = k.val
    have hj := ZMod.val_lt j
    have hk := k.isLt
    rw [ZMod.val_natCast_of_lt (show j.val + 24 * k.val < N t by unfold N; omega)]
    omega

def fibreEquiv {t : ℕ} [NeZero t] (v : Vertex 24) :
    {x : Vertex (N t) // project x = v} ≃ Fin t :=
  (show {x : Vertex (N t) // project x = v} ≃ {x : ZMod (N t) // index24 t x = v.2} from
    { toFun := fun x => ⟨x.val.2, congrArg Prod.snd x.prop⟩
      invFun := fun i => ⟨(v.1, i.val), Prod.ext rfl i.prop⟩
      left_inv := fun x => Subtype.ext (Prod.ext (congrArg Prod.fst x.prop).symm rfl)
      right_inv := fun _ => rfl }).trans (index24_fibre_equiv v.2)

theorem project_isCover {t : ℕ} [NeZero t] {a s : ZMod (N t)}
    (ha : index24 t a = 16) (hs : index24 t s = 19) :
    IsCover (rose a s) (rose (16 : ZMod 24) 19) project t := by
  have hports : ∀ v : Vertex 24, Function.Injective (port 16 19 v) := by decide
  have hloop : ∀ (v : Vertex 24) (i : Fin 4), port 16 19 v i ≠ v := by decide
  have hproj x i : project (port a s x i) = port 16 19 (project x) i := by
    rw [project_port, ha, hs]
  refine ⟨project_surjective t, fun x => ⟨?_, ?_, ?_⟩, fun v => ?_⟩
  · rintro y ⟨_, i, rfl⟩
    rw [hproj]
    exact ⟨hloop _ _, i, rfl⟩
  · rintro y ⟨_, i, rfl⟩ z ⟨_, j, rfl⟩ he
    rw [hproj, hproj] at he
    rw [hports _ he]
  · rintro y ⟨_, i, rfl⟩
    refine ⟨port a s x i, ⟨?_, i, rfl⟩, hproj x i⟩
    intro he
    exact hloop _ i ((hproj x i).symm.trans (congrArg project he))
  · exact (Nat.card_congr (fibreEquiv v)).trans (Nat.card_fin t)

end Rozman
