/- GID: D5/S3/ConceptDynamics/GraphColoring/RoseWindow/RoseWalkCoordinates
   generality: G
   mirror-B: none(waiver:explained-by-rozman-self-reverse-blueprint)
   mirror-E: none(waiver:unbounded-constructive-proof)
   anchors: []
   utility: none
   digest: Supporting results for the self-reverse distance magic obstruction for Rose window graphs. -/

import D5.S3.ConceptDynamics.GraphColoring.RoseWindow.RoseEndpoint

namespace Rozman

/-- Integer coefficients of 1 and q for a walk from the rim root. -/
abbrev WalkCoord := Bool × ℤ × ℤ

def walkRoot : WalkCoord := (false, 0, 0)

def stepCoord (x : WalkCoord) (i : Fin 4) : WalkCoord :=
  ![(x.1, x.2.1 + 1, x.2.2 - if x.1 then 1 else 0),
    (x.1, x.2.1 - 1, x.2.2 + if x.1 then 1 else 0),
    (!x.1, x.2),
    (!x.1, x.2.1 + (if x.1 then -2 else 2),
      x.2.2 + (if x.1 then -1 else 1))] i

def evalCoord (t : ℕ) (ε : ℤ) (x : WalkCoord) : Vertex (N t) :=
  (x.1, (x.2.1 : ZMod (N t)) + (x.2.2 : ZMod (N t)) * q t ε)

theorem eval_step (t : ℕ) (ε : ℤ) (x : WalkCoord) (i : Fin 4) :
    evalCoord t ε (stepCoord x i) = port (a t ε) (s t ε) (evalCoord t ε x) i := by
  rcases x with ⟨d, j, k⟩
  cases d <;> fin_cases i <;> simp [stepCoord, evalCoord, port, a, s] <;> ring

theorem step_e_bound (x : WalkCoord) (i : Fin 4) :
    |(stepCoord x i).2.1| ≤ |x.2.1| + 2 := by
  rcases x with ⟨d, j, k⟩
  cases d <;> fin_cases i <;> simp [stepCoord, abs_le] <;> have hj := neg_abs_le j <;> have hk := le_abs_self j <;> omega

private theorem pos_small_eq_of_dvd {d e : ℤ} (hd : d ∣ e) (hl : -d < e) (hu : e < d) :
    e = 0 := by
  obtain ⟨k, hk⟩ := hd
  by_cases hp : k ≥ 1
  · have : d ≤ d*k := by
      have hdp : 0 ≤ d := by omega
      calc
        d = d*1 := (mul_one d).symm
        _ ≤ d*k := mul_le_mul_of_nonneg_left hp hdp
    omega
  · by_cases hn : k ≤ -1
    · have : d*k ≤ -d := by
        have hdp : 0 ≤ d := by omega
        calc
          d*k ≤ d*(-1) := mul_le_mul_of_nonneg_left hn hdp
          _ = -d := by ring
      omega
    · have : k = 0 := by omega
      simp [this] at hk
      exact hk

private theorem coord_dvd_iff {t : ℕ} {ε e c : ℤ} (ht : 3 ≤ t) (he : ε = 1 ∨ ε = -1)
    (hb : |e| ≤ 16) : (N t : ℤ) ∣ e + c*(6*ε*t) ↔ e = 0 ∧ (4 : ℤ) ∣ c := by
  have ht' : (3 : ℤ) ≤ (t : ℤ) := by exact_mod_cast ht
  have hn : (N t : ℤ) = 24*(t : ℤ) := by simp [N]
  rw [hn]
  constructor
  · rintro ⟨k, hk⟩
    have hd : (6*(t : ℤ)) ∣ e :=
      ⟨4*k-c*ε, by linear_combination hk⟩
    have ez := pos_small_eq_of_dvd hd (by have := neg_abs_le e; omega)
      (by have := le_abs_self e; omega)
    refine ⟨ez, ?_⟩
    rw [ez, zero_add] at hk
    have hz : c*ε = 4*k := by
      apply mul_left_cancel₀ (a := 6*(t : ℤ)) (by positivity)
      linear_combination hk
    rcases he with h | h
    · exact ⟨k, by simpa [h] using hz⟩
    · exact ⟨-k, by rw [h] at hz; linear_combination -hz⟩
  · rintro ⟨rfl, k, rfl⟩
    exact ⟨k*ε, by ring⟩

theorem evalCoord_eq_iff {t : ℕ} {ε : ℤ} (ht : 3 ≤ t) (he : ε = 1 ∨ ε = -1)
    {x y : WalkCoord} (hb : |x.2.1| + |y.2.1| ≤ 16) :
    evalCoord t ε x = evalCoord t ε y ↔
      x.1 = y.1 ∧ x.2.1 = y.2.1 ∧ (4 : ℤ) ∣ y.2.2 - x.2.2 := by
  rcases x with ⟨d, j, k⟩
  rcases y with ⟨d', j', k'⟩
  change |j| + |j'| ≤ 16 at hb
  have hb' : |j'-j| ≤ 16 := by
    calc
      |j'-j| ≤ |j'| + |j| := abs_sub _ _
      _ ≤ 16 := by omega
  simp only [evalCoord, q, Prod.mk.injEq]
  rw [← Int.cast_mul, ← Int.cast_mul, ← Int.cast_add, ← Int.cast_add,
    ZMod.intCast_eq_intCast_iff_dvd_sub,
    show j' + k'*(6*ε*t) - (j+k*(6*ε*t)) = j'-j + (k'-k)*(6*ε*t) by ring,
    coord_dvd_iff ht he hb']
  simp only [sub_eq_zero, eq_comm (a := j') (b := j)]

def walkEnds {α : Type*} (step : α → Fin 4 → α) : ℕ → α → List α
  | 0, x => [x]
  | k+1, x => (List.finRange 4).flatMap fun i => walkEnds step k (step x i)

theorem walkEnds_eval (t : ℕ) (ε : ℤ) (k : ℕ) (x : WalkCoord) :
    (walkEnds stepCoord k x).map (evalCoord t ε) =
      walkEnds (port (a t ε) (s t ε)) k (evalCoord t ε x) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => simp [walkEnds, List.map_flatMap, ih, eval_step]

theorem walkEnds_bound {k : ℕ} {x y : WalkCoord} (h : y ∈ walkEnds stepCoord k x) :
    |y.2.1| ≤ |x.2.1| + 2*k := by
  induction k generalizing x with
  | zero => simp [walkEnds] at h; subst y; omega
  | succ k ih =>
    obtain ⟨i, -, hi⟩ := List.mem_flatMap.mp h
    have hb := ih hi
    have hs := step_e_bound x i
    omega

def walkCount {α : Type*} [BEq α] (step : α → Fin 4 → α) (k : ℕ) (x y : α) : ℕ :=
  (walkEnds step k x).count y

theorem walkCount_transfer {t : ℕ} {ε : ℤ} (ht : 3 ≤ t) (he : ε = 1 ∨ ε = -1)
    (k : ℕ) (x y : WalkCoord) (hb : |x.2.1| + |y.2.1| + 2*k ≤ 16) :
    walkCount (port (a t ε) (s t ε)) k (evalCoord t ε x) (evalCoord t ε y) =
      walkCount (port (a 3 (-1)) (s 3 (-1))) k (evalCoord 3 (-1) x) (evalCoord 3 (-1) y) := by
  unfold walkCount
  rw [← walkEnds_eval, ← walkEnds_eval]
  simp only [List.count_eq_countP, List.countP_map, Function.comp_def]
  apply List.countP_congr
  intro z hz
  have hv := walkEnds_bound hz
  have hb' : |z.2.1| + |y.2.1| ≤ 16 := by omega
  simpa only [beq_iff_eq] using
    ((evalCoord_eq_iff ht he hb').trans
      (evalCoord_eq_iff (by decide : 3 ≤ 3) (Or.inr rfl) hb').symm)

end Rozman
