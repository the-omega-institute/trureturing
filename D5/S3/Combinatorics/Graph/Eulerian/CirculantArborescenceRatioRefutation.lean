/- GID: D5/S3/Combinatorics/Graph/Eulerian/CirculantArborescenceRatioRefutation
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Eulerian/CirculantArborescenceRatioRefutation
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Combinatorics/Graph/Eulerian/CirculantArborescenceRatioRefutation.extremaClaim; result=D5/S3/Combinatorics/Graph/Eulerian/CirculantArborescenceRatioRefutation.result; claim=D5/S3/Combinatorics/Graph/Eulerian/CirculantArborescenceRatioRefutation.extremaClaim
   digest: The six-neighbor circulant fails to maximize the ratio of rooted arborescence counts. -/

import D5.S3.Combinatorics.Graph.Eulerian.InwardArborescence
import D5.S3.Zeros.GRH.Lib.General.Analysis.OstrowskiTaussky
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Combinatorics.SimpleGraph.LapMatrix
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Gilman's circulant arborescence ratio question

Consider the simple circulant with steps ±1, ±2 and ±3 at every order at least
seven. Question 4.5 of Pico Gilman's *Ratios of Bounds on Arborescences* asks whether it maximizes the greatest-to-least rooted count
ratio among connected simple Eulerian graphs of the same order.
https://arxiv.org/html/2612.00800v1#S4.Thmthm5

The counterexample has a cycle of twelve junctions and a private midpoint on
a second route between each consecutive pair. Directing both routes forward
gives 2048 rooted trees. Directing the midpoint routes backward gives 12.
For every Eulerian orientation of the circulant of order 24, the outgoing
choice bound and a determinant inequality bound its rooted count. The
circulant cofactor and both competing counts are evaluated using triangular
integer determinant certificates. Positivity and attainment convert the strict
cross-product comparison to the statement about extrema.
-/

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace D5.S3.Combinatorics.Graph.Eulerian.CirculantArborescenceRatioRefutation

open Matrix BigOperators D5.S3.Combinatorics.Graph.Eulerian.InwardArborescence
open scoped Matrix ComplexOrder Calc

-- The determinant inequality's import enables classical instances globally.
-- Here the integer certificates use the computable equality instances.
attribute [local instance 1] Classical.decEq

def outNeighbors {n : ℕ} (E : Fin n → Fin n → Prop) [DecidableRel E] (i : Fin n) :
    Finset (Fin n) :=
  Finset.univ.filter (E i)

def outDegree {n : ℕ} (E : Fin n → Fin n → Prop) [DecidableRel E] (i : Fin n) : ℕ :=
  (outNeighbors E i).card

def Orients {n : ℕ} (G : SimpleGraph (Fin n)) (E : Fin n → Fin n → Prop) : Prop :=
  (∀ i j, G.Adj i j ↔ E i j ∨ E j i) ∧ (∀ i j, E i j → ¬ E j i)

def Balanced {n : ℕ} (E : Fin n → Fin n → Prop) [DecidableRel E] : Prop :=
  ∀ i, outDegree E i = outDegree (fun j k => E k j) i

instance {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (E : Fin n → Fin n → Prop)
    [DecidableRel E] : Decidable (Orients G E) := by unfold Orients; infer_instance

instance {n : ℕ} (E : Fin n → Fin n → Prop) [DecidableRel E] :
    Decidable (Balanced E) := by unfold Balanced; infer_instance

/-- Boolean arc tables give one finite code per labeled orientation. -/
structure EulerianOrientation {n : ℕ} (G : SimpleGraph (Fin n)) where
  arc : Fin n → Fin n → Bool
  orients : Orients G (fun i j => arc i j = true)
  balanced : Balanced (fun i j => arc i j = true)

def PositiveStep {n : ℕ} (i j : Fin n) : Prop :=
  j.val = (i.val + 1) % n ∨ j.val = (i.val + 2) % n ∨ j.val = (i.val + 3) % n

instance {n : ℕ} : DecidableRel (@PositiveStep n) := fun _ _ => by
  unfold PositiveStep
  infer_instance

/-- The simple undirected Cayley circulant with steps plus or minus 1, 2 and 3. -/
def circulant (n : ℕ) : SimpleGraph (Fin n) := SimpleGraph.fromRel PositiveStep

instance (n : ℕ) : DecidableRel (circulant n).Adj :=
  inferInstanceAs (DecidableRel (SimpleGraph.fromRel PositiveStep).Adj)

noncomputable def count {n : ℕ} {G : SimpleGraph (Fin n)} (r : Fin n)
    (O : EulerianOrientation G) : ℕ :=
  Fintype.card (InArborescence (fun i j => O.arc i j = true) r)

/-- The greatest oriented count ratio of each eligible graph is bounded by that of the
circulant. The right pair can be chosen to attain the circulant extrema. -/
def claim : Prop :=
  ∀ (n : ℕ) (hn : 7 ≤ n) (G : SimpleGraph (Fin n)),
    G.Connected →
    (∀ i, Even (Nat.card {j // G.Adj i j})) →
    ∀ (a b : EulerianOrientation G),
    ∃ c d : EulerianOrientation (circulant n),
      count (⟨0, by omega⟩ : Fin n) a * count (⟨0, by omega⟩ : Fin n) d ≤
        count (⟨0, by omega⟩ : Fin n) b * count (⟨0, by omega⟩ : Fin n) c

/-- The reduced out-Laplacian over the integers, with root 0 removed. -/
def grounded {n : ℕ} (E : Fin (n+1) → Fin (n+1) → Prop) [DecidableRel E] :
    Matrix (Fin n) (Fin n) ℤ :=
  fun i j => if i = j then (outDegree E i.succ : ℤ) else if E i.succ j.succ then -1 else 0

private def columnLaplacian {n : ℕ} (E : Fin n → Fin n → Prop) [DecidableRel E] :
    Matrix (Fin n) (Fin n) ℚ :=
  fun i j => (if i = j then (outDegree E j : ℚ) else 0) - if E j i then 1 else 0

private theorem grounded_det_count {n : ℕ} (E : Fin (n+1) → Fin (n+1) → Prop) [DecidableRel E]
    (hloop : ∀ i, ¬ E i i) :
    (grounded E).det = (Fintype.card (InArborescence E 0) : ℤ) := by
  let e : Fin n ≃ {v : Fin (n+1) // v ≠ 0} :=
    Equiv.ofBijective (fun i => ⟨i.succ, Fin.succ_ne_zero i⟩) (by
      constructor
      · intro i j h
        exact Fin.succ_inj.mp (congrArg Subtype.val h)
      · rintro ⟨i, hi⟩
        obtain ⟨j, hj⟩ := Fin.exists_succ_eq_of_ne_zero hi
        exact ⟨j, Subtype.ext hj⟩)
  have hcol (j : Fin (n+1)) : ∑ i, columnLaplacian E i j = 0 := by
    simp [columnLaplacian, Finset.sum_sub_distrib, outDegree, outNeighbors, Finset.sum_boole]
  have hoff (i j : Fin (n+1)) (hij : i ≠ j) :
      columnLaplacian E i j = if E j i then -1 else 0 := by
    simp only [columnLaplacian, hij, ite_false, zero_sub]
    split <;> simp
  have hc := inward_card_fin E 0 (columnLaplacian E) hcol hoff
  let A := (columnLaplacian E).submatrix (fun i : {v : Fin (n+1) // v ≠ 0} => i.val)
      (fun i : {v : Fin (n+1) // v ≠ 0} => i.val)
  change A.det = _ at hc
  have he (i : Fin n) : (e i).val = i.succ := by
    rfl
  have hm : (A.submatrix e e)ᵀ = (grounded E).map (Int.castRingHom ℚ) := by
    ext i j
    simp only [A, Matrix.transpose_apply, Matrix.submatrix_apply, Matrix.map_apply,
      he, columnLaplacian, grounded, Fin.succ_inj]
    by_cases h : i = j
    · subst j
      simp [hloop]
    · simp only [h, Ne.symm h, ite_false, zero_sub]
      split <;> simp
  have hmap : ((grounded E).map (Int.castRingHom ℚ)).det = ((grounded E).det : ℚ) :=
    ((Int.castRingHom ℚ).map_det (grounded E)).symm
  have hd := congrArg Matrix.det hm
  rw [Matrix.det_transpose, Matrix.det_submatrix_equiv_self, hmap, hc] at hd
  exact_mod_cast hd.symm

private theorem orientation_loopless {n : ℕ} {G : SimpleGraph (Fin n)} (O : EulerianOrientation G)
    (i : Fin n) : ¬ O.arc i i = true :=
  fun h => G.ne_of_adj ((O.orients.1 i i).mpr (Or.inl h)) rfl

private theorem orientation_det {n : ℕ} {G : SimpleGraph (Fin (n+1))}
    (O : EulerianOrientation G) :
    (grounded (fun i j => O.arc i j = true)).det = (count 0 O : ℤ) :=
  grounded_det_count _ (orientation_loopless O)

/-- Both routes on each bond point in the forward direction. -/
def forward (i j : Fin 24) : Bool :=
  if i.val < 12 then decide (j.val = (i.val + 1) % 12 ∨ j.val = i.val + 12)
  else decide (j.val = (i.val - 12 + 1) % 12)

/-- The direct bond points forward and the route through its midpoint points backward. -/
def mixed (i j : Fin 24) : Bool :=
  if i.val < 12 then decide (j.val = (i.val + 1) % 12 ∨ j.val = 12 + (i.val + 11) % 12)
  else decide (j.val = i.val - 12)

def triangularRing : SimpleGraph (Fin 24) :=
  SimpleGraph.fromRel (fun i j => forward i j = true)

instance : DecidableRel triangularRing.Adj :=
  inferInstanceAs (DecidableRel (SimpleGraph.fromRel (fun i j => forward i j = true)).Adj)

def high : EulerianOrientation triangularRing where
  arc := forward
  orients := by decide +kernel
  balanced := by decide +kernel

def low : EulerianOrientation triangularRing where
  arc := mixed
  orients := by decide +kernel
  balanced := by decide +kernel

private def predecessor (i : Fin 24) : Fin 24 :=
  ⟨if i.val < 12 then i.val - 1 else i.val - 12, by split <;> omega⟩

private theorem predecessor_adj :
    ∀ i : Fin 24, i ≠ 0 → triangularRing.Adj i (predecessor i) ∧
      (predecessor i).val < i.val := by
  decide +kernel

private theorem triangularRing_connected : triangularRing.Connected := by
  have reach (k : ℕ) : ∀ i : Fin 24, i.val = k → triangularRing.Reachable i 0 := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro i hi
      by_cases hz : i = 0
      · subst i
        exact .refl _
      · obtain ⟨hadj, hlt⟩ := predecessor_adj i hz
        exact hadj.reachable.trans (ih _ (by omega) _ rfl)
  refine SimpleGraph.Connected.mk (fun i j => ?_)
  exact (reach _ i rfl).trans (reach _ j rfl).symm

private theorem triangularRing_even (i : Fin 24) : Even (Nat.card {j // triangularRing.Adj i j}) := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hd : ∀ i : Fin 24,
      (Finset.univ.filter (triangularRing.Adj i)).card = if i.val < 12 then 4 else 2 := by
    decide +kernel
  rw [hd]
  split <;> decide

/-- The undirected Laplacian cofactor of the 24-vertex circulant. -/
def circulantCofactor : Matrix (Fin 23) (Fin 23) ℤ :=
  fun i j => if i = j then 6 else if (circulant 24).Adj i.succ j.succ then -1 else 0

private def table (rows : Array (Array ℤ)) : Matrix (Fin 23) (Fin 23) ℤ :=
  fun i j => (rows[i.val]?.getD #[])[j.val]?.getD 0

private theorem determinant_certificate (A B : Matrix (Fin 23) (Fin 23) ℤ)
    (d : Fin 23 → ℤ) (value : ℤ) (hB : B.IsLowerTriangular)
    (hUpper : (B * A).IsUpperTriangular) (hdiag : ∀ i, (B * A) i i = d i)
    (hnz : (∏ i, B i i) ≠ 0)
    (hprod : (∏ i, d i) = (∏ i, B i i) * value) : A.det = value := by
  have h := Matrix.det_mul B A
  rw [Matrix.det_of_isUpperTriangular hUpper, Matrix.det_of_isLowerTriangular B hB] at h
  simp_rw [hdiag] at h
  exact mul_left_cancel₀ hnz (h.symm.trans hprod)

private def circulantElimination : Matrix (Fin 23) (Fin 23) ℤ := table #[
  #[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[1, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[1, 1, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[1, 1, 1, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[1, 2, 2, 2, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[35, 46, 82, 82, 77, 252, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[3423, 4753, 5986, 9799, 9310, 8631, 26691, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[7081, 10780, 14259, 17447, 25893, 24353, 22316, 66203, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[4015, 5694, 8085, 10311, 11753, 16737, 15582, 14109, 40582, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[2542, 3669, 4926, 6657, 7889, 8799, 12117, 11166, 10039, 28152, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[12728, 18531, 25244, 32593, 40621, 46991, 51443, 68924, 63121, 56408, 154960, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[113006, 162914, 223331, 291791, 349356, 422919, 479220, 515961, 677855, 617438, 548978, 1482614, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[1164919, 1685426, 2293070, 3011018, 3643549, 4253508, 5025636, 5592636, 5955139, 7697966, 6980018, 6181070, 16453297, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[36003905, 52114342, 71104738, 92804350, 112773059, 132932772, 151897284, 175784868, 193232333, 203856322, 260017438, 234905314, 207300695, 545025096, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[477668955, 690587135, 942496919, 1232929676, 1490427260, 1763368488, 2033029299, 2280152043, 2601175731, 2830122596, 2962788884, 3737593076, 3365996543, 2961693315, 7703781387, 0, 0, 0, 0, 0, 0, 0, 0],
  #[2110753009, 3053393125, 4163491241, 5447633688, 6598480812, 7770686812, 8988997129, 10166682877, 11258835125, 12691663460, 13691433924, 14243546548, 17800485157, 15987390377, 14031471245, 36157405388, 0, 0, 0, 0, 0, 0, 0],
  #[1332519625, 1927531476, 2629494750, 3438091524, 4165082957, 4913742918, 5660177418, 6421459656, 7168151203, 7854536250, 8767067190, 9391923786, 9718438247, 12047893998, 10795455828, 9453752430, 24160726507, 0, 0, 0, 0, 0, 0],
  #[841363693, 1216907820, 1660014036, 2171260302, 2628808889, 3101743512, 3578723862, 4044203802, 4527450181, 4998876486, 5429619882, 6011533542, 6401727647, 6593927634, 8117599422, 7258808916, 6344276395, 16095322398, 0, 0, 0, 0, 0],
  #[3718285549, 5378392115, 7336131108, 9595190071, 11620745962, 13704172951, 15813412741, 17897176786, 19962381038, 22100809638, 24181538386, 26077175726, 28673173151, 30378513977, 31166638166, 38134363013, 34038195420, 29698407709, 74851249655, 0, 0, 0, 0],
  #[9585805117, 13865355052, 18913536007, 24735939643, 29956849545, 35337266685, 40756825452, 46132174431, 51528275032, 56850447376, 62363382496, 67729553752, 72592473093, 79347371292, 83695373223, 85568710419, 104134734769, 92799396013, 80842914124, 202554643543, 0, 0, 0],
  #[2059394953, 2978772818, 4063246907, 5314349993, 6435645055, 7591318623, 8757721602, 9908460387, 11068487794, 12228067760, 13369521488, 14555836904, 15708378385, 16747897698, 18212668299, 19136278161, 19504702951, 23622915695, 21021105938, 18287351915, 45575386906, 0, 0],
  #[379700011, 218417066, 270684134, 327147839, 332970412, 365869476, 395245935, 420458022, 448710514, 476319347, 503632448, 530737856, 559131307, 586437642, 610195878, 647464671, 667463692, 669940100, 791619407, 699124454, 603772498, 1461951027, 0],
  #[20137, 19540, 16086, 18905, 18898, 19036, 19733, 20088, 20506, 20965, 21390, 21824, 22249, 22708, 23126, 23481, 24178, 24316, 24309, 27128, 23674, 23077, 43214]
]

private def circulantDiagonal (i : Fin 23) : ℤ :=
  (#[6, 35, 28, 21, 36, 1271, 132406, 324656, 197064, 135590, 741307, 7051413, 77860728, 2567927129, 36157405388, 169125085549, 112667256786, 74851249655, 347236531788, 937550816352, 210520947888, 6297489792, 145728] : Array ℤ)[i.val]?.getD 0

private theorem circulant_det : circulantCofactor.det = 5284358088818688 := by
  apply determinant_certificate _ circulantElimination circulantDiagonal
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

private def forwardElimination : Matrix (Fin 23) (Fin 23) ℤ := table #[
  #[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[1024, 512, 256, 128, 64, 32, 16, 8, 4, 2, 1, 2048, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 512, 256, 128, 64, 32, 16, 8, 4, 2, 1, 0, 1024, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 256, 128, 64, 32, 16, 8, 4, 2, 1, 0, 0, 512, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 128, 64, 32, 16, 8, 4, 2, 1, 0, 0, 0, 256, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 64, 32, 16, 8, 4, 2, 1, 0, 0, 0, 0, 128, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 32, 16, 8, 4, 2, 1, 0, 0, 0, 0, 0, 64, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 16, 8, 4, 2, 1, 0, 0, 0, 0, 0, 0, 32, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 8, 4, 2, 1, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 4, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
]

private def forwardDiagonal (i : Fin 23) : ℤ :=
  (#[2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2048, 1024, 512, 256, 128, 64, 32, 16, 8, 4, 2, 1] : Array ℤ)[i.val]?.getD 0

private theorem forward_det : (grounded (fun i j => forward i j = true)).det = 2048 := by
  apply determinant_certificate _ forwardElimination forwardDiagonal
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

private def mixedElimination : Matrix (Fin 23) (Fin 23) ℤ := table #[
  #[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[1024, 512, 256, 128, 64, 32, 16, 8, 4, 2, 1, 1024, 2048, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[256, 512, 256, 128, 64, 32, 16, 8, 4, 2, 1, 256, 512, 768, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[256, 512, 768, 384, 192, 96, 48, 24, 12, 6, 3, 256, 512, 768, 1024, 0, 0, 0, 0, 0, 0, 0, 0],
  #[32, 64, 96, 128, 64, 32, 16, 8, 4, 2, 1, 32, 64, 96, 128, 160, 0, 0, 0, 0, 0, 0, 0],
  #[64, 128, 192, 256, 320, 160, 80, 40, 20, 10, 5, 64, 128, 192, 256, 320, 384, 0, 0, 0, 0, 0, 0],
  #[16, 32, 48, 64, 80, 96, 48, 24, 12, 6, 3, 16, 32, 48, 64, 80, 96, 112, 0, 0, 0, 0, 0],
  #[16, 32, 48, 64, 80, 96, 112, 56, 28, 14, 7, 16, 32, 48, 64, 80, 96, 112, 128, 0, 0, 0, 0],
  #[1, 2, 3, 4, 5, 6, 7, 8, 4, 2, 1, 1, 2, 3, 4, 5, 6, 7, 8, 9, 0, 0, 0],
  #[4, 8, 12, 16, 20, 24, 28, 32, 36, 18, 9, 4, 8, 12, 16, 20, 24, 28, 32, 36, 40, 0, 0],
  #[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 5, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 0],
  #[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
]

private def mixedDiagonal (i : Fin 23) : ℤ :=
  (#[2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1536, 512, 640, 96, 224, 64, 72, 5, 22, 6, 12] : Array ℤ)[i.val]?.getD 0

private theorem mixed_det : (grounded (fun i j => mixed i j = true)).det = 12 := by
  apply determinant_certificate _ mixedElimination mixedDiagonal
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem high_count : count 0 high = 2048 := by
  exact_mod_cast (orientation_det high).symm.trans forward_det

private theorem low_count : count 0 low = 12 := by
  exact_mod_cast (orientation_det low).symm.trans mixed_det

private theorem parent_unique {n : ℕ} {r v : Fin n} {F : Finset (Fin n × Fin n)}
    (h : Rooted r F) (hv : v ≠ r) : ∃! u, (u, v) ∈ F := by
  obtain ⟨p, hp⟩ := (h.2.2.1 v).exists_walk_length_eq_dist
  have hex : ∃ u, (u, v) ∈ F := by
    cases p with
    | nil => exact (hv rfl).elim
    | cons hadj tail =>
      rename_i u
      have hlt : (underlying F).dist r u < (underlying F).dist r v := by
        rw [SimpleGraph.dist_comm (G := underlying F) (u := r) (v := u), SimpleGraph.dist_comm (G := underlying F) (u := r) (v := v), ← hp]
        exact Nat.lt_succ_of_le (SimpleGraph.dist_le tail)
      rcases (SimpleGraph.fromRel_adj _ _ _).mp hadj with ⟨_, hvu | huv⟩
      · exact (Nat.lt_asymm hlt (h.2.2.2 v u hvu)).elim
      · exact ⟨u, huv⟩
  obtain ⟨a, ha⟩ := hex
  refine ⟨a, ha, fun b hb => ?_⟩
  have sameFirst (u : Fin n) (hu : (u, v) ∈ F) :
      ∃ q : (underlying F).Path v r, q.val.getVert 1 = u := by
    have hadj : (underlying F).Adj v u :=
      (SimpleGraph.fromRel_adj _ _ _).mpr ⟨(h.1 _ hu).symm, Or.inr hu⟩
    have hlt := h.2.2.2 u v hu
    have hd := h.2.1.dist_eq_dist_add_one_of_adj_of_reachable r hadj (h.2.2.1 v).symm
    have heq : (underlying F).dist v r = (underlying F).dist u r + 1 := by
      rw [SimpleGraph.dist_comm (G := underlying F) (u := v) (v := r), SimpleGraph.dist_comm (G := underlying F) (u := u) (v := r)]
      omega
    obtain ⟨q, hq⟩ := (h.2.2.1 u).exists_walk_length_eq_dist
    have hlen : (q.cons hadj).length = (underlying F).dist v r := by
      simp [heq, hq]
    exact ⟨⟨q.cons hadj, (q.cons hadj).isPath_of_length_eq_dist hlen⟩, by simp⟩
  obtain ⟨qa, hqa⟩ := sameFirst a ha
  obtain ⟨qb, hqb⟩ := sameFirst b hb
  rw [← hqb, ← hqa, (h.2.1.subsingleton_path v r).allEq qb qa]

private noncomputable def parentChoices {n : ℕ} {E : Fin (n+1) → Fin (n+1) → Prop}
    (T : InArborescence E 0) (i : Fin n) : {u : Fin (n+1) // E i.succ u} :=
  let h := parent_unique T.property.1 (Fin.succ_ne_zero i)
  ⟨h.choose, T.property.2 _ h.choose_spec.1⟩

private theorem parentChoices_mem {n : ℕ} {E : Fin (n+1) → Fin (n+1) → Prop}
    (T : InArborescence E 0) (i : Fin n) : ((parentChoices T i).val, i.succ) ∈ T.val :=
  (parent_unique T.property.1 (Fin.succ_ne_zero i)).choose_spec.1

private theorem parentChoices_injective {n : ℕ} {E : Fin (n+1) → Fin (n+1) → Prop} :
    Function.Injective (@parentChoices n E) := by
  intro T S he
  apply Subtype.ext
  ext edge
  obtain ⟨u, v⟩ := edge
  suffices sub : ∀ (A B : InArborescence E 0), parentChoices A = parentChoices B →
      (u, v) ∈ A.val → (u, v) ∈ B.val from
    ⟨sub T S he, sub S T he.symm⟩
  intro A B hAB huv
  have hv : v ≠ 0 := by
    intro hv
    subst v
    have h := A.property.1.2.2.2 _ _ huv
    simp at h
  obtain ⟨i, rfl⟩ := Fin.exists_succ_eq_of_ne_zero hv
  have hmem := parentChoices_mem A i
  have hu := (parent_unique A.property.1 (Fin.succ_ne_zero i)).unique huv hmem
  rw [hu, congrFun hAB i]
  exact parentChoices_mem B i

private theorem count_le_degree_product {n : ℕ} {E : Fin (n+1) → Fin (n+1) → Prop}
    [DecidableRel E] :
    Fintype.card (InArborescence E 0) ≤ ∏ i : Fin n, outDegree E i.succ := by
  have h := Fintype.card_le_of_injective (@parentChoices n E) parentChoices_injective
  rw [Fintype.card_pi] at h
  simpa only [Fintype.card_subtype, outDegree, outNeighbors] using h

private theorem neighbor_count_circulant :
    ∀ i : Fin 24, (Finset.univ.filter ((circulant 24).Adj i)).card = 6 := by
  decide +kernel

private theorem circulant_outDegree (O : EulerianOrientation (circulant 24)) (i : Fin 24) :
    outDegree (fun j k => O.arc j k = true) i = 3 := by
  let out := outNeighbors (fun j k => O.arc j k = true) i
  let inc := outNeighbors (fun j k => O.arc k j = true) i
  have hd : Disjoint out inc := by
    rw [Finset.disjoint_left]
    intro j h₁ h₂
    exact O.orients.2 i j (Finset.mem_filter.mp h₁).2 (Finset.mem_filter.mp h₂).2
  have hu : out ∪ inc = Finset.univ.filter ((circulant 24).Adj i) := by
    ext j
    simpa [out, inc, outNeighbors] using (O.orients.1 i j).symm
  have hc := Finset.card_union_of_disjoint hd
  rw [hu, neighbor_count_circulant] at hc
  have hb : out.card = inc.card := O.balanced i
  change out.card = 3
  omega

private theorem circulant_upper (O : EulerianOrientation (circulant 24)) : count 0 O ≤ 3 ^ 23 := by
  have h := @count_le_degree_product 23 (fun i j => O.arc i j = true) _
  simpa [circulant_outDegree, count] using h

/-- One column per positive generator arc, with the root row removed. -/
def incidence : Matrix (Fin 23) (Fin 24 × Fin 3) ℤ :=
  fun i e =>
    (if i.succ = e.1 then 1 else 0) -
    (if i.succ.val = (e.1.val + (e.2.val + 1)) % 24 then 1 else 0)

section
-- Use the explicit finite decision procedure for this integer certificate.
local instance : Decidable (incidence * incidenceᵀ = circulantCofactor) :=
  @Fintype.decidablePiFintype (Fin 23) (fun _ => Fin 23 → ℤ)
    (fun _ => @Fintype.decidablePiFintype (Fin 23) (fun _ => ℤ) (fun _ => Int.decEq) (Fin.fintype _))
    (Fin.fintype _) _ _

private theorem incidence_gram : incidence * incidenceᵀ = circulantCofactor := by
  decide +kernel

end

private theorem circulantCofactor_psd :
    ((circulantCofactor).map (Int.castRingHom ℂ)).PosSemidef := by
  let B := incidence.map (Int.castRingHom ℂ)
  have hT : (incidenceᵀ).map (Int.castRingHom ℂ) = Bᴴ := by
    ext i j
    simp [B, Matrix.conjTranspose_apply, Matrix.transpose_apply]
  rw [← incidence_gram, Matrix.map_mul (f := Int.castRingHom ℂ), hT]
  exact Matrix.posSemidef_self_mul_conjTranspose B

private theorem symmetric_part (O : EulerianOrientation (circulant 24)) :
    let A := (grounded (fun i j => O.arc i j = true)).map (Int.castRingHom ℂ)
    A + Aᴴ = circulantCofactor.map (Int.castRingHom ℂ) := by
  intro A
  ext i j
  simp only [A, Matrix.add_apply, Matrix.map_apply, Matrix.conjTranspose_apply]
  by_cases h : i = j
  · subst j
    norm_num [grounded, circulant_outDegree, circulantCofactor]
  · have h' : j ≠ i := Ne.symm h
    simp only [grounded, circulantCofactor, h, h', ite_false]
    have he := O.orients.1 i.succ j.succ
    have hx := O.orients.2 i.succ j.succ
    by_cases h₁ : O.arc i.succ j.succ = true
    · simp [h₁, hx h₁, he.mpr (Or.inl h₁)]
    · by_cases h₂ : O.arc j.succ i.succ = true
      · simp [h₁, h₂, he.mpr (Or.inr h₂)]
      · have hn : ¬ (circulant 24).Adj i.succ j.succ := fun hAdj => (he.mp hAdj).elim h₁ h₂
        simp [h₁, h₂, hn]

private theorem circulant_lower (O : EulerianOrientation (circulant 24)) :
    5284358088818688 ≤ 2 ^ 23 * count 0 O := by
  let M := grounded (fun i j => O.arc i j = true)
  let A := M.map (Int.castRingHom ℂ)
  have hs : (A + Aᴴ - circulantCofactor.map (Int.castRingHom ℂ)).PosSemidef := by
    rw [show A + Aᴴ = _ from symmetric_part O, sub_self]
    exact Matrix.PosSemidef.zero
  have h := ostrowski_taussky circulantCofactor_psd hs
  have hH : (circulantCofactor.map (Int.castRingHom ℂ)).det = (5284358088818688 : ℂ) := by
    calc
      _ = (Int.castRingHom ℂ) circulantCofactor.det :=
        ((Int.castRingHom ℂ).map_det _).symm
      _ = _ := by rw [circulant_det]; norm_num
  have hA : A.det = (count 0 O : ℂ) := by
    calc
      _ = (Int.castRingHom ℂ) M.det := ((Int.castRingHom ℂ).map_det _).symm
      _ = _ := by rw [show M.det = _ from orientation_det O]; simp
  have hddec : Classical.decEq (Fin 23) = instDecidableEqFin 23 := Subsingleton.elim _ _
  rw [hddec, hH, hA, Fintype.card_fin, Complex.norm_natCast] at h
  norm_num at h
  exact_mod_cast h

private theorem witness_strict_gap (c d : EulerianOrientation (circulant 24)) :
    count 0 low * count 0 c < count 0 high * count 0 d := by
  rw [low_count, high_count]
  have hu := circulant_upper c
  have hl := circulant_lower d
  norm_num at hu hl
  omega

private theorem refutation : Not claim := by
  intro h
  obtain ⟨c, d, hc⟩ := h 24 (by decide) triangularRing triangularRing_connected
    triangularRing_even high low
  exact (Nat.not_le_of_lt (witness_strict_gap c d)) hc

instance {n : ℕ} (G : SimpleGraph (Fin n)) : Finite (EulerianOrientation G) :=
  Finite.of_injective EulerianOrientation.arc (by
    rintro ⟨a, ha, ba⟩ ⟨b, hb, bb⟩ h
    cases h
    rfl)

noncomputable instance {n : ℕ} (G : SimpleGraph (Fin n)) : Fintype (EulerianOrientation G) :=
  Fintype.ofFinite _

private def values {α : Type*} [Fintype α] (f : α → ℕ) : Finset ℕ :=
  Finset.univ.image f

private theorem values_nonempty {α : Type*} [Fintype α] [Nonempty α] (f : α → ℕ) :
    (values f).Nonempty :=
  Finset.univ_nonempty.image _

/-- Largest count divided by smallest count in a finite inhabited family. -/
noncomputable def extremaRatio {α : Type*} [Fintype α] [Nonempty α] (f : α → ℕ) : ℚ :=
  ((values f).max' (values_nonempty f) : ℚ) / ((values f).min' (values_nonempty f) : ℚ)

private theorem ratio_bounds {γ : Type*} [Fintype γ] [Nonempty γ] (q : γ → ℕ) (hp : ∀ a, 0 < q a) :
    (∀ a b : γ, (q a : ℚ) / (q b : ℚ) ≤ extremaRatio q) ∧
    ∃ a b : γ, (q a : ℚ) / (q b : ℚ) = extremaRatio q := by
  let s := values q
  have hs := values_nonempty q
  obtain ⟨a, _, ha⟩ := Finset.mem_image.mp (Finset.max'_mem s hs)
  obtain ⟨b, _, hb⟩ := Finset.mem_image.mp (Finset.min'_mem s hs)
  have hr : (q a : ℚ) / (q b : ℚ) = extremaRatio q := by
    simp only [extremaRatio, ha, hb, s]
  refine ⟨?_, a, b, hr⟩
  intro x y
  rw [← hr, div_le_div_iff₀ (by exact_mod_cast hp y) (by exact_mod_cast hp b)]
  have hx : q x ≤ q a := by
    rw [ha]
    exact s.le_max' (q x) (Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩)
  have hy : q b ≤ q y := by
    rw [hb]
    exact s.min'_le (q y) (Finset.mem_image.mpr ⟨y, Finset.mem_univ _, rfl⟩)
  exact_mod_cast (show q x * q b ≤ q a * q y from Nat.mul_le_mul hx hy)

/-- With positive counts, comparison by all pairs is equivalent to comparison of the
greatest-to-least ratios. The right pair can always be chosen at the extrema. -/
private theorem cross_iff_extrema {α β : Type*} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]
    (f : α → ℕ) (g : β → ℕ) (hf : ∀ a, 0 < f a) (hg : ∀ c, 0 < g c) :
    (∀ a b, ∃ c d, f a * g d ≤ f b * g c) ↔ extremaRatio f ≤ extremaRatio g := by
  obtain ⟨bf, a, b, hab⟩ := ratio_bounds f hf
  obtain ⟨bg, c, d, hcd⟩ := ratio_bounds g hg
  constructor
  · intro h
    obtain ⟨u, v, huv⟩ := h a b
    have hdiv : (f a : ℚ) / (f b : ℚ) ≤ (g u : ℚ) / (g v : ℚ) :=
      (div_le_div_iff₀ (by exact_mod_cast hf b) (by exact_mod_cast hg v)).2
        (by exact_mod_cast (show f a * g v ≤ g u * f b by simpa [mul_comm] using huv))
    rw [← hab]
    exact hdiv.trans (bg u v)
  · intro h x y
    refine ⟨c, d, ?_⟩
    have hdiv := (bf x y).trans (h.trans hcd.ge)
    have hm := (div_le_div_iff₀ (by exact_mod_cast hf y) (by exact_mod_cast hg d)).1 hdiv
    exact_mod_cast (show (f x : ℚ) * (g d : ℚ) ≤ (f y : ℚ) * (g c : ℚ) by
      simpa [mul_comm] using hm)

private theorem degree_twice_out {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (O : EulerianOrientation G) (i : Fin n) :
    G.degree i = 2 * outDegree (fun j k => O.arc j k = true) i := by
  let out := outNeighbors (fun j k => O.arc j k = true) i
  let inc := outNeighbors (fun j k => O.arc k j = true) i
  have hd : Disjoint out inc := by
    rw [Finset.disjoint_left]
    intro j h₁ h₂
    exact O.orients.2 i j (Finset.mem_filter.mp h₁).2 (Finset.mem_filter.mp h₂).2
  have hu : out ∪ inc = G.neighborFinset i := by
    ext j
    simpa [out, inc, outNeighbors] using (O.orients.1 i j).symm
  have hc := Finset.card_union_of_disjoint hd
  rw [hu, SimpleGraph.card_neighborFinset_eq_degree] at hc
  have hb : out.card = inc.card := O.balanced i
  change G.degree i = 2 * out.card
  omega

private theorem symmetric_grounded {n : ℕ} {G : SimpleGraph (Fin (n+1))}
    [DecidableRel G.Adj] (O : EulerianOrientation G) :
    let A := (grounded (fun i j => O.arc i j = true)).map (Int.castRingHom ℚ)
    A + Aᵀ = (G.lapMatrix ℚ).submatrix Fin.succ Fin.succ := by
  intro A
  ext i j
  simp only [A, Matrix.add_apply, Matrix.map_apply, Matrix.transpose_apply,
    Matrix.submatrix_apply, SimpleGraph.lapMatrix, Matrix.sub_apply,
    SimpleGraph.degMatrix, SimpleGraph.adjMatrix_apply, Matrix.diagonal_apply,
    Fin.succ_inj]
  by_cases h : i = j
  · subst j
    simp [grounded]
    rw [degree_twice_out O i.succ, Nat.cast_mul]
    norm_num
    ring
  · have h' : j ≠ i := Ne.symm h
    simp only [grounded, h, h', ite_false]
    have he := O.orients.1 i.succ j.succ
    have hx := O.orients.2 i.succ j.succ
    by_cases h₁ : O.arc i.succ j.succ = true
    · simp [h₁, hx h₁, he.mpr (Or.inl h₁)]
    · by_cases h₂ : O.arc j.succ i.succ = true
      · simp [h₁, h₂, he.mpr (Or.inr h₂)]
      · have hn : ¬ G.Adj i.succ j.succ := fun hAdj => (he.mp hAdj).elim h₁ h₂
        simp [h₁, h₂, hn]

/-- A balanced orientation of a connected graph has a positive rooted count. -/
private theorem count_pos {n : ℕ} {G : SimpleGraph (Fin (n+1))} (hG : G.Connected)
    (O : EulerianOrientation G) : 0 < count 0 O := by
  let : DecidableRel G.Adj := Classical.decRel _
  let A := (grounded (fun i j => O.arc i j = true)).map (Int.castRingHom ℚ)
  by_contra! hn
  have hz : count 0 O = 0 := by omega
  have hd : A.det = 0 := by
    change ((Int.castRingHom ℚ).mapMatrix _).det = _
    rw [← RingHom.map_det, orientation_det O, hz]
    simp
  obtain ⟨x, hx, hAx⟩ := (Matrix.exists_mulVec_eq_zero_iff (M := A)).mpr hd
  let y : Fin (n+1) → ℚ := Fin.cons 0 x
  have henergy : (G.lapMatrix ℚ).toLinearMap₂' ℚ y y = 0 := by
    rw [Matrix.toLinearMap₂'_apply']
    change (∑ i : Fin (n+1), y i * ∑ j : Fin (n+1), G.lapMatrix ℚ i j * y j) = _
    rw [Fin.sum_univ_succ]
    simp only [y, Fin.cons_zero, Fin.cons_succ, zero_mul, zero_add]
    simp_rw [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, mul_zero, zero_add]
    change x ⬝ᵥ (((G.lapMatrix ℚ).submatrix Fin.succ Fin.succ) *ᵥ x) = 0
    rw [← symmetric_grounded O, Matrix.add_mulVec, dotProduct_add,
      Matrix.dotProduct_transpose_mulVec, hAx]
    simp
  have hconst := (SimpleGraph.lapMatrix_toLinearMap₂'_apply'_eq_zero_iff_forall_reachable ℚ G y).mp henergy
  apply hx
  funext i
  exact hconst i.succ 0 (hG i.succ 0)

private def step {n : ℕ} (hn : 7 ≤ n) (k : Fin 3) : Fin n :=
  ⟨k.val + 1, by omega⟩

private theorem step_iff {n : ℕ} (hn : 7 ≤ n) [NeZero n] (i j : Fin n) :
    PositiveStep i j ↔ ∃ k : Fin 3, j = i + step hn k := by
  constructor
  · rintro (h | h | h)
    · exact ⟨0, Fin.ext h⟩
    · exact ⟨1, Fin.ext h⟩
    · exact ⟨2, Fin.ext h⟩
  · rintro ⟨k, rfl⟩
    change (i.val + (k.val + 1)) % n = (i.val + 1) % n ∨
      (i.val + (k.val + 1)) % n = (i.val + 2) % n ∨
      (i.val + (k.val + 1)) % n = (i.val + 3) % n
    fin_cases k <;> simp

private theorem no_reversed_step {n : ℕ} (hn : 7 ≤ n) [NeZero n] (i j : Fin n) :
    PositiveStep i j → ¬ PositiveStep j i := by
  intro h₁ h₂
  obtain ⟨a, ha⟩ := (step_iff hn i j).mp h₁
  obtain ⟨b, hb⟩ := (step_iff hn j i).mp h₂
  rw [ha, add_assoc] at hb
  have hsum : (0 : Fin n) = step hn a + step hn b :=
    add_left_cancel ((add_zero i).trans hb)
  have hv := congrArg Fin.val hsum
  change 0 = (a.val + 1 + (b.val + 1)) % n at hv
  rw [Nat.mod_eq_of_lt (by omega)] at hv
  omega

/-- The orientation taking each of the three positive steps is balanced. -/
def positiveOrientation {n : ℕ} (hn : 7 ≤ n) : EulerianOrientation (circulant n) := by
  letI : NeZero n := ⟨by omega⟩
  let arc (i j : Fin n) := decide (PositiveStep i j)
  refine ⟨arc, ?_, ?_⟩
  · have h (i j : Fin n) : arc i j = true ↔ PositiveStep i j := by simp [arc]
    constructor
    · intro i j
      simp only [h, circulant, SimpleGraph.fromRel_adj]
      refine ⟨And.right, fun hij => ⟨?_, hij⟩⟩
      rintro rfl
      have hs : PositiveStep i i := hij.elim id id
      exact no_reversed_step hn i i hs hs
    · intro i j
      simpa only [h] using no_reversed_step hn i j
  · intro i
    let e (j : Fin n) : Fin n := i + i - j
    have invol (j : Fin n) : e (e j) = j := by dsimp [e]; abel
    have rel (j : Fin n) : PositiveStep i j ↔ PositiveStep (e j) i := by
      rw [step_iff hn i j, step_iff hn (e j) i]
      constructor
      · rintro ⟨k, rfl⟩
        exact ⟨k, by dsimp [e]; abel⟩
      · rintro ⟨k, hk⟩
        refine ⟨k, ?_⟩
        have heq : e j = i - step hn k := eq_sub_of_add_eq hk.symm
        have hj := congrArg e heq
        rw [invol] at hj
        exact hj.trans (by dsimp [e]; abel)
    apply Finset.card_nbij' e e
    · intro j hj
      simp only [outNeighbors, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, arc,
        decide_eq_true_eq] at hj ⊢
      exact (rel j).mp hj
    · intro j hj
      simp only [outNeighbors, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, arc,
        decide_eq_true_eq] at hj ⊢
      apply (rel _).mpr
      rwa [invol]
    · intro j _
      exact invol j
    · intro j _
      exact invol j

private theorem circulant_connected {n : ℕ} (hn : 7 ≤ n) : (circulant n).Connected := by
  let root : Fin n := ⟨0, by omega⟩
  have reach (k : ℕ) : ∀ i : Fin n, i.val = k → (circulant n).Reachable i root := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro i hi
      by_cases hz : i.val = 0
      · have he : i = root := Fin.ext hz
        subst i
        exact .refl _
      · let j : Fin n := ⟨i.val - 1, by have := i.isLt; omega⟩
        have hnbr : (circulant n).Adj i j := by
          apply (SimpleGraph.fromRel_adj _ _ _).mpr
          refine ⟨fun he => ?_, Or.inr (Or.inl ?_)⟩
          · have := congrArg Fin.val he
            change i.val = i.val - 1 at this
            omega
          · have hsum : j.val + 1 = i.val := by dsimp [j]; omega
            rw [hsum, Nat.mod_eq_of_lt i.isLt]
        exact hnbr.reachable.trans (ih j.val (by dsimp [j]; omega) j rfl)
  exact @SimpleGraph.Connected.mk _ _ (fun i j => (reach _ i rfl).trans (reach _ j rfl).symm) ⟨root⟩

instance {n : ℕ} [hn : Fact (7 ≤ n)] :
    Nonempty (EulerianOrientation (circulant n)) :=
  ⟨positiveOrientation hn.out⟩

/-- The extrema comparison at every eligible order. An orientation family is
required to be inhabited when taking its minimum and maximum. -/
def extremaClaim : Prop :=
  ∀ (n : ℕ) (hn : 7 ≤ n) (G : SimpleGraph (Fin n)),
    G.Connected → (∀ i, Even (Nat.card {j // G.Adj i j})) →
    ∀ hG : Nonempty (EulerianOrientation G),
      letI : Nonempty (EulerianOrientation G) := hG
      letI : Fact (7 ≤ n) := ⟨hn⟩
      extremaRatio (count (⟨0, by omega⟩ : Fin n) (G := G)) ≤
        extremaRatio (count (⟨0, by omega⟩ : Fin n) (G := circulant n))

private theorem root_count_pos {n : ℕ} (hn : 7 ≤ n) {G : SimpleGraph (Fin n)}
    (hG : G.Connected) (O : EulerianOrientation G) :
    0 < count (⟨0, by omega⟩ : Fin n) O := by
  cases n with
  | zero => omega
  | succ n => exact count_pos hG O

private theorem claim_iff_extrema : claim ↔ extremaClaim := by
  constructor
  · intro h n hn G hconn heven hG
    let : Nonempty (EulerianOrientation G) := hG
    let : Fact (7 ≤ n) := ⟨hn⟩
    exact (cross_iff_extrema _ _ (root_count_pos hn hconn)
      (root_count_pos hn (circulant_connected hn))).mp (h n hn G hconn heven)
  · intro h n hn G hconn heven a b
    let : Nonempty (EulerianOrientation G) := ⟨a⟩
    let : Fact (7 ≤ n) := ⟨hn⟩
    exact (cross_iff_extrema _ _ (root_count_pos hn hconn)
      (root_count_pos hn (circulant_connected hn))).mpr (h n hn G hconn heven ⟨a⟩) a b

theorem result : ¬ extremaClaim :=
  fun h => refutation (claim_iff_extrema.mpr h)

end D5.S3.Combinatorics.Graph.Eulerian.CirculantArborescenceRatioRefutation
