/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSynchronousWeights
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSynchronousWeights
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Reading every block at the same bit position evaluates the full rational projection with unrestricted root and independent physical bit weights. The two auxiliary words are uniquely determined. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSynchronousRows

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSynchronousWeights
set_option autoImplicit false

open KleinOctantThirdsLink KleinOctantEndpointLifts KleinOctantSynchronousRows TernarySupportTransfer
variable {m b : ℕ}
abbrev Word (m b : ℕ) := Fin b → Column (Cell m)
def value (d : Fin b → Digit) (s : Word m b) (j : Cell m) : ℚ :=
  (readWord (fun i => s i j):ℚ)/readWord d
def phys (d : Fin b → Digit) (s : Word m b) (i : Fin (m+1)) (j : Fin 107) :=
  value d s (physical i j)
def accepted (S : Finset (Cell m)) := (∀ j, pins j → j ∈ S) ∧ lifted S

private theorem zero_mask {d : Fin b → Digit} (hd : 0<readWord d) (s : Word m b) :
    remaining Finset.univ s=zeroSet (value d s) := by
  have nz : (readWord d:ℚ)≠0 := by exact_mod_cast hd.ne'
  ext j
  simp [remaining,zeroSet,value,div_eq_zero_iff,nz]

private theorem rational_rows {d : Fin b → Digit} (hd : 0<readWord d) (s : Word m b) :
    rowsMatch lines d s (fun _ => 0) ↔ sums 1 (value d s) := by
  have nz : (readWord d:ℚ)≠0 := by exact_mod_cast hd.ne'
  unfold rowsMatch sums
  apply forall_congr'
  intro r
  simp only [value,Fin.val_zero,Nat.zero_add,←add_div,div_eq_one_iff_eq nz]
  norm_cast

/-- Successful full columns correspond exactly to projected physical arrays
with their forced zero and terminal coordinates filled in. -/
theorem column_iff {d : Fin b → Digit} (hd : 0<readWord d) (s : Word m b) :
    (rowsMatch lines d s (fun _ => 0) ∧ accepted (remaining Finset.univ s)) ↔
    projects (phys d s) ∧ value d s=extend 1 (phys d s) := by
  rw [rational_rows hd,zero_mask hd]
  have mem (j : Cell m) : j∈zeroSet (value d s) ↔ value d s j=0 := by simp [zeroSet]
  constructor
  · rintro ⟨eqs,pinsOk,existsLift⟩
    have pin (j) (h : pins j) := (mem j).mp (pinsOk j h)
    have he := unique_extension eqs (pin zeroCell (Or.inl rfl))
    change value d s=extend 1 (phys d s) at he
    refine ⟨KleinOctantSynchronousRows.exact _ |>.2 ?_,he⟩
    rw [←he]
    exact ⟨fun j => div_nonneg (by positivity) (by positivity),eqs,pin,existsLift⟩
  · rintro ⟨hp,he⟩
    obtain ⟨_,eqs,pin,ez⟩ := (KleinOctantSynchronousRows.exact _).1 hp
    rw [←he] at eqs pin ez
    exact ⟨eqs,fun j h => (mem j).mpr (pin j h),ez⟩

/-- Filling in the two auxiliary columns never increases the coefficient
of a physical bit word. -/
theorem faithful {d : Fin b → Digit} (hd : 0<readWord d) {s t : Word m b}
    (hs : value d s=extend 1 (phys d s)) (ht : value d t=extend 1 (phys d t))
    (eq : phys d s=phys d t) : s=t := by
  have same : value d s=value d t := by rw [hs,ht,eq]
  have nz : (readWord d:ℚ)≠0 := by exact_mod_cast hd.ne'
  funext h j
  have e := congrFun same j
  change (_:ℚ)/_= _/_ at e
  have en : readWord (fun i => s i j)=readWord (fun i => t i j) := by
    exact_mod_cast (div_left_inj' nz).mp e
  have bits := word_inj (fun i => s i j) (fun i => t i j) en
  exact congrFun bits h

variable {R : Type*} [CommSemiring R]
def columnWeight (W : Fin b → Fin (m+1) → Fin 107 → Digit → R) (h : Fin b) (x : Column (Cell m)) :=
  ∏ i, ∏ j, W h i j (x (physical i j))

open scoped Classical in
theorem unrestricted {d : Fin b → Digit} (hd : 0<readWord d)
    (W : Fin b → Fin (m+1) → Fin 107 → Digit → R) :
    wires lines d (columnWeight W) (fun S => if accepted S then 1 else 0) (fun _ => 0,Finset.univ) =
    ∑ s : Word m b, if projects (phys d s) ∧ value d s=extend 1 (phys d s)
      then ∏ h, columnWeight W h (s h) else 0 := by
  rw [expansion]
  apply Finset.sum_congr rfl
  intro s _
  have iff := column_iff hd s
  by_cases hz : rowsMatch lines d s (fun _ => 0)
  · by_cases ha : accepted (remaining Finset.univ s)
    · simp only [hz,ite_true,ha,mul_one,iff.mp ⟨hz,ha⟩,and_self]
    · have no := mt iff.mpr (fun h => ha h.2)
      simp only [hz,ite_true,ha,ite_false,mul_zero,no]
  · have no := mt iff.mpr (fun h => hz h.1)
    simp only [hz,ite_false,no]


end D5.S3.Geometry.AngularReadouts.KleinOctantSynchronousWeights
