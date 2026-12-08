/- GID: D5/S3/Geometry/AngularReadouts/UnaryBoxMinimum
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/UnaryBoxMinimum
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: One finite coordinate scan recovers the least accepting box for every smaller threshold with a polynomial bound on packed window and pin scans. -/
import D5.S3.Geometry.AngularReadouts.BoundedSlotDepth

namespace D5.S3.Geometry.AngularReadouts.UnaryBoxMinimum
open BlueprintRayAddress IntervalTape SparseSlotOrientations SparsePinnedRay
open BinaryDepthReader BinaryDepthWindows
set_option autoImplicit false
variable {n : ℕ}

private abbrev cube (B : ℕ) := Finset.Iic ((B,B,B) : Ray)

theorem triples (B : ℕ) : (cube B).card=(B+1)^3 := by
  have product : cube B=Finset.Iic B ×ˢ (Finset.Iic B ×ˢ Finset.Iic B) := by
    ext p
    simp [cube,Prod.le_def]
  rw [product]
  simp [pow_succ,Nat.mul_assoc]

private theorem nonempty (B : ℕ) : (cube B).Nonempty :=
  ⟨(B,B,B),Finset.mem_Iic.mpr le_rfl⟩

/-- Each successful verification contributes its own smallest coordinate
    cap. A rejected triple contributes the sentinel B+1. -/
def minimum (B : ℕ) (ps : Pins n) (ws : List Window) (c : Fin 3) : ℕ :=
  (cube B).inf' (nonempty B) fun p =>
    if verify ps ws c p then max p.1 (max p.2.1 p.2.2) else B+1

theorem threshold (b B : ℕ) (hb : b≤B) (ps : Pins n) (ws : List Window) (c : Fin 3) :
    minimum B ps ws c≤b ↔ BoundedSlotDepth.feasible b ps ws c=true := by
  rw [minimum,Finset.inf'_le_iff (nonempty B),BoundedSlotDepth.feasible_iff]
  constructor
  · rintro ⟨p,_,v⟩
    split at v
    · refine ⟨p,?_,by assumption⟩
      change p.1≤b ∧ p.2.1≤b ∧ p.2.2≤b
      simpa only [max_le_iff] using v
    · omega
  · rintro ⟨p,box,ok⟩
    refine ⟨p,Finset.mem_Iic.mpr (box.trans (show ((b,b,b) : Ray)≤(B,B,B) from ⟨hb,hb,hb⟩)),?_⟩
    change p.1≤b ∧ p.2.1≤b ∧ p.2.2≤b at box
    simpa only [ok,ite_true,max_le_iff] using box

theorem sentinel (B : ℕ) (ps : Pins n) (ws : List Window) (c : Fin 3) :
    minimum B ps ws c=B+1 ↔ BoundedSlotDepth.feasible B ps ws c=false := by
  have up : minimum B ps ws c≤B+1 := by
    unfold minimum
    apply (Finset.inf'_le _ (Finset.mem_Iic.mpr (le_refl ((B,B,B) : Ray)))).trans
    split <;> simp
  have iff := threshold B B le_rfl ps ws c
  cases e : BoundedSlotDepth.feasible B ps ws c <;> simp_all <;> omega

/-- Number of packed gate runs passed to the window and pin tests. -/
def records (depth : ℕ) (p : Ray) (c : Fin 3) : ℕ :=
  (((primitiveAt depth p).bind (gateRuns c)).getD []).length

private theorem record_bound (B depth : ℕ) (p : Ray) (box : p∈cube B) (c : Fin 3) :
    records depth p c ≤ 4*((2*(B.size+2)+1)*((B.size+2)+1))+2 := by
  have ⟨hx,hy,hz⟩ := Finset.mem_Iic.mp box
  change p.1≤B at hx
  change p.2.1≤B at hy
  change p.2.2≤B at hz
  have sz : (mass p).size≤B.size+2 := by
    apply Nat.size_le.mpr
    rw [pow_add]
    have h := Nat.lt_size_self B
    unfold mass
    omega
  unfold records
  cases hp : primitiveAt depth p with
  | none => simp
  | some o =>
    cases hg : gateRuns c o with
    | none => simp [hg]
    | some rs =>
      have hr : readAt depth p=some o := by
        unfold primitiveAt at hp
        split at hp
        · contradiction
        · cases h : readAt depth p with
          | none => simp [h] at hp
          | some v =>
            simp only [h] at hp
            change (if ProjectiveRayTerminal.balanced v.ray then some v else none)=some o at hp
            split at hp
            · exact hp
            · contradiction
      simp only [Option.bind_some,hg,Option.getD_some]
      have fuel : BinaryRayTrace.budget p≤(2*(B.size+2)+1)*((B.size+2)+1) :=
        Nat.mul_le_mul (by omega) (by omega)
      exact (gate_bound depth p c o rs hr hg).trans (by omega)

/-- A window scans its packed list at most twice, a pin at most once.
    Sum the full-list charges over all tested triples, including failed reads. -/
theorem query_scans (B : ℕ) (ps : Pins n) (ws : List Window) (c : Fin 3) :
    (∑ p ∈ cube B, (2*ws.length+ps.entries.length)*records (3*n) p c) ≤
      (B+1)^3*((2*ws.length+ps.entries.length)*(4*((2*(B.size+2)+1)*((B.size+2)+1))+2)) := by
  calc
    _ ≤ ∑ _p ∈ cube B, (2*ws.length+ps.entries.length)*(4*((2*(B.size+2)+1)*((B.size+2)+1))+2) :=
      Finset.sum_le_sum (fun p hp => Nat.mul_le_mul_left _ (record_bound B (3*n) p hp c))
    _ = _ := by simp [triples]

end D5.S3.Geometry.AngularReadouts.UnaryBoxMinimum
