/- GID: D5/S3/Geometry/AngularReadouts/ReverseRayBox
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/ReverseRayBox
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Reverse traversal of primitive ray addresses with a mass cutoff computes the exact bounded reader sum at every depth. -/
import D5.S3.Geometry.AngularReadouts.ProjectiveRayTerminal

namespace D5.S3.Geometry.AngularReadouts.ReverseRayBox
open BlueprintRayAddress CanonicalRayTerminal ProjectiveRayTerminal
set_option autoImplicit false

private theorem lift_content_dvd (d : Fin 4) (p : Ray) (hp : positive p) (unit : content p=1) :
    content (lift d p) ∣ (if d=0 then 2 else 1) := by
  let q := lift d p
  have hk : 0<content q := Nat.gcd_pos_of_pos_left _ (lift_positive d p hp).1
  have eq := peel_lift d p hp
  change peel q = _ at eq
  rw [← recover q,peel_scale _ _ hk] at eq
  cases h : peel (primitive q) with
  | none => simp [h] at eq
  | some pair =>
    obtain ⟨e,r⟩ := pair
    have scaleEq : scale (content q) r = scale (if d=0 then 2 else 1) p :=
      congrArg Prod.snd (Option.some.inj (by simpa only [h,Option.map_some] using eq))
    exact ⟨content r,by simpa only [content_scale,unit,mul_one] using (congrArg content scaleEq).symm⟩

/-- For a primitive input, only the central lift can gain a common factor.
    In that case the only possible factor is two. -/
def step (d : Fin 4) (p : Ray) : Ray :=
  let q := lift d p
  if d=0 ∧ 2∣q.1 ∧ 2∣q.2.1 ∧ 2∣q.2.2 then (q.1/2,q.2.1/2,q.2.2/2) else q

theorem step_eq (d : Fin 4) (p : Ray) (hp : positive p) (unit : content p=1) :
    step d p=primitive (lift d p) := by
  let q := lift d p
  have dvd := lift_content_dvd d p hp unit
  change content q ∣ _ at dvd
  have hk : 0<content q := Nat.gcd_pos_of_pos_left _ (lift_positive d p hp).1
  have even : 2∣content q ↔ 2∣q.1 ∧ 2∣q.2.1 ∧ 2∣q.2.2 := by simp [content,Nat.dvd_gcd_iff]
  change (if d=0 ∧ _ then _ else q) = primitive q
  by_cases center : d=0
  · simp only [center,ite_true] at dvd
    have bound := Nat.le_of_dvd (by decide : 0<2) dvd
    by_cases two : 2∣content q
    · have k : content q=2 := by omega
      rw [ite_eq_left ⟨center,even.mp two⟩]; unfold primitive; rw [k]
    · have k : content q=1 := by omega
      rw [ite_eq_right (fun h => two (even.mpr h.2))]
      simp [primitive,k]
  · have k : content q=1 := Nat.dvd_one.mp (by simpa [center] using dvd)
    rw [ite_eq_right (fun h => center h.1)]
    simp [primitive,k]

/-- Prepending one digit never decreases the sum of primitive coordinates. -/
theorem mass_step (d : Fin 4) (p : Ray) : mass p≤mass (step d p) := by
  obtain ⟨x,y,z⟩ := p
  fin_cases d <;> simp [step,lift,mass] <;> try omega
  split_ifs with even <;> dsimp only
  · obtain ⟨_,_,_⟩ := even
    omega
  · omega

def ray (w : Word) : Ray := primitive (encode w)

theorem ray_cons (d : Fin 4) (w : Word) : ray (d::w)=step d (ray w) := by
  have pos := encode_positive w
  unfold ray
  rw [step_eq _ _ (primitive_positive _ pos) (primitive_content _ pos)]
  change primitive (lift d (encode w))=primitive (lift d (primitive (encode w)))
  have hk : 0<content (encode w) := Nat.gcd_pos_of_pos_left _ pos.1
  conv_lhs => rw [← recover (encode w),lift_scale,primitive_scale _ hk]

theorem suffix_mass (u w : Word) : mass (ray w)≤mass (ray (u++w)) := by
  induction u with
  | nil => rfl
  | cons d u ih => exact ih.trans (by simpa only [List.cons_append,ray_cons] using mass_step d (ray (u++w)))

private theorem box_mass {p : Ray} {b : ℕ} (h : p≤((b,b,b) : Ray)) : mass p≤3*b := by
  obtain ⟨hx,hy,hz⟩ := h
  change p.1≤b at hx
  change p.2.1≤b at hy
  change p.2.2≤b at hz
  unfold mass
  omega

/-- Generate prefixes from right to left. Check individual coordinates at
    leaves and discard whole subtrees only when their mass exceeds 3B. -/
def traverse {M : Type*} [AddCommMonoid M] (b : ℕ) (weight : Word → Ray → M) :
    ℕ → Word → Ray → M
  | 0, w, p => if p≤((b,b,b) : Ray) then weight w p else 0
  | n+1, w, p => if 3*b<mass p then 0 else ∑ d : Fin 4, traverse b weight n (d::w) (step d p)

theorem traverse_eq {M : Type*} [AddCommMonoid M] (b : ℕ) (weight : Word → Ray → M)
    (n : ℕ) (w : Word) :
    traverse b weight n w (ray w) =
      ∑ a : Fin n → Fin 4, let v := List.ofFn a ++ w
        if ray v≤((b,b,b) : Ray) then weight v (ray v) else 0 := by
  induction n generalizing w with
  | zero => simp [traverse]
  | succ n ih =>
    rw [traverse]
    split_ifs with pruned
    · symm
      apply Finset.sum_eq_zero
      intro a _
      exact ite_eq_right (fun h => pruned.not_ge ((suffix_mass (List.ofFn a) w).trans (box_mass h)))
    · simp_rw [← ray_cons,ih]
      let F := fun a : Fin (n+1) → Fin 4 =>
        let v := List.ofFn a ++ w
        if ray v≤((b,b,b) : Ray) then weight v (ray v) else 0
      change _ = ∑ a, F a
      rw [← (Fin.snocEquiv (fun _ : Fin (n+1) => Fin 4)).sum_comp F,Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro d _
      apply Finset.sum_congr rfl
      intro a _
      have splitWord : List.ofFn (Fin.snoc a d) = List.ofFn a ++ [d] := by
        rw [List.ofFn_succ_last]; simp
      change _ = (if ray (List.ofFn (Fin.snoc a d) ++ w) ≤ _ then
        weight (List.ofFn (Fin.snoc a d) ++ w) (ray (List.ofFn (Fin.snoc a d) ++ w)) else 0)
      rw [splitWord,List.append_assoc,List.singleton_append]

/-- The traversal has the same multiplicities as reading all coordinate
    triples in the box, including rejected reads and the empty word. -/
theorem reader_sum {M : Type*} [AddCommMonoid M] (b n : ℕ) (weight : Word → Ray → M) :
    traverse b weight n [] (1,1,1) =
      ∑ p ∈ Finset.Iic ((b,b,b) : Ray), ((primitiveRead n p).map (fun w => weight w p)).getD 0 := by
  change traverse b weight n [] (ray []) = _
  rw [traverse_eq]
  simp only [List.append_nil]
  trans ∑ p ∈ Finset.Iic ((b,b,b) : Ray), ((primitiveRead n p).map (fun w => weight w (ray w))).getD 0
  · exact (primitive_box_bounded b n (fun w => weight w (ray w))).symm
  apply Finset.sum_congr rfl
  intro p _
  cases h : primitiveRead n p with
  | none => rfl
  | some w => simp only [Option.map_some,Option.getD_some]; rw [((primitive_iff ..).mp h).2]; rfl

end D5.S3.Geometry.AngularReadouts.ReverseRayBox
