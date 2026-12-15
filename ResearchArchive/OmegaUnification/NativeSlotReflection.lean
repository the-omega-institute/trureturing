import NativeSlotTripleBase
namespace NativeSlotReflection
open Real NativeSlotIsolatedHit NativeSlotTripleBase
noncomputable section

theorem quotient (a b c : ℕ) (p : IsPrimePow a) (q : IsPrimePow b) (r : IsPrimePow c)
    (s : a.minFac = b.minFac) (t : c.minFac = b.minFac) (bc : b < c) :
    ∃ d : ℕ, b*d = a*c ∧ IsPrimePow d := by
  have ha := p.minFac_pow_factorization_eq
  have hb := q.minFac_pow_factorization_eq
  have hc := r.minFac_pow_factorization_eq
  rw [s] at ha
  rw [t] at hc
  have le : b.factorization b.minFac ≤ c.factorization b.minFac := by
    by_contra! h
    have e := Nat.pow_le_pow_right (Nat.minFac_pos b) h.le
    rw [hc,hb] at e
    omega
  have dv : b ∣ c := by
    have g := pow_dvd_pow b.minFac le
    rw [hb,hc] at g
    exact g
  obtain ⟨d,hd⟩ := dvd_mul_of_dvd_right dv a
  refine ⟨d,hd.symm,?_⟩
  have ac : IsPrimePow (a*c) := by
    refine ⟨b.minFac, a.factorization b.minFac + c.factorization b.minFac, (Nat.minFac_prime q.ne_one).prime, ?_, ?_⟩
    · exact Nat.add_pos_left (show 0 < a.factorization b.minFac by
        by_contra! h
        rw [show a.factorization b.minFac = 0 by omega,pow_zero] at ha
        exact p.ne_one ha.symm) (c.factorization b.minFac)
    · rw [pow_add,ha,hc]
  apply ac.dvd (by rw [hd]; exact dvd_mul_left _ _)
  intro e
  rw [e,mul_one] at hd
  have l := Nat.le_mul_of_pos_left c (Nat.pos_of_ne_zero p.ne_zero)
  omega

theorem reflect (y h : ℝ) (pos : 0 < h) (i j k : Fin 18) (ij : i < j) (jk : j < k)
    (u : Hit y h i) (v : Hit y h j) (w : Hit y h k) :
    Hit y h ⟨i.val+k.val-j.val,by omega⟩ := by
  obtain ⟨a,ha,p⟩ := u
  obtain ⟨b,hb,q⟩ := v
  obtain ⟨c,hc,r⟩ := w
  obtain ⟨s,t⟩ := triple y h i j k ij jk a b c ha hb hc p q r
  have lt : (j.val:ℝ) < k.val := by exact_mod_cast (show j.val < k.val from jk)
  have bc : (b:ℝ) < c := by rw [← hb,← hc,exp_lt_exp]; nlinarith
  obtain ⟨d,hd,pp⟩ := quotient a b c p q r s t (by exact_mod_cast bc)
  refine ⟨d,?_,pp⟩
  apply mul_left_cancel₀ (exp_pos (y+j.val*h)).ne'
  have e : (b:ℝ)*d = (a:ℝ)*c := by exact_mod_cast hd
  rw [← exp_add,hb,e,← ha,← hc,← exp_add]
  dsimp
  rw [Nat.cast_sub (by omega : j.val ≤ i.val+k.val),Nat.cast_add]
  congr 1
  ring

theorem equalGaps (y h : ℝ) (pos : 0 < h) (i j k : Fin 18) (ij : i < j) (jk : j < k)
    (u : Hit y h i) (v : Hit y h j) (w : Hit y h k)
    (only : ∀ m, i < m → m < k → Hit y h m → m = j) :
    j.val-i.val = k.val-j.val := by
  have a := only _ (by change i.val < i.val+k.val-j.val; omega) (by change i.val+k.val-j.val < k.val; omega) (reflect y h pos i j k ij jk u v w)
  have e : i.val+k.val-j.val = j.val := congrArg Fin.val a
  omega

#print axioms reflect
#print axioms equalGaps
end
end NativeSlotReflection
