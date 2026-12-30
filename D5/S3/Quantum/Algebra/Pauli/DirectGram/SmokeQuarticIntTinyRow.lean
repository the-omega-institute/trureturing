import D5.S3.Quantum.Algebra.Pauli.DirectGram.DirectQuarticIntLiterals
import D5.S3.Quantum.Algebra.Pauli.DirectGram.DirectQuarticLiterals

/-! Split the exact tiny row into actual columns and scalar lookup checkpoints. -/

namespace PauliDirectGramDraft.Quartic.Generated

def tinyIntPair : Pair := ⟨(5,44), by decide⟩

private def tinyColumnCheck (S : CommonGramNumerators) (D : DirectQuarticRaw)
    (p : Pair) (n : Nat) : Bool :=
  match D.decodePair n with
  | none => false
  | some q => decide (S.CoefficientIdentity D p q)

private theorem tiny_columns_fold (S : CommonGramNumerators) (D : DirectQuarticRaw)
    (p : Pair) (columns : Array Nat) :
    checkIntRowColumns S D p columns =
      allFin columns.size (fun k => tinyColumnCheck S D p columns[k.val]!) := rfl

private theorem tiny_columns :
    directData.holoPairsByXor[directData.pairXor tinyIntPair]! =
      (#[364,1027,1168] : Array Nat) := by
  decide +kernel

private theorem tiny_hnum :
    integerGrams.Hnum directData tinyIntPair tinyIntPair =
      227743969439625515116029465312 := by
  decide +kernel

private theorem tiny_array_lookup {α : Type*} [Inhabited α]
    (xs : Array α) (i : Nat) (v : α) (h : xs[i]? = some v) : xs[i]! = v := by
  rw [getElem!_def, h]

private theorem tiny_mixed0_rows000_size : IntegerQuarticData.mixed0Rows000.size = 2144 := by
  unfold IntegerQuarticData.mixed0Rows000
  simp only [Array.size_append]
  decide +kernel

private theorem tiny_mixed0_rows032_size : IntegerQuarticData.mixed0Rows032.size = 2144 := by
  unfold IntegerQuarticData.mixed0Rows032
  simp only [Array.size_append]
  decide +kernel

private theorem tiny_mixed0_379 :
    IntegerQuarticData.mixed0[379]! = 13743890119765357551499506552 := by
  apply tiny_array_lookup
  simp only [IntegerQuarticData.mixed0, Array.getElem?_append,
    Array.size_append, tiny_mixed0_rows000_size, tiny_mixed0_rows032_size]
  unfold IntegerQuarticData.mixed0Rows000
  simp only [Array.getElem?_append, Array.size_append]
  decide +kernel

private theorem tiny_mixed0_2953 :
    IntegerQuarticData.mixed0[2953]! = 13743890119765357551499506552 := by
  apply tiny_array_lookup
  simp only [IntegerQuarticData.mixed0, Array.getElem?_append,
    Array.size_append, tiny_mixed0_rows000_size, tiny_mixed0_rows032_size]
  unfold IntegerQuarticData.mixed0Rows032
  simp only [Array.getElem?_append, Array.size_append]
  decide +kernel

private theorem tiny_xor5 : directData.orderedXor 5 5 = 0 := by
  decide +kernel

private theorem tiny_xor44 : directData.orderedXor 44 44 = 0 := by
  decide +kernel

private theorem tiny_map0 : directData.mixedMaps[0]!.representative = 0 := by
  decide +kernel

private theorem tiny_dim0 : directData.mixedGrams[0]!.dimension = 67 := by
  decide +kernel

private theorem tiny_nums0 : integerGrams.mixedNumerators[0]! =
    IntegerQuarticData.mixed0 := rfl

private theorem tiny_loc5 :
    directData.mixedLocations[orderedPairNumber 5 5]!.localIndex = 5 ∧
    directData.mixedLocations[orderedPairNumber 5 5]!.sign = 1 := by
  decide +kernel

private theorem tiny_loc44 :
    directData.mixedLocations[orderedPairNumber 44 44]!.localIndex = 44 ∧
    directData.mixedLocations[orderedPairNumber 44 44]!.sign = 1 := by
  decide +kernel

private theorem tiny_k554444 :
    integerGrams.Knum directData 5 5 44 44 = 13743890119765357551499506552 := by
  have hlookup : integerGrams.Knum directData 5 5 44 44 =
      IntegerQuarticData.mixed0[379]! := by
    simp only [CommonGramNumerators.Knum, tiny_xor5, tiny_xor44, ite_true,
      tiny_map0, tiny_dim0, tiny_nums0, tiny_loc5.1, tiny_loc5.2,
      tiny_loc44.1, tiny_loc44.2, one_mul]
  exact hlookup.trans tiny_mixed0_379

private theorem tiny_k544544 :
    integerGrams.Knum directData 5 44 5 44 = 15576839471164381290485760792 := by
  decide +kernel

private theorem tiny_k445445 :
    integerGrams.Knum directData 44 5 44 5 = 15576839471164381290485760792 := by
  decide +kernel

private theorem tiny_k444455 :
    integerGrams.Knum directData 44 44 5 5 = 13743890119765357551499506552 := by
  have hlookup : integerGrams.Knum directData 44 44 5 5 =
      IntegerQuarticData.mixed0[2953]! := by
    simp only [CommonGramNumerators.Knum, tiny_xor5, tiny_xor44, ite_true,
      tiny_map0, tiny_dim0, tiny_nums0, tiny_loc5.1, tiny_loc5.2,
      tiny_loc44.1, tiny_loc44.2, one_mul]
  exact hlookup.trans tiny_mixed0_2953

private theorem tiny_decode : directData.decodePair 364 = some tinyIntPair := by
  decide +kernel

private theorem tiny_phase :
    (directData.quarticCoefficient tinyIntPair tinyIntPair).im = 0 := by
  decide +kernel

private theorem tiny_real :
    (directData.quarticCoefficient tinyIntPair tinyIntPair).re = 4 := by
  decide +kernel

private theorem tiny_norm : normNumerator tinyIntPair tinyIntPair = 16 := by
  decide +kernel

private theorem tiny_perms : pairPerms tinyIntPair = [(5,44),(44,5)] := by
  decide +kernel

private theorem tiny_gram_two (S : CommonGramNumerators) (D : DirectQuarticRaw)
    (p : Pair) (a c : CoeffIndex) (hp : pairPerms p = [(a,c),(c,a)]) :
    S.gramNumerator D p p = S.Hnum D p p +
      (S.Knum D a a c c + (S.Knum D a c a c +
        (S.Knum D c a c a + (S.Knum D c c a a + 0)))) := by
  unfold CommonGramNumerators.gramNumerator
  simp only [hp, List.flatMap_cons, List.flatMap_nil, List.map_cons,
    List.map_nil, List.cons_append, List.nil_append, List.sum_cons, List.sum_nil]

private theorem tiny_scalar_of_values (den norm real gram h k₀ k₁ k₂ k₃ : Int)
    (hn : norm = 16) (hr : real = 4)
    (hg : gram = h + (k₀ + (k₁ + (k₂ + (k₃ + 0)))))
    (hh : h = 227743969439625515116029465312)
    (h₀ : k₀ = 13743890119765357551499506552)
    (h₁ : k₁ = 15576839471164381290485760792)
    (h₂ : k₂ = 15576839471164381290485760792)
    (h₃ : k₃ = 13743890119765357551499506552)
    (hd : den = 23865452385123749400000000000) :
    den * (norm - real) = gram := by
  rw [hn, hr, hg, hh, h₀, h₁, h₂, h₃, hd]
  decide +kernel

private theorem tiny_scalar : (integerGrams.denominator : Int) *
    (normNumerator tinyIntPair tinyIntPair -
      (directData.quarticCoefficient tinyIntPair tinyIntPair).re) =
    integerGrams.gramNumerator directData tinyIntPair tinyIntPair :=
  tiny_scalar_of_values _ _ _ _ _ _ _ _ _ tiny_norm tiny_real
    (tiny_gram_two integerGrams directData tinyIntPair 5 44 tiny_perms)
    tiny_hnum tiny_k554444 tiny_k544544 tiny_k445445 tiny_k444455 (by rfl)

private theorem tiny_decoded_column (S : CommonGramNumerators) (D : DirectQuarticRaw)
    (p q : Pair) (n : Nat) (hd : D.decodePair n = some q)
    (hc : S.CoefficientIdentity D p q) : tinyColumnCheck S D p n = true := by
  unfold tinyColumnCheck
  rw [hd]
  exact decide_eq_true hc

private theorem tiny_column_364 :
    tinyColumnCheck integerGrams directData tinyIntPair 364 = true :=
  tiny_decoded_column integerGrams directData tinyIntPair tinyIntPair 364
    tiny_decode ⟨tiny_phase,tiny_scalar⟩

private theorem tiny_column_1027 :
    tinyColumnCheck integerGrams directData tinyIntPair 1027 = true := by
  decide +kernel

private theorem tiny_column_1168 :
    tinyColumnCheck integerGrams directData tinyIntPair 1168 = true := by
  decide +kernel

theorem tiny_integer_row_checked :
    checkIntSupportedRow integerGrams directData tinyIntPair = true := by
  unfold checkIntSupportedRow
  rw [tiny_columns]
  rw [tiny_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact tiny_column_364
  · exact tiny_column_1027
  · exact tiny_column_1168

theorem tiny_integer_row_rational_consumer
    (hcompatible : integerGrams.Compatible directData)
    (q : Pair) (k : Fin directData.holoPairsByXor[directData.pairXor tinyIntPair]!.size)
    (hq : directData.decodePair
      (directData.holoPairsByXor[directData.pairXor tinyIntPair]!)[k.val]! = some q) :
    directData.CoefficientIdentity tinyIntPair q := by
  exact checkIntRowColumns_sound integerGrams directData hcompatible
    tinyIntPair _ tiny_integer_row_checked k q hq

end PauliDirectGramDraft.Quartic.Generated
