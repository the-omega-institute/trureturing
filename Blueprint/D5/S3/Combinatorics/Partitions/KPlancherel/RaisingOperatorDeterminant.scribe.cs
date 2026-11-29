using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Partitions.KPlancherel;

internal sealed class RaisingOperatorDeterminantDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Partitions/KPlancherel/RaisingOperatorDeterminant";
    private static AssessedProvenance Provenance =>
        AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/AlgebraicCombinatorics/linussonozdemir2025kplancherel"));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The full triangular raising product evaluates to a Jacobi–Trudi determinant. Expressing the cross-root rows in a Newton basis factors their alternant.", H("RaisingOperatorDeterminant"), Blocks(
            Paragraph(Text("The full triangular raising product evaluates to a Jacobi–Trudi determinant. Expressing the cross-root rows in a Newton basis factors their alternant.")),
            Describe.Lean(DescribeId.Create("raisingoperatordeterminant-reciprocalfactorial"),
                DeclarationHandle.Create(Module + ".reciprocalFactorial"), H("reciprocalFactorial"),
                StatementSource.WithoutFormula(), Provenance, Blocks(Paragraph(Text("def reciprocalFactorial (z : ℤ) : ℚ"))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("raisingoperatordeterminant-reciprocalfactorial-det"),
                DeclarationHandle.Create(Module + ".reciprocalFactorial_det"), H("reciprocalFactorial_det"),
                StatementSource.WithoutFormula(), Provenance, Blocks(Paragraph(Text("theorem reciprocalFactorial_det (t w : ℕ) : (Matrix.of fun a b : Fin t => reciprocalFactorial ((w : ℤ) + a.val - b.val)).det = (∏ a : Fin t, ((w + a.val).factorial : ℚ)⁻¹) * (∏ a : Fin t, ∏ b ∈ Ioi a, ((b.val : ℚ) - a.val))"))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("raisingoperatordeterminant-upperpairs"),
                DeclarationHandle.Create(Module + ".upperPairs"), H("upperPairs"),
                StatementSource.WithoutFormula(), Provenance, Blocks(Paragraph(Text("def upperPairs (t : ℕ) : Finset (Fin t × Fin t)"))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("raisingoperatordeterminant-allpairs-rows-eq-det"),
                DeclarationHandle.Create(Module + ".allPairs_rows_eq_det"), H("allPairs_rows_eq_det"),
                StatementSource.WithoutFormula(), Provenance, Blocks(Paragraph(Text("theorem allPairs_rows_eq_det (f : ℤ → R) {t : ℕ} (row : Fin t → ℤ) : (∑ U ∈ (upperPairs t).powerset, (-1 : R) ^ U.card * ∏ a : Fin t, f (row a + ((U.filter fun p => p.1 = a).card : ℤ) - ((U.filter fun p => p.2 = a).card : ℤ))) = (Matrix.of fun a b : Fin t => f (row a + b.val - a.val)).det"))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("raisingoperatordeterminant-allpairs-eq-det"),
                DeclarationHandle.Create(Module + ".allPairs_eq_det"), H("allPairs_eq_det"),
                StatementSource.WithoutFormula(), Provenance, Blocks(Paragraph(Text("theorem allPairs_eq_det (f : ℤ → R) (t w : ℕ) : (∑ U ∈ (upperPairs t).powerset, (-1 : R) ^ U.card * ∏ a : Fin t, f ((w : ℤ) + ((U.filter fun p => p.1 = a).card : ℤ) - ((U.filter fun p => p.2 = a).card : ℤ))) = (Matrix.of fun a b : Fin t => f ((w : ℤ) + a.val - b.val)).det"))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("raisingoperatordeterminant-newtonrow"),
                DeclarationHandle.Create(Module + ".newtonRow"), H("newtonRow"),
                StatementSource.WithoutFormula(), Provenance, Blocks(Paragraph(Text("noncomputable def newtonRow (y : ℕ → R) (a : ℕ) : R[X]"))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("raisingoperatordeterminant-det-apply-newtonrows"),
                DeclarationHandle.Create(Module + ".det_apply_newtonRows"), H("det_apply_newtonRows"),
                StatementSource.WithoutFormula(), Provenance, Blocks(Paragraph(Text("theorem det_apply_newtonRows {n : ℕ} (y : ℕ → R) (q : Fin n → R[X]) (h : ∀ a : Fin n, (q a).degree < ((n - a.val : ℕ) : WithBot ℕ)) (φ : R[X] →ₗ[R] (Fin n → R)) : (Matrix.of fun a => φ (newtonRow y a.val * q a)).det = (∏ a : Fin n, (q a).eval (y a.val)) * (Matrix.of fun a : Fin n => φ (X ^ a.val)).det"))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("raisingoperatordeterminant-det-crossraisingrows"),
                DeclarationHandle.Create(Module + ".det_crossRaisingRows"), H("det_crossRaisingRows"),
                StatementSource.WithoutFormula(), Provenance, Blocks(Paragraph(Text("theorem det_crossRaisingRows {ι : Type*} {n : ℕ} (s : Fin n → Finset ι) (x : ι → R) (y : ℕ → R) (h : ∀ a, (s a).card < n - a.val) (f : ℤ → R) (w : ℤ) : (Matrix.of fun a b : Fin n => ∑ I ∈ (s a).powerset, ∑ O ∈ (range a.val).powerset, ((-1 : R) ^ (I.card + O.card) * (∏ u ∈ I, x u) * (∏ j ∈ O, y j)) * f (w + b.val - ((a.val : ℤ) + I.card - O.card))).det = (∏ a : Fin n, ∏ u ∈ s a, (1 - x u * y a.val)) * (Matrix.of fun a b : Fin n => f (w + b.val - a.val)).det"))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("raisingoperatordeterminant-sum-det-crossraisingrows"),
                DeclarationHandle.Create(Module + ".sum_det_crossRaisingRows"), H("sum_det_crossRaisingRows"),
                StatementSource.WithoutFormula(), Provenance, Blocks(Paragraph(Text("theorem sum_det_crossRaisingRows {ι : Type*} {n : ℕ} (s : Fin n → Finset ι) (x : ι → R) (y : ℕ → R) (h : ∀ a, (s a).card < n - a.val) (f : ℤ → R) (w : ℤ) : (∑ C ∈ Fintype.piFinset (fun a : Fin n => (s a).powerset ×ˢ (range a.val).powerset), (∏ a : Fin n, ((-1 : R) ^ ((C a).1.card + (C a).2.card) * (∏ u ∈ (C a).1, x u) * (∏ j ∈ (C a).2, y j))) * (Matrix.of fun a b : Fin n => f (w + b.val - ((a.val : ℤ) + (C a).1.card - (C a).2.card))).det) = (∏ a : Fin n, ∏ u ∈ s a, (1 - x u * y a.val)) * (Matrix.of fun a b : Fin n => f (w + b.val - a.val)).det"))), DescribeRole.Theorem)), []));
}
