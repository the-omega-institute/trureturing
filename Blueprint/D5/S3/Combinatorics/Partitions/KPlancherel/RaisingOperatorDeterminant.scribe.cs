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
                StatementSource.WithoutFormula(), Provenance, Blocks(), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("raisingoperatordeterminant-reciprocalfactorial-det"),
                DeclarationHandle.Create(Module + ".reciprocalFactorial_det"), H("reciprocalFactorial_det"),
                StatementSource.WithoutFormula(), Provenance, Blocks(), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("raisingoperatordeterminant-upperpairs"),
                DeclarationHandle.Create(Module + ".upperPairs"), H("upperPairs"),
                StatementSource.WithoutFormula(), Provenance, Blocks(), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("raisingoperatordeterminant-allpairs-rows-eq-det"),
                DeclarationHandle.Create(Module + ".allPairs_rows_eq_det"), H("allPairs_rows_eq_det"),
                StatementSource.WithoutFormula(), Provenance, Blocks(), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("raisingoperatordeterminant-allpairs-eq-det"),
                DeclarationHandle.Create(Module + ".allPairs_eq_det"), H("allPairs_eq_det"),
                StatementSource.WithoutFormula(), Provenance, Blocks(), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("raisingoperatordeterminant-newtonrow"),
                DeclarationHandle.Create(Module + ".newtonRow"), H("newtonRow"),
                StatementSource.WithoutFormula(), Provenance, Blocks(), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("raisingoperatordeterminant-det-apply-newtonrows"),
                DeclarationHandle.Create(Module + ".det_apply_newtonRows"), H("det_apply_newtonRows"),
                StatementSource.WithoutFormula(), Provenance, Blocks(), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("raisingoperatordeterminant-det-crossraisingrows"),
                DeclarationHandle.Create(Module + ".det_crossRaisingRows"), H("det_crossRaisingRows"),
                StatementSource.WithoutFormula(), Provenance, Blocks(), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("raisingoperatordeterminant-sum-det-crossraisingrows"),
                DeclarationHandle.Create(Module + ".sum_det_crossRaisingRows"), H("sum_det_crossRaisingRows"),
                StatementSource.WithoutFormula(), Provenance, Blocks(), DescribeRole.Theorem)), []));
}
