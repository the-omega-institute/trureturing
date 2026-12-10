using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Matroids.Spikes;

internal sealed class MoralesSupportDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Matroids/Spikes/MoralesSupport";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The spike signs have exactly the support of the six-column minors over the explicit field.",
        H("Determinant support of the endpoint sign function"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("sparse-determinant-correctness"),
                DeclarationHandle.Create(Module + ".sparseDet_eq_det"),
                H("Sparse expansion computes the determinant"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Over a commutative ring with decidable equality, the sparse expansion agrees with the "
                            + "determinant for every square matrix indexed by a finite initial segment. Expanding along the "
                            + "first row allows zero coefficients to be skipped."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("increasing-minor-support"),
                DeclarationHandle.Create(Module + ".sorted_support"),
                H("Support on increasing six-element choices"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("For every increasing list of six endpoints, the list sign is nonzero exactly when the "
                            + "corresponding minor over the sixteen-element field has nonzero determinant. The finite check "
                            + "uses the sparse determinant on the endpoint columns with parameters coded by 2, 3, 4, 5, 8 and "
                            + "9."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("ordered-minor-support"),
                DeclarationHandle.Create(Module + ".minor_support"),
                H("Support on every ordered six-tuple"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Sorting a tuple of distinct endpoints preserves nonsingularity and preserves whether the sign "
                            + "vanishes. A repeated endpoint gives equal columns and a zero sign. This equivalence transfers "
                            + "determinant support to the basis test."))),
                DescribeRole.Theorem))));
}
