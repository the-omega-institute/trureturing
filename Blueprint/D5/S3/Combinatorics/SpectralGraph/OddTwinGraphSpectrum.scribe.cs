using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.SpectralGraph;

internal sealed class OddTwinGraphSpectrumDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Simple spectrum of the odd construction",
        H("Simple spectrum of the odd construction"),
        Blocks(Describe.Lean(
            DescribeId.Create("odd-antiregular-eigenspaces"),
            DeclarationHandle.Create("D5/S3/Combinatorics/SpectralGraph/OddTwinGraphSpectrum.oddAntiregularGraph_eigenspaces_le_one"),
            H("Simple spectrum of the odd construction"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(
                "The antiregular base has order at least two. The graph characteristic polynomial "
                + "factors into pair-difference and pair-constant blocks. The even pair labels lie in "
                + "the positive spectrum of twice the base Laplacian, which the rank-one quotient "
                + "avoids. The modulo-four determinant separates the odd root-pair label. Each "
                + "eigenspace of the resulting Laplacian has dimension at most one."))),
            DescribeRole.Theorem))));
}
