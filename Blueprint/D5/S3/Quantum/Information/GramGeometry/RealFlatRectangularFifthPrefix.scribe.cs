using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Information.GramGeometry;

internal sealed class RealFlatRectangularFifthPrefixDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Fifth spectral prefixes of exactly product-flat real rectangular Grams.",
        H("The fifth spectral prefix of a rectangular Gram"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("real-flat-rectangular-fifth-prefix"),
                DeclarationHandle.Create(
                    "D5/S3/Quantum/Information/GramGeometry/RealFlatRectangularFifthPrefix.raw_flat_rectangular_prefix_five_le"),
                H("The first five eigenvalues sum to at most four per slice plus one"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The first factor has m coordinates with m at least two, and the second has five. " +
                    "Exact real product flatness makes each unit-direction slice an isometry before " +
                    "projection. Compress to a leading five-dimensional eigenspace and apply the " +
                    "contracting-slice trace bound to obtain the raw spectral bound 4m + 1."))),
                DescribeRole.Theorem))));
}
