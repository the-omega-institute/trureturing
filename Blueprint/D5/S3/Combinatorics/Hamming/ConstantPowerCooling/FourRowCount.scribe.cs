using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Hamming.ConstantPowerCooling;

internal sealed class FourRowCountDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Hamming/ConstantPowerCooling/FourRowCount.";
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A four-row invariant of biplane supports.",
        H("Counting intersections of four rows"),
        Blocks(
            Describe.Lean(DescribeId.Create("four-perm"),
                DeclarationHandle.Create(Prefix + "four_perm"),
                H("Row order preserves the count"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Count quadruples of distinct row positions with all triple intersections nonempty and the fourfold intersection empty. Exchanging adjacent rows preserves the score and the count."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("four-columns"),
                DeclarationHandle.Create(Prefix + "four_columns"),
                H("Column relabelling preserves the count"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A permutation of bit positions transports intersections and preserves emptiness, so every quadruple keeps its score."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("four-values"),
                DeclarationHandle.Create(Prefix + "four_values"),
                H("Five distinct counts"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The five explicit supports give 630, 278, 174, 342 and 234 quadruples respectively. The invariant distinguishes these representatives. Completeness of the classification is a separate question."))),
                DescribeRole.Theorem)),
        [DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Combinatorics/Hamming/ConstantPowerCooling/BiplaneParity"))]));
}
