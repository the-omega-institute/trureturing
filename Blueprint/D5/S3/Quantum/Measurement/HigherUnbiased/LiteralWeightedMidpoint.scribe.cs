using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Measurement.HigherUnbiased;

internal sealed class LiteralWeightedMidpointDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/Measurement/HigherUnbiased/LiteralWeightedMidpoint.";
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "LiteralWeightedMidpoint", H("Literal Weighted Midpoint"), Blocks(
            Paragraph(Text("Exact six literal weighted frame equations imply the actual midpoint equations, then weighted trace inequality and equality rigidity.")),
            Describe.Lean(DescribeId.Create("left-frame"), DeclarationHandle.Create(Prefix + "leftFrame"),
                H("leftFrame"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("leftFrame."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("right-frame"), DeclarationHandle.Create(Prefix + "rightFrame"),
                H("rightFrame"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("rightFrame."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("frame-eq"), DeclarationHandle.Create(Prefix + "frameEq"),
                H("frameEq"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A weighted literal frame-triple equation; columns are the proper axes."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("six-frame-equalities"), DeclarationHandle.Create(Prefix + "SixFrameEqualities"),
                H("SixFrameEqualities"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("SixFrameEqualities."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("midpoint-raw-e"), DeclarationHandle.Create(Prefix + "midpoint_raw_E"),
                H("midpoint raw E"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("midpoint raw E."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("midpoint-raw-f"), DeclarationHandle.Create(Prefix + "midpoint_raw_F"),
                H("midpoint raw F"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("midpoint raw F."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("literal-weighted-inequality"), DeclarationHandle.Create(Prefix + "literal_weighted_inequality"),
                H("literal weighted inequality"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("literal weighted inequality."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("literal-weighted-equality-rigid"), DeclarationHandle.Create(Prefix + "literal_weighted_equality_rigid"),
                H("literal weighted equality rigid"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("literal weighted equality rigid."))), DescribeRole.Theorem)
        )));
}
