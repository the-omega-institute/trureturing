using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Foundation.Tiling;
internal sealed class FanKadirNonTileDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/Foundation/Tiling/FanKadirNonTile.";
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "FanKadirNonTile", H("Exact non-tiling certificate in order 512"), Blocks(
            Paragraph(Text("The literal K carrier from Fan–Kadir, arXiv:2609.00087v1 Appendix A, has no translational tiling complement. A 23-node exact branch proof recursively chooses an uncovered point, exhausts its sixteen possible translates, and rejects overlaps by explicit equal-point witnesses. Each arithmetic branch uses kernel decide; the final theorem normalizes an arbitrary translate cover rather than assuming zero is selected.")),
            Describe.Lean(DescribeId.Create("carrier"), DeclarationHandle.Create(Prefix + "H"),
                H("The actual finite abelian group of order 512"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The actual finite abelian group of order 512."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("point"), DeclarationHandle.Create(Prefix + "point"),
                H("Mixed-radix coordinate encoding of group elements"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Mixed-radix coordinate encoding of group elements."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("k"), DeclarationHandle.Create(Prefix + "K"),
                H("The actual sixteen-point Fan–Kadir carrier"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The actual sixteen-point Fan–Kadir carrier."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("covers"), DeclarationHandle.Create(Prefix + "Covers"),
                H("Every point has a translate representation"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Every point has a translate representation."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("unique"), DeclarationHandle.Create(Prefix + "Unique"),
                H("Different translate labels cannot share a point"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Different translate labels cannot share a point."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("no-normalized-cover"), DeclarationHandle.Create(Prefix + "no_normalized_cover"),
                H("No normalized complete disjoint translate cover exists"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("No normalized complete disjoint translate cover exists."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("no-cover"), DeclarationHandle.Create(Prefix + "no_cover"),
                H("No arbitrary complete disjoint translate cover exists"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("No arbitrary complete disjoint translate cover exists."))), DescribeRole.Theorem)
        )));
}
