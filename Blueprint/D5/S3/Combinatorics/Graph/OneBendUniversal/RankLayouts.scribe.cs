using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.OneBendUniversal;

internal sealed class RankLayoutsDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/OneBendUniversal/RankLayouts.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/RibbonEmbeddings/everett2010smalluniversal");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Assume every strictly straight-line planar graph of every finite labeled order admits a marked integer layout. At a fixed order there are finitely many labeled graphs, so their ranks have a common finite bound after choosing witnesses. Pack each ordering with sufficiently large gaps between vertex ranks to accommodate the marks. The resulting common vertex set has exactly n parabolic sites.",
        H("Uniform sites from marked layouts"), Blocks(
            Describe.Lean(DescribeId.Create("statement-1"),
                DeclarationHandle.Create(Prefix + "MarkedLayout"),
                H("Marked integer layouts"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The vertex ranks are injective. Each unordered edge has its own interior rank, distinct from every vertex and every other edge mark. For marks d less than w and corresponding endpoints a at most b and A at most B, require A at most a or d less than A, and B at most b or b less than w."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("statement-2"),
                DeclarationHandle.Create(Prefix + "marked_layout_draws"),
                H("Geometric realization of integer layouts"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Replace every rank i by the negative real number minus (1/32) to the power i. The strict ordering and factor-sixteen separation yield the geometric hypotheses, so the parabolic vertex sites and associated bend points realize a valid one-bend drawing."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("statement-3"),
                DeclarationHandle.Create(Prefix + "universal_of_integer_layouts"),
                H("Uniform sites from marked layouts"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Assume every strictly straight-line planar graph of every finite labeled order admits a marked integer layout. At a fixed order there are finitely many labeled graphs, so their ranks have a common finite bound after choosing witnesses. Pack each ordering with sufficiently large gaps between vertex ranks to accommodate the marks. The resulting common vertex set has exactly n parabolic sites."))), DescribeRole.Theorem))));
}
