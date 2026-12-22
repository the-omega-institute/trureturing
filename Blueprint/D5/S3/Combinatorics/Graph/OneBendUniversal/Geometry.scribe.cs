using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.OneBendUniversal;

internal sealed class GeometryDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/OneBendUniversal/Geometry.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/RibbonEmbeddings/everett2010smalluniversal");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Assume x is injective and all vertex abscissae are negative. For each actual edge let a and b be the smaller and larger endpoint abscissae and d its mark. Require a at most 16d and d/2 less than b. Every vertex abscissa xk is less than d or greater than d/2. Distinct actual edges have distinct marks. If another edge with endpoint abscissae A and B in increasing order has mark w greater than d, require d/2 less than w, either A at most a or d/2 less than A, and either B at most b or b less than w. Place vertex i at (x_i, x_i squared). The bend has abscissa z = (ad + b squared + 4db)/(a + 5d) and ordinate (a+d)z-ad. These two affine edge traces yield the required one-bend drawing.",
        H("One-bend paths from separated marks"), Blocks(
            Describe.Lean(DescribeId.Create("statement-1"),
                DeclarationHandle.Create(Prefix + "UniversalStatement"),
                H("Universal point sets of matching order"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For every natural n there exists a finite set P of exactly n Euclidean plane points. Every simple graph on Fin n with an injective strict straight-line planar drawing has an injective vertex placement in P and a bend for each unordered pair. For each actual edge the two closed segments meet only at their bend, avoid all other vertices, and distinct edge paths meet only at images of common endpoints."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("statement-2"),
                DeclarationHandle.Create(Prefix + "graph_one_bend"),
                H("One-bend paths from separated marks"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Assume x is injective and all vertex abscissae are negative. For each actual edge let a and b be the smaller and larger endpoint abscissae and d its mark. Require a at most 16d and d/2 less than b. Every vertex abscissa xk is less than d or greater than d/2. Distinct actual edges have distinct marks. If another edge with endpoint abscissae A and B in increasing order has mark w greater than d, require d/2 less than w, either A at most a or d/2 less than A, and either B at most b or b less than w. Place vertex i at (x_i, x_i squared). The bend has abscissa z = (ad + b squared + 4db)/(a + 5d) and ordinate (a+d)z-ad. These two affine edge traces yield the required one-bend drawing."))), DescribeRole.Theorem))));
}
