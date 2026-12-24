using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.SpectralGraph.DoubleStarCospectral;

internal sealed class RefutationDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/SpectralGraph/DoubleStarCospectral/Refutation.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/AdjacencyProduct/barrancabarrus2025doublestars");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Refutation at thirty-four leaves",
        H("Refutation at thirty-four leaves"), Blocks(
            Describe.Lean(DescribeId.Create("statement-1"),
                DeclarationHandle.Create(Prefix + "normalized_shapes"),
                H("Two possible isomorphism forms"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Every graph on forty vertices cospectral with the double star must admit either the four-vertex path template with class sizes four, one, one, thirty-four and no isolates, or the five-vertex path with sizes two, one, two, one, thirty-three and one isolated vertex. Reversing a path changes only its labels. The rank and moment conditions reduce to integer constraints on four or five positive class sizes whose sum is at most forty. Exhaustion of these constraints gives the two forms."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("statement-2"),
                DeclarationHandle.Create(Prefix + "same_shape_iso"),
                H("Equal class sizes give isomorphic graphs"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For two graphs on forty vertices with the same template and equal class sizes, choose a bijection between corresponding vertex fibers. Their union is a bijection preserving and reflecting all adjacency, so the graphs are isomorphic."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("statement-3"),
                DeclarationHandle.Create(Prefix + "claim"),
                H("The two-mate conjecture"), StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("For every natural number k greater than two, there exist two graphs on the vertex set of the double star with four leaves at its first centre and k leaves at its other centre. Each graph is cospectral with that double star, neither is isomorphic to it, and they are not isomorphic to each other."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("statement-4"),
                DeclarationHandle.Create(Prefix + "result"),
                H("Refutation at thirty-four leaves"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Take k equal to thirty-four. The four-path form is isomorphic to the original double star. Any non-original cospectral graph must therefore be of the same remaining five-path form with the specified class sizes. Two graphs of that form are isomorphic. Thus the asserted pair of non-isomorphic non-original graphs cannot exist at this parameter."))), DescribeRole.Theorem,
                new OpenProblemResolutionClaim(ProblemSlugRef.Create("barranca-barrus-2025-double-star-two-cospectral-mates"), ResolutionKind.Refuted)))));
}
