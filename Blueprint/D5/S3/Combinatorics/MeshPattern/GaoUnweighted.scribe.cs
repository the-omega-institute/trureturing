using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.MeshPattern;

internal sealed class GaoUnweightedDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/MeshPattern/GaoUnweighted.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/PermutationPatterns/gaokitaevlili2026separablemesh");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Unweighted separable mesh distributions.",
        H("Unweighted separable mesh distributions"),
        Blocks(
            Node("gao-1-gaounweighted", "Recovering the large Schroeder numbers", "unweighted_coefficient",
                "For every mask and every natural size n, summing the recurrence over counts from zero through n squared gives zero at size zero and the large Schroeder number indexed by n minus one at positive sizes."),
            Node("gao-2-gaounweighted", "The unweighted quadratic", "unweighted_quadratic",
                "For every mask, its unweighted series S in integer formal power series satisfies S squared plus (X minus one) times S plus X equals zero. The zero constant term selects the series (1 minus X minus the square root of 1 minus 6X plus X squared) divided by two.")),
        []));

    private static DocumentBlock Node(string id, string title, string declaration, string prose) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(prose))), DescribeRole.Theorem);
}
