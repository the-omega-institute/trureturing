using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.MeshPattern;

internal sealed class GaoS105ComparisonDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/MeshPattern/GaoS105Comparison.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/PermutationPatterns/gaokitaevlili2026separablemesh");

    private static readonly LibraryNoteRef IdentitySource =
        LibraryNoteRef.Create("D5/L/PermutationPatterns/galehenbekgaokitaevlilizhanseitov2026mesh");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The S105 record comparison.",
        H("The S105 record comparison"),
        Blocks(
            Node("gao-1-gaos105comparison", "S105 and left-to-right minima", "occ_s105",
                "For every permutation of size n, the increasing S105 mask counts n minus the number of left-to-right minima. A right endpoint with an earlier smaller entry determines a unique occurrence by selecting the rightmost such earlier entry.", fromLiterature: true),
            Node("gao-2-gaos105comparison", "S105 coefficients", "gaoCoefficient_s105",
                "For each size n and count k, the recurrence coefficient at S105 vanishes at size zero and otherwise counts the separable permutations whose size minus left-to-right-minimum count equals k.")),
        []));

    private static DocumentBlock Node(string id, string title, string declaration, string prose,
        bool fromLiterature = false) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration),
            H(title), StatementSource.WithoutFormula(),
            fromLiterature ? AssessedProvenance.FromLiterature(IdentitySource) : AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(prose))), DescribeRole.Theorem);
}
