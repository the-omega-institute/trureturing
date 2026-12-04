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
            Paragraph(Text("For each mask, let S be the integer formal power series whose coefficient at size n is the sum above. Its constant term is zero and its coefficient at n + 1 is the large Schröder number at index n. Thus S = X L, where L is the large Schröder series with coefficients cast to the integers. Substitution into Mathlib's equation L = 1 + X L + X L² gives S² + (X − 1) S + X = 0. The zero constant term selects (1 − X − √(1 − 6X + X²))/2 with the square root of constant term one."))),
        []));

    private static DocumentBlock Node(string id, string title, string declaration, string prose) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(prose))), DescribeRole.Theorem);
}
