using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Eccentric.Poklukar;

internal sealed class PoklukarCaterpillarScoreDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/Eccentric/Poklukar/CaterpillarScore.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/GraphMetrics/poklukar2026extremaltrees");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The caterpillar is formed by adjoining extra leaves to an end-alternating sequence of internal spine positions. At every feasible diameter it realizes the prescribed order, exact maximum degree and score.",
        H("Feasible caterpillars and their rational scores"),
        Blocks(
            Describe.Lean(DescribeId.Create("poklukar-caterpillarscore-canonical-at-feasible-diameter"),
                DeclarationHandle.Create(Prefix + "canonical_at_feasible_diameter"), H("Realization of the published score"),
                StatementSource.FromAuthor(Disp(canonical_at_feasible_diameter())), AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("Let n, c and D be natural numbers with c positive, n at least c+3, and D a feasible diameter. Here C is canonicalCaterpillar(n,c,D), and order counts its dependent vertex carrier. The vertex carrier counts one vertex per spine position and the specified leaves. The maximal internal count attains the leaf cap, and the endpoints are a diametral pair. Definition 4.1 gives the canonical caterpillar and Proposition 5.1 gives its inverse index in Equation (8), with the path term from Equation (7)."))), DescribeRole.Theorem)
        ), []));

    private static Formula canonical_at_feasible_diameter() => Seq(
        Seq(Operatorname, Grp(F.Id("Tree"))), Open, F.Id("C"), Close, Land, Sp,
        Seq(Operatorname, Grp(F.Id("order"))), Open, F.Id("C"), Close, Eq, F.Id("n"),
        Land, Sp, Seq(Operatorname, Grp(F.Id("maxDegree"))), Open, F.Id("C"), Close,
        Eq, F.Id("c"), Plus, D(2), Land, Sp,
        Seq(Operatorname, Grp(F.Id("diam"))), Open, F.Id("C"), Close, Eq, F.Id("D"),
        Land, Sp, Seq(Operatorname, Grp(F.Id("index"))), Open, F.Id("C"), Close,
        Eq, Seq(Operatorname, Grp(F.Id("publishedScore"))), Open, F.Id("n"), Comma, F.Id("c"),
        Comma, F.Id("D"), Close);
}
