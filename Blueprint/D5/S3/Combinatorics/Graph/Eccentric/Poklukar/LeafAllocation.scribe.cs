using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Eccentric.Poklukar;

internal sealed class PoklukarLeafAllocationDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/Eccentric/Poklukar/LeafAllocation.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/GraphMetrics/poklukar2026extremaltrees");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "With positive ordered eccentricities, the score is maximized by filling positions to capacity, leaving at most one partial position.",
        H("Optimal bounded allocation along an ordered spine"),
        Blocks(
            Describe.Lean(DescribeId.Create("poklukar-leafallocation-score-le-canonical"),
                DeclarationHandle.Create(Prefix + "score_le_canonical"), H("The canonical upper bound"),
                StatementSource.FromAuthor(Disp(score_le_canonical())), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Let m, c and K be natural numbers, e a positive antitone rational vector on Fin m, and k a natural vector on Fin m with every entry at most c and sum K. The same parameters apply to the equality theorem. If two positions are partially filled, strict discrete convexity gives a transfer that improves one direction. An exchange puts higher counts at larger eccentricities. These operations establish the upper bound for every allocation satisfying the common leaf budget and cap."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("poklukar-leafallocation-score-eq-canonical-iff"),
                DeclarationHandle.Create(Prefix + "score_eq_canonical_iff"), H("The equality conditions"),
                StatementSource.FromAuthor(Disp(score_eq_canonical_iff())), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Equality is characterized by concentration and by respecting strict comparisons between eccentricities. Equal eccentricities allow permutations, which are resolved at the level of the caterpillar spine."))), DescribeRole.Theorem)
        ), []));

    private static Formula score_le_canonical() => Seq(
        Seq(Operatorname, Grp(F.Id("score"))), Open, F.Id("e"), Comma, F.Id("k"), Close,
        Le, Sp, Seq(Operatorname, Grp(F.Id("score"))), Open, F.Id("e"), Comma,
        Seq(Operatorname, Grp(F.Id("canonical"))), Open, F.Id("c"), Comma, F.Id("K"), Close,
        Close);

    private static Formula score_eq_canonical_iff() => Seq(
        Seq(Operatorname, Grp(F.Id("score"))), Open, F.Id("e"), Comma, F.Id("k"), Close,
        Eq, Seq(Operatorname, Grp(F.Id("score"))), Open, F.Id("e"), Comma, Seq(Operatorname, Grp(F.Id("canonical"))),
        Open, F.Id("c"), Comma, F.Id("K"), Close, Close,
        Leftrightarrow, Sp, Seq(Operatorname, Grp(F.Id("Concentrated"))), Open, F.Id("c"), Comma,
        F.Id("k"), Close, Land, Sp, Seq(Operatorname, Grp(F.Id("RespectsEccentricity"))), Open,
        F.Id("e"), Comma, F.Id("k"), Close);
}
