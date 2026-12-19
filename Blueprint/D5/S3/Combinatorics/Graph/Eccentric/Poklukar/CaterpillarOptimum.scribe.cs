using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Eccentric.Poklukar;

internal sealed class PoklukarCaterpillarOptimumDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/Eccentric/Poklukar/CaterpillarOptimum.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/GraphMetrics/poklukar2026extremaltrees");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The canonical caterpillar maximizes the inverse index at fixed spine length and budget. Equality gives the canonical graph up to reflection.",
        H("Fixed-diameter optima up to reflection"),
        Blocks(
            Describe.Lean(DescribeId.Create("poklukar-caterpillaroptimum-allocation-score-le"),
                DeclarationHandle.Create(Prefix + "allocation_score_le"), H("Fixed-diameter score comparison"),
                StatementSource.FromAuthor(Disp(allocation_score_le())), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Let m, c and K be natural numbers and k a natural vector on Fin m with entries at most c and sum K. G(k) is the caterpillar with internal counts k and empty endpoint fibers. Order the internal positions by eccentricity and apply the bounded allocation theorem."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("poklukar-caterpillaroptimum-canonical-iso-of-score-eq"),
                DeclarationHandle.Create(Prefix + "canonical_iso_of_score_eq"), H("Equality gives a canonical caterpillar"),
                StatementSource.FromAuthor(Disp(canonical_iso_of_score_eq())), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Under the same allocation hypotheses, additionally assume c is positive and the two indices compared in the upper bound are equal. The graph isomorphism is a nonempty type. Strict exchange and concentration determine the full and empty depth pairs. A possible partial pair accounts for the choice of orientation. Reflection of the spine gives the graph isomorphism for the other orientation."))), DescribeRole.Theorem)
        ), []));

    private static Formula allocation_score_le() => Seq(
        Seq(Operatorname, Grp(F.Id("index"))), Open, F.Id("G"), Open, F.Id("k"), Close,
        Close, Le, Sp, Seq(Operatorname, Grp(F.Id("index"))), Open, Seq(Operatorname, Grp(F.Id("canonicalGraph"))),
        Open, F.Id("m"), Comma, F.Id("c"), Comma, F.Id("K"),
        Close, Close);

    private static Formula canonical_iso_of_score_eq() => Seq(
        F.Id("G"), Open, F.Id("k"), Close, Sim, Sp,
        Seq(Operatorname, Grp(F.Id("canonicalGraph"))), Open, F.Id("m"), Comma, F.Id("c"), Comma,
        F.Id("K"), Close);
}
