using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Eccentric.Poklukar;

internal sealed class PoklukarScoreSumsDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/Eccentric/Poklukar/ScoreSums.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/GraphMetrics/poklukar2026extremaltrees");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Pairing the positions at each depth from the spine ends gives an exact rational formula for the sum of the top ranked eccentricities. The shared scoreCorrection takes the integral cap, quotient, remainder and diameter and gives the full groups and remainder contributions using the rational floor and ceiling in Equation (8).",
        H("Eccentricity sums for the end-alternating order"),
        Blocks(
            Describe.Lean(DescribeId.Create("poklukar-scoresums-canonical-score-sum"),
                DeclarationHandle.Create(Prefix + "canonical_score_sum"), H("Closed form of the canonical score sum"),
                StatementSource.FromAuthor(Disp(canonical_score_sum())), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Let D, c, K and m be natural numbers with c positive and K at most m times c. Write q and r for the natural quotient and remainder of K by c. E(i) is the ranked eccentricity at i, sumE(m) sums it over the first m ranks, and A is attachmentCoeff. Separate the positions into full, partial and empty positions. The ranked sum gives the contribution of the full positions and the next rank supplies the contribution of the remainder. The remainder term vanishes when the budget is divisible by the capacity."))), DescribeRole.Theorem)
        ), []));

    private static Formula canonical_score_sum() => Seq(
        Seq(Operatorname, Grp(F.Id("score"))), Open, F.Id("E"), Comma, Seq(Operatorname, Grp(F.Id("canonical"))), Open,
        F.Id("c"), Comma, F.Id("K"), Close, Close, Eq,
        Seq(Operatorname, Grp(F.Id("sumE"))), Open, F.Id("m"), Close, Slash, D(2),
        Plus, F.Id("K"), Plus, F.Id("A"), Open, F.Id("c"),
        Close, Cdot, Sp, Open, F.Id("q"), Cdot,
        Sp, F.Id("D"), Minus, Seq(Operatorname, Grp(F.Id("floor"))), Open, Open,
        F.Id("q"), Plus, D(1), new Formula.Power(Close, D(2)), Slash, D(4),
        Close, Close, Plus, F.Id("A"), Open, F.Id("r"),
        Close, Cdot, Sp, F.Id("E"), Open, F.Id("q"),
        Close);
}
