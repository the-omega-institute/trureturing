using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Kneser;

internal sealed class TransportDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/Kneser/Transport.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Convexity/mijailovicpetrache2026curvaturecounting");
    private static readonly DeclarationHandle Tame =
        DeclarationHandle.Create(Owner + "kneser_sourceTame_iff");
    private static readonly DeclarationHandle StronglyTame =
        DeclarationHandle.Create(Owner + "kneser_sourceStronglyTame_iff");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The controlled-transport classifications for Question 9.1.",
        H("Controlled transport and Kneser tameness"),
        Blocks(
            Paragraph(Text(
                "At distinct reachable centers, the three tagged layer graphs have edges at "
                + "distances d−1, d, and d+1, where d is the distance between the centers. "
                + "Definition 4.2 assigns nonnegative real weights to the edges of each layer. "
                + "In either orientation, the marginal on one side is exactly the reciprocal "
                + "degree of its center and the marginal on the other side is at least the "
                + "reciprocal degree of its own center.")),
            Paragraph(Text(
                "Definition 5.1 also requires balanced layer sizes and equal degrees. In the "
                + "finite reachable setting, the common degree is positive. Total mass forces "
                + "the weak marginals to be exact. Comparing the mass sent by a subset with the "
                + "mass received by its neighborhood gives Hall's inequality. Conversely, a "
                + "perfect matching balances the layer and carries the reciprocal degree on "
                + "each matching edge. This proves the equivalence in Lemma 5.2 used to apply "
                + "the Kneser matching classifications.")),
            Describe.Lean(
                DescribeId.Create("kneser-source-tame-iff"), Tame,
                H("Controlled tameness at every distinct pair"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "For 2k+1 ≤ n ≤ 3k−2, the disjointness graph on the k-element subsets of Fin n "
                    + "satisfies Definition 5.1 at every distinct pair exactly when r = n−2k "
                    + "equals 1, or r equals 2 and k is incongruent to 3 modulo 4."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("mijailovic-petrache-2026-kneser-tameness"),
                    ResolutionKind.Proved, [StronglyTame])),
            Describe.Lean(
                DescribeId.Create("kneser-source-strongly-tame-iff"), StronglyTame,
                H("Strong tameness at every distinct pair"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "Definition 5.3 additionally requires minimum vertex covers of the minus "
                    + "and one layer graphs whose tagged union meets every mixed pair with both "
                    + "endpoints outside their respective zero layers. The same parameter "
                    + "criterion classifies this stronger property at every distinct pair."))),
                DescribeRole.Theorem))));
}
