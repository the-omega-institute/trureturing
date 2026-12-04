using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.PerfectMatchings.HollomSwap;

internal sealed class HollomSwapQuestionDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/PerfectMatchings/HollomSwap/Question.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/EdgeLabeling/hollom2025balanced");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Hollom Question 4.1 on strict swap maxima", H("Hollom Question 4.1 on strict swap maxima"),
        Blocks(
            Paragraph(Text("Lawrence Hollom asks for the maximum strict local score in arXiv:2410.07993v1, Question 4.1, and journal Question 12, DOI 10.37236/13491. The complete graph has 2kn vertices for positive k and n. The score is the unscaled sum of the absolute deviations from n. Each of the two alternate pairings on every two distinct matched edges must strictly increase the score. At k = n = 1 the swap condition is vacuous.")),
            Describe.Lean(DescribeId.Create("result"), DeclarationHandle.Create(Prefix + "result"),
                H("Exact strict swap maxima and sharp gap"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source), Blocks(
                    Paragraph(Text("For every positive k and n, every finite vertex type of cardinality 2kn, and every k-colouring, a strict perfect matching M has score at most zero when k is at most two and at most two otherwise. For each positive k some positive n and a strict perfect matching on Fin m times Bool, with m equal to kn, attain this bound. The three-colour witness uses n equal to two. The other unrestricted witnesses use n equal to one.")),
                    Paragraph(Text("For the same colouring and target as M there is a perfect matching N of minimum score among all perfect matchings. The score of M minus the score of N lies between zero and two, inclusive.")),
                    Paragraph(Text("With the additional hypothesis that each colour occurs on n(2kn − 1) host edges, every strict perfect matching has score at most zero when k is at most three and at most two otherwise. For each positive k, a balanced colouring and a strict perfect matching on Fin m times Bool with m equal to kn attain this bound at some positive n. The four-colour witness uses n equal to two. The other balanced witnesses use n equal to one.")),
                    Paragraph(Text("For every k at least five, a single balanced k-colouring on Fin k times Bool at target one has a strict perfect matching of score two and a perfect matching of score zero. Zero is the global minimum, so the gap of two is attained in every such palette."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("hollom-2025-strict-swap-maxima"),
                    ResolutionKind.Proved))),
        []));
}
