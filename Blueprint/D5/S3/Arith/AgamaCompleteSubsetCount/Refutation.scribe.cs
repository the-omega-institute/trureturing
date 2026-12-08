using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.AgamaCompleteSubsetCount;

internal sealed class AgamaCompleteSubsetCountRefutationDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Arith/AgamaCompleteSubsetCount/Refutation.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Asymptotics/agama2020completesets");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The complete-subset count violates the big-O bound in Agama's Conjecture 4.1.",
        H("Agama's Conjecture 4.1 is false"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("agama-complete-count-conjecture"),
                DeclarationHandle.Create(Prefix + "claim"),
                H("The proposed asymptotic upper bound"),
                StatementSource.FromAuthor(Disp(Seq(F.Id("claim"), Sp, Iff, Sp, Bound()))),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("Conjecture 4.1 (journal p. 823 and arXiv v2 p. 6) takes the "
                    + "count of all complete subsets of {1, …, N}. The filter atTop is on the natural "
                    + "numbers. The count and N are cast to the reals, and both logarithms are natural "
                    + "logarithms."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("agama-complete-count-refutation"),
                DeclarationHandle.Create(Prefix + "result"),
                H("The count exceeds the proposed scale"),
                StatementSource.FromAuthor(Disp(Seq(Neg, Sp, Bound()))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Along N = 4k the complementary-pair lower bound is a middle "
                        + "binomial coefficient. For k at least six, it dominates the fourth binomial "
                        + "coefficient, which is at least k⁴/24. At large N each logarithm is nonnegative "
                        + "and at most N, so the proposed scale is at most N³. Given a positive big-O "
                        + "constant c, take k beyond its eventual threshold and greater than 1536c. "
                        + "The lower and upper estimates contradict each other at N = 4k.")),
                    Paragraph(Text("The classical asymptotic for the number q(m) of partitions into "
                        + "distinct parts (NIST DLMF 26.10.16) also implies that Agama's bound fails. "
                        + "For a distinct partition B of m with at least two parts, double the parts "
                        + "and adjoin 2m. The resulting subset of {1, …, 2m} sums to 4m, and its product "
                        + "is (4m) times 2 raised to |B|−1 times the product of the parts. Removing the "
                        + "unique maximum 2m and halving recovers B, giving C(2m) ≥ q(m)−1. "
                        + "GPT Pro proposed the complementary-pair "
                        + "construction. Historical priority for the complementary-pair bound remains unresolved."))),
                DescribeRole.Theorem,
                openProblemResolutionClaim: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("agama-2020-complete-sets-conjecture-4-1-refutation"),
                    ResolutionKind.Refuted)))));

    private static Formula Bound()
    {
        var n = F.Id("N");
        var x = Call("cast", n, Reals);
        var log = Seq(Log, Sp, Open, x, Close);
        var count = Call("cast", Call("completeCount", n), Reals);
        Formula LambdaOnNaturals(Formula body) =>
            Seq(Lambda, Sp, n, Colon, Naturals, Comma, Sp, body);
        return Call("IsBigO", F.Id("atTop"), LambdaOnNaturals(count),
            LambdaOnNaturals(Seq(x, Sp, Cdot, Sp, log, Sp, Cdot, Sp, Log, Sp, Open, log, Close)));
    }

    private static readonly Formula Reals = Seq(Mathbb, Grp(F.Id("R")));
    private static readonly Formula Naturals = Seq(Mathbb, Grp(F.Id("N")));
}
