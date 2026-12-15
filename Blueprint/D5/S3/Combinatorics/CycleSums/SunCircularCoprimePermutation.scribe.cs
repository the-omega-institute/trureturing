using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.CycleSums;

internal sealed class SunCircularCoprimePermutationDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/CycleSums/SunCircularCoprimePermutation";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/PermutationPatterns/sun2013additive");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader(Module,
            "Every permitted size has a circular permutation with fixed endpoints and adjacent "
                + "sums coprime to both neighbouring moduli.",
            "evidence-not-specified-by-formal-manifest"),
        H("Sun’s Circular Coprime Permutation Conjecture"),
        Blocks(
            Describe.Lean(DescribeId.Create("conjecture-3-9"),
                DeclarationHandle.Create(Module + ".result"),
                H("Conjecture 3.9 of Zhi-Wei Sun"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "For every positive integer n other than 2 and 4, there is a permutation "
                        + "of 0 through n with first label 0 and last label n. Each of its n + 1 "
                        + "cyclic adjacent sums is coprime to both n − 1 and n + 1. The equivalence "
                        + "on Fin (n + 1) lists every label exactly once, and finRotate includes "
                        + "the edge from the last position to the first.")),
                    Paragraph(Text(
                        "For n = 1, the permutation (0, 1) gives two sums of 1, coprime to 0 and 2. "
                        + "For larger odd n, the proof follows Sun’s two alternating constructions "
                        + "in Remark 3.9(ii). The first applies when 3 does not divide n + 1. "
                        + "In the remaining odd class, 3 does not divide n − 1 and the second applies.")),
                    Paragraph(Text(
                        "For even n, the repository construction starts from six paths at "
                        + "n = 6, 8, 10, 12, 14, 16. To extend from n to N = n + 12, shift every "
                        + "old label by six and insert the remaining labels at the two ends. "
                        + "The interior offsets of adjacent sums from N stay in {−3, −2, 0, 3}, "
                        + "with +2 allowed when N is divisible by three. When n is 2 modulo 3, "
                        + "reverse the path and complement each label to exchange the signs of "
                        + "the offsets while preserving the endpoints. The resulting sums are "
                        + "coprime to both moduli, and the closing sum is n.")),
                    Paragraph(Text(
                        "The claim uses the moduli n ± 1 from Conjecture 3.9. Remark 3.9(i) "
                        + "separately asks about 2n ± 1. "
                        + "[Conjecture and Remark 3.9](https://arxiv.org/pdf/1309.1679v9#page=12) · "
                        + "[Problem dossier](../../../../../Problems/sun-2013-circular-coprime-permutation.md)"))),
                DescribeRole.Theorem, openProblemResolutionClaim: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("sun-2013-circular-coprime-permutation"),
                    ResolutionKind.Proved)))));
}
