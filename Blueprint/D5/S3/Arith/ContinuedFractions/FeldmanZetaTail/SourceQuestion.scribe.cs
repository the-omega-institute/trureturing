using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.ContinuedFractions.FeldmanZetaTail;

internal sealed class SourceQuestionDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Arith/ContinuedFractions/FeldmanZetaTail/SourceQuestion";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/Asymptotics/feldman2026anomalous");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The actual partial quotients of the half-tail square root include the two smallest Pell indices.",
        H("Feldman’s zeta-tail continued fraction and Pell indices"),
        Blocks(
            Paragraph(Text("Equations (11) and (12) of arXiv v1 give the formal continued-fraction pattern for "
                + "g(N) = √((ζ(3) − S_N)/2), with S_N the sum of the first N reciprocal cubes. Section 6.3(1) "
                + "asks whether the first two actual positive-index partial quotients at N_k = (Q(2k + 1) − 1)/2 are Q(2k + 1) and 2Q(2k + 1) for every k ≥ 1. "
                + "https://arxiv.org/html/2607.04077v1#S6.I2.i1")),
            Paragraph(Text("In Feldman’s Lean archive v1.1, ZetaPell.prop_gcf proves the first two actual "
                + "reciprocal-and-floor quotients at Pell indices for k ≥ 3 (N_k ≥ 119). The k ≥ 1 version with "
                + "sorry appears in a block comment. The archive’s phiEM_lt_Rtail and Rtail_upper already imply "
                + "the floors at k = 1 and k = 2 (N = 3 and N = 20) by the finite rational comparisons in the literature note. "
                + "The proof here uses a uniform elementary enclosure and gives the actual Mathlib stream, "
                + "including the third floor in the general prefix theorem. Historical priority is unverified. "
                + "https://doi.org/10.5281/zenodo.21970026 "
                + "https://github.com/DavidVFeldman/zeta3-pell-cf/blob/bbfb6e1505509624c93bbfccfe687f55e08f973a/RequestProject/Main.lean#L2014-L2035")),
            Describe.Lean(
                DescribeId.Create("feldman-half-tail-zeta-three"),
                DeclarationHandle.Create(Module + ".halfTail_eq_zeta_three_sub_sum"),
                H("Identification with the zeta tail"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For every natural N, halfTail(N) equals (ζ(3) − S_N)/2. Lean uses the "
                    + "real part of Mathlib’s complex Riemann zeta value at 3 and sums over 1 ≤ j ≤ N. "
                    + "Splitting the convergent reciprocal-cube series leaves its tail starting at N + 1."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("feldman-zeta-tail-sqrt"), DeclarationHandle.Create(Module + ".zetaTailSqrt"),
                H("The half-tail square root"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("For natural N, zetaTailSqrt(N) is the nonnegative square root of "
                    + "(ζ(3) − S_N)/2, the real input g(N) to the continued-fraction algorithm."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("feldman-zeta-tail-prefix"), DeclarationHandle.Create(Module + ".zeta_tail_prefix"),
                H("The actual prefix at every positive index"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("For every natural N ≥ 2, GenContFract.of applied to g(N) begins "
                        + "[0; 2N + 1, 4N + 2, ⌊(12N + 6)/19⌋]. At N = 1 it begins [0; 3, 6, 1]. "
                        + "The formal third-floor expression in (11) gives zero at N = 1.")),
                    Paragraph(Text("The half-tail identity puts g(N) in the square-root family. The first-index "
                        + "branch splits off half of the reciprocal cubes at indices 2 through 5 and applies "
                        + "the general half-tail bounds at N = 5. This gives 169/1681 < halfTail(1) < 49/484, "
                        + "the values of mobSq(3, x) at x = 2 and x = 1. Continuity puts the complete quotient "
                        + "strictly between 1 and 2. For N ≥ 2 the general rational floor window supplies the "
                        + "third floor. The Möbius prefix theorem computes the head and all three stream entries."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("feldman-pell-index"), DeclarationHandle.Create(Module + ".pellIndex"),
                H("The index from the companion Pell numbers"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("For natural k, pellIndex(k) = (Q(2k + 1) − 1)/2 in natural arithmetic, "
                    + "where the companion Pell sequence starts at Q(0) = Q(1) = 1 and satisfies "
                    + "Q(j + 2) = 2Q(j + 1) + Q(j). All Q(j) are odd, so the division is exact."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("feldman-pell-zeta-tail-prefix"),
                DeclarationHandle.Create(Module + ".pell_zeta_tail_prefix"),
                H("The two actual floors at every Pell index k ≥ 1"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("For every natural k ≥ 1, put q = Q(2k + 1) and N_k = pellIndex(k). "
                        + "The first two actual positive-index partial quotients of g(N_k) are q and 2q. "
                        + "The companion recurrence gives N_k ≥ 3 and 2N_k + 1 = q, so these are the two "
                        + "stream entries of the general prefix theorem and the precise floors asked for in §6.3(1).")),
                    Paragraph(Text("Substituting 12N_k + 6 = 6q into the all-index theorem also gives the head zero "
                        + "and third floor ⌊6q/19⌋ at every Pell index. The two earliest complete prefixes "
                        + "are [0; 7, 14, 2] for k = 1 and [0; 41, 82, 12] for k = 2."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("feldman-2026-zeta-tail-partial-quotients"), ResolutionKind.Proved)))));
}
