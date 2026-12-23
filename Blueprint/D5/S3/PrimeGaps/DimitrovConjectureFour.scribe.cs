using StrataLint.Engine;
using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.PrimeGaps;

internal sealed class DimitrovConjectureFourDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/PrimeGaps/DimitrovConjectureFour";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/PrimeGaps/dimitrov2024inequalities");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Every sufficiently high square-index window of the stated size contains a counterexample to Dimitrov's prime-counting Hölder inequality.",
        H("Dimitrov's prime-counting Hölder conjecture"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("dimitrov-prime-count"),
                DeclarationHandle.Create(Module + ".primeCount"),
                H("Inclusive prime count at a real cutoff"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "The function counts primes at most the real cutoff by applying the natural prime count to its natural floor."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("dimitrov-conjecture-four-claim"),
                DeclarationHandle.Create(Module + ".claim"),
                H("Conjecture 4"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text(
                    "For every real pair p, q greater than one with reciprocal sum one, the claim asks for a natural threshold. "
                    + "The threshold may depend on the pair. At all real inputs x and y at least that threshold, "
                    + "the prime count at their product is bounded above by the product of the counts at x to the power p "
                    + "and y to the power q, raised to their respective reciprocal exponents."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("dimitrov-conjecture-four-refuted"),
                DeclarationHandle.Create(Module + ".result"),
                H("Counterexamples above every threshold at p = q = 2"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "For every natural N at least two, there is a square index n strictly between N and 16N "
                        + "where the squared count at n² − 1 exceeds the product of the counts at (n − 1)² and (n + 1)².")),
                    Paragraph(Text(
                        "Bertrand's postulate gives a strict increase between two square cutoffs. "
                        + "If every center in the window obeyed the proposed inequality, the integer increments after "
                        + "that first increase would grow by at least one per step. The same local inequalities order "
                        + "consecutive ratios, giving a midpoint upper bound that contradicts this quadratic growth.")),
                    Paragraph(Text(
                        "At a proposed threshold T choose N as the maximum of 2 and T. Take the inputs n − 1 and n + 1. "
                        + "Their product is n² − 1, and taking square roots gives the strict reverse inequality at p = q = 2. "
                        + "These natural witnesses also settle the integer-input reading of the source."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("dimitrov-2404-17165-conjecture-4"),
                    ResolutionKind.Refuted))),
        anchors: [Anchor.ParseCanonical("lit/dimitrov2024inequalities")]));
}
