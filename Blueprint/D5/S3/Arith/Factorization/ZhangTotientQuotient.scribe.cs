using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.Factorization;

internal sealed class ZhangTotientQuotientDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Arith/Factorization/ZhangTotientQuotient.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Weil/zhang2025representation");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Every positive rational is the quotient of a cubed totient of a square and a fifth-powered totient of a square.",
        H("Totient quotients of squares"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("nested-prime-support"),
                DeclarationHandle.Create(Owner + "representWithNestedSupport"),
                H("Representation with nested prime support"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "For a positive rational q, descending through the primes determines the exclusive numerator support from the parity of the signed valuations. A prime contributes its own valuation and can affect only smaller primes through its predecessor.")),
                    Paragraph(Text(
                        "For each exclusive prime, the Chinese remainder theorem supplies a reduced class whose predecessor valuations give the corresponding unit vector modulo three. The dyadic progression theorem supplies two primes in each of these classes at a common cutoff. Every prime dividing a selected predecessor is below the cutoff, so the common support is closed together with the exclusive support.")),
                    Paragraph(Text(
                        "The residual exponent at an exclusive prime is an odd multiple of three and at least three. At a common prime the residual is even, and the positive solutions of the corresponding linear equation supply both witness exponents. Matching the valuations yields the rational equality with every denominator prime also dividing the numerator witness."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("question-3-1"),
                DeclarationHandle.Create(Owner + "result"),
                H("Zhang–Chen–Li–Yuan Question 3.1"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "For every rational q greater than zero, there are positive integers m and n such that q equals the cube of Euler's totient of m squared divided by the fifth power of Euler's totient of n squared. The witnesses are supplied by the nested-support theorem."))),
                DescribeRole.Theorem,
                openProblemResolutionClaim: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("zhang-chen-li-yuan-2025-totient-question-3-1"),
                    ResolutionKind.Proved))),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(
                "D5/S3/Weil/PrimeNumberTheorem/DyadicProgressionPrimes"))
        ]));
}
