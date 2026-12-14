using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.Tetration;

internal sealed class RipaDiPietroSquarefreeTetrationInequalityDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Arith/Tetration/RipaDiPietroSquarefreeTetrationInequality.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/Digit/ripa2026tetration");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "For every composite squarefree radix r > 1 and base a > 1 with r ∤ a, the eventual tetration speed of a is at least the minimum of its prime-factor speeds.",
        H("Ripà–Di Pietro’s squarefree radix inequality"),
        Blocks(
            Definition("ripa-speed-at-height", "IsSpeedAt", "Exact speed at a positive height",
                "At height b ≥ 1, consecutive tetrations agree exactly through radix powers "
                    + "n and n + v for the pairs at heights (b − 1, b) and (b, b + 1). "
                    + "Exactness requires congruence at each indicated power and failure at the next power."),
            Definition("ripa-constant-speed", "IsConstantSpeed", "Eventual constant speed",
                "A single positive cutoff suffices for every later height to have speed v. "
                    + "Two such tails intersect, so the value is unique."),
            Definition("ripa-source-speeds", "IsSourceSpeeds", "The base and its prime divisors",
                "The base has eventual speed v and each distinct prime divisor p has eventual speed w(p)."),
            Definition("ripa-squarefree-claim", "claim", "Appendix B, equation (3.4), final branch",
                "For every composite squarefree radix r > 1 and every integer base a > 1 with r ∤ a, "
                    + "the source speeds exist. For every assignment of those speeds, some prime divisor p "
                    + "of a attains the minimum over its distinct prime divisors and has speed at most v. "
                    + "The condition r ∤ a allows common prime divisors."),
            Describe.Lean(
                DescribeId.Create("ripa-squarefree-result"),
                DeclarationHandle.Create(Owner + "result"),
                H("The composite squarefree inequality"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "Adjacent towers stabilize modulo each positive modulus. Induction on the modulus "
                            + "uses prime powers and, on unit branches, descent to the Euler totient. "
                            + "At an odd radix prime q not dividing a, stabilization modulo q − 1 "
                            + "makes the adjacent tower difference divisible by q − 1. Lifting the exponent "
                            + "then gives a constant local increment. At 2 the towers of an odd base are odd, "
                            + "so their differences are even and the even-exponent formula applies.")),
                    Paragraph(Text(
                        "At a prime dividing a, the valuation of an adjacent difference grows with the tower "
                            + "and eventually exceeds every fixed affine function of height. The squarefree radix "
                            + "order is the minimum of the prime orders. Among the affine tails for the remaining "
                            + "primes, a smallest slope with a smallest intercept among ties eventually attains "
                            + "the minimum. This supplies the eventual constant speed for a and for each of its "
                            + "prime divisors, since a composite radix cannot divide a prime.")),
                    Paragraph(Text(
                        "At a unit radix prime attaining the slope for a, every prime divisor of a is also "
                            + "a unit. The local congruence at the smallest prime-factor speed propagates through "
                            + "each prime power in the factorization and their product. The exact power witnesses "
                            + "identify the resulting valuation increments with the source speeds at height b, "
                            + "using adjacent differences starting at b − 1 and b."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("ripa-di-pietro-squarefree-tetration-inequality"), ResolutionKind.Proved)))));

    private static DocumentBlock Definition(string id, string declaration, string heading, string explanation) =>
        Describe.Lean(
            DescribeId.Create(id),
            DeclarationHandle.Create(Owner + declaration),
            H(heading),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromLiterature(Source),
            Blocks(Paragraph(Text(explanation))),
            DescribeRole.Definition);
}
