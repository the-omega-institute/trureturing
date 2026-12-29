using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.PrimitiveRoot.SmallPrimes;

internal sealed class SmallPrimeCheckerDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Arith/PrimitiveRoot/SmallPrimes/Checker.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Kernel certificates for small prime primitive roots",
        H("Kernel certificates for small prime primitive roots"), Blocks(
            Describe.Lean(DescribeId.Create("small-prime-slot-soundness"),
                DeclarationHandle.Create(Prefix + "checkPrime_sound"),
                H("Soundness of a primitive-root slot"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(
                    "A successful checkPrime certificate supplies a prime q below p whose " +
                    "multiplicative order in ZMod p is exactly p−1. Primality of q and its " +
                    "factors follows by induction on shared finite certificate trees. No " +
                    "primality assumption on p is needed for this order statement.")),
                Paragraph(Text(
                    "Repeated division ending at one proves that every prime divisor of " +
                    "p−1 occurs among the supplied prime factors. Modular repeated squaring " +
                    "computes a returning power and excludes the exponent (p−1)/l for every " +
                    "such factor l. Mathlib orderOf_eq_of_pow_and_pow_div_prime then gives " +
                    "the exact order. The modular exponentiation recursion is structural; " +
                    "its residual branch preserves exactness even when fuel is exhausted."))),
                DescribeRole.Theorem))));
}
