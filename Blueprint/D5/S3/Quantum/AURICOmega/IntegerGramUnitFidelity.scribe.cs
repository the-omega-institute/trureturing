using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega;

internal sealed class IntegerGramUnitFidelityDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "How much can two unit-reading rows differ under integer Gram tests?",
        H("Bounded integer Gram weights at unit fidelity"),
        Blocks(
            Describe.Lean(DescribeId.Create("integer-gram-reading-region"),
                DeclarationHandle.Create(
                    "D5/S3/Quantum/AURICOmega/IntegerGramUnitFidelity.integer_gram_nonneg_iff"),
                H("The feasible region for two observed readings"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Fix a positive integer B. Let a and b be the two readings "
                        + "from a third point to a unit-reading pair in a symmetric three-point "
                        + "kernel with unit diagonal. Both readings lie in the rational unit "
                        + "interval. Put d = |a − b| and y = min(a, b). The Gram form is "
                        + "nonnegative for all integer vectors whose coordinates have absolute "
                        + "value at most B exactly when 2 B d ≤ 1 and B d ≤ 1 − y.")),
                    Paragraph(Text("Order the readings so that the first is larger. The vectors "
                        + "(−B, B, 1) and (−B, B − 1, 1) give the two necessary bounds. "
                        + "For the converse write m = p + q and take the last weight r nonnegative "
                        + "by simultaneous negation. The mixed term in the gap is at least "
                        + "−2 r B d. When m is nonnegative the other terms dominate r squared, "
                        + "which is at least r. When m = −n is negative they equal the square of "
                        + "n − r plus 2 r n (1 − y), with n at least one.")),
                    Paragraph(Text("At B = 2 both (1, 3/4) and (1/4, 0) have gap 1/4. "
                        + "The vector (−2, 1, 1) gives −1/2 for the first pair. "
                        + "The second pair satisfies both bounds."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("attainable-integer-gram-gap"),
                DeclarationHandle.Create(
                    "D5/S3/Quantum/AURICOmega/IntegerGramUnitFidelity.exists_integer_gram_gap_iff"),
                H("The closed interval of compatible reading gaps"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Fix a positive integer B and a rational d. A pair of readings "
                        + "passes every bounded integer Gram test and has absolute gap d exactly "
                        + "when 0 ≤ d and 2 B d ≤ 1. Necessity follows from the first bound of "
                        + "the feasible region. Taking the readings to be d and zero meets the "
                        + "second bound and realizes every gap in the interval."))),
                DescribeRole.Theorem)),
        []));
}
