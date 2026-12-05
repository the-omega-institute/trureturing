using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.RationalPreparation;

internal sealed class Klein64CoherenceNumeratorDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The full prime powers in a reduced retention numerator determine which horizontal entries occur in two-coordinate pure preparations.",
        H("Coherence numerators at the least matrix denominator"),
        Blocks(Describe.Lean(
            DescribeId.Create("klein64-coherence-numerator"),
            DeclarationHandle.Create("D5/S3/Quantum/AURICOmega/RationalPreparation/Klein64CoherenceNumerator.coherence_numerator_iff"),
            H("Attained signed coherences"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text(
                    "Let r be rational and n nonnegative, with r raised to the power n+1 equal to a positive reduced fraction p/q. "
                    + "Give each sheet two rational amplitudes, extend the rows by two zeros, and divide their combined outer product by its trace. "
                    + "For the actual output after n+1 steps, let M be the least positive integer clearing all eight-by-eight matrix entries. "
                    + "For either the open or the closed ellipse, and above any prescribed height bound, a signed coherence a = MX/8 occurs "
                    + "exactly when −1 has a square root modulo (p/gcd(p,|a|))². Equivalently, each prime dividing p that is 2 or 3 modulo 4 "
                    + "must divide |a| to at least its full exponent in p. The criterion includes a = 0 and either sign. "
                    + "The contraction regime is 0 < p/q ≤ 1. The algebraic statement also holds for positive effective retentions above one.")),
                Paragraph(Text(
                    "The normalized two-row Gram determinant is the square of the oriented area divided by the squared trace. "
                    + "Clearing the two diagonals and the coherence gives integers s, t and a. The determinant identity yields "
                    + "(aq)² + C² = p²st for an integer C. Cancelling the squared gcd and using coprimality gives the congruence. "
                    + "Primes congruent to one modulo four admit a root at every power, and the Chinese remainder theorem combines them.")),
                Paragraph(Text(
                    "Conversely choose C in a suitable congruence class large enough that t = ((aq)² + C²)/p² exceeds the requested bound. "
                    + "The two rows (p,0) and (aq,C) realize X = 2a/(1+t) and Z = (1−t)/(1+t) after contraction and, when needed, a sheet swap. "
                    + "Taking C positive puts the point in the open ellipse. The first output diagonal is exactly 1/(4(1+t)), "
                    + "and 4(1+t) clears every entry, proving leastness. At retention 180/181 the required nonsplit part is 36, "
                    + "so both 36 and −36 occur while 18 and 12 do not."))),
            DescribeRole.Theorem))));
}
