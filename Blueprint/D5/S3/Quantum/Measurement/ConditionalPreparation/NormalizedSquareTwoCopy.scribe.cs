using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Measurement.ConditionalPreparation;

internal sealed class NormalizedSquareTwoCopyDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A fixed accepted operation on two copies prepares the normalized retained square "
        + "of every real two-level state exactly at zero retention.",
        H("Conditional preparation from two copies"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("physical-two-copy-iff"),
                DeclarationHandle.Create(
                    "D5/S3/Quantum/Measurement/ConditionalPreparation/NormalizedSquareTwoCopy.physical_two_copy_iff"),
                H("The normalized retained square is preparable exactly at zero retention"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let a positive semidefinite real two-level state have diagonal entries p "
                        + "and 1−p and common off-diagonal entry z. For a fixed real retention c, "
                        + "multiply the off-diagonal entries by c, square the matrix, and divide "
                        + "by the trace of the square. A single completely positive, "
                        + "trace-nonincreasing accepted operation with a finite Kraus family can "
                        + "prepare that state from two independent copies of every such input, "
                        + "with positive acceptance probability on each input, exactly when c = 0.")),
                    Paragraph(Text(
                        "The two pure computational inputs fix the accepted outputs on the "
                        + "equal-label basis vectors. Matching the normalized populations at "
                        + "p = 1/3, 1/2, and 2/3 with z = 0 forces the accepted Kraus operators "
                        + "to annihilate the two unequal-label basis vectors. The final two inputs "
                        + "have p = 1/2 and z = ±1/4. Their two-copy matrices agree on the "
                        + "remaining support, so the accepted outputs agree. Their target "
                        + "coherences are opposite and nonzero for c ≠ 0.")),
                    Paragraph(Text(
                        "At c = 0, measure both copies in the computational basis, accept equal "
                        + "labels, and return the matched basis state. The acceptance probability "
                        + "is p²+(1−p)², and the conditional populations are the squared input "
                        + "populations divided by that probability. This statement concerns "
                        + "preparation on acceptance. Virtual two-copy measurements estimate "
                        + "observable expectations from their measurement outcomes."))),
                DescribeRole.Theorem)),
        []));
}
