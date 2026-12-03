using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.ProbabilityTransport;

internal sealed class ThreeClockDelayDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Geometry/ProbabilityTransport/ThreeClockDelay.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Fifty-five fixed population means identify a table with known margins and a shared delay "
            + "offset of magnitude at most 10 to the power -10 when the highest-rate cell is positive.",
        H("Three-clock observations with an unknown delay origin"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("adaptive-readings-with-delay-not-injective"),
                DeclarationHandle.Create(Prefix + "adaptive_readings_with_delay_not_injective"),
                H("Local ambiguity with at most 54 adaptive readings"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "A command adds one common delay offset before applying the first-prime response. "
                            + "For every strictly positive real table and every offset in a closed "
                            + "symmetric interval of positive radius, any deterministic protocol "
                            + "with at most 54 exact means admits a distinct pair arbitrarily close "
                            + "to the original pair. The new table stays positive, keeps the same "
                            + "margins, and gives the same transcript. Both offsets belong to the "
                            + "prescribed interval, including when the original offset is at an endpoint.")),
                    Paragraph(Text(
                        "Fix the commands along the observed history. Include the ten known "
                            + "marginal rows in a square system with 64 columns. If the system is "
                            + "singular, a small kernel perturbation moves the table at the original "
                            + "offset. If the system is invertible, moving the offset and solving "
                            + "the nearby system gives a continuous positive fit. In both cases "
                            + "the matched means reproduce the fixed history by induction."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("fixed-schedule-identifies"),
                DeclarationHandle.Create(Prefix + "fixed_schedule_identifies"),
                H("Identification from 55 specified commands"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Take the 54 commands of the known-delay schedule, move its first command "
                            + "earlier by 2 times 10 to the power -10, and add the midpoint between "
                            + "the first two rate jumps. Assume the common offset has magnitude at "
                            + "most 10 to the power -10. For two real tables with equal margins "
                            + "and positive entries in the highest-rate cell, agreement at every "
                            + "command implies equality of the tables and their offsets.")),
                    Paragraph(Text(
                        "At both early commands only the highest-rate cell contributes. Expanding "
                            + "the hyperbolic sine gives two equations in the top mass times the "
                            + "positive and negative offset exponentials. The determinant is nonzero "
                            + "because the commands differ. Positivity of the top mass then "
                            + "determines the offset. At this offset, the perturbation of the "
                            + "54-row observation matrix is small enough for the known-delay "
                            + "fixed-margin estimate to ensure uniqueness.")),
                    Paragraph(Text(
                        "The spectral interpretation uses one preparation, one common zero "
                            + "ordinate independent of the entire rate triple, and population means "
                            + "with the calibrated background subtracted. The frozen theorem "
                            + "D5/S3/Zeros/GRH.riemannHypothesis places the nontrivial zeros on "
                            + "the critical line for the phase reduction. Joint noise stability "
                            + "and finite-shot acquisition require further estimates."))),
                DescribeRole.Theorem))));
}
