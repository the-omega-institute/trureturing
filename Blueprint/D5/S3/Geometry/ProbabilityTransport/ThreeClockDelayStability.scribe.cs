using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.ProbabilityTransport;

internal sealed class ThreeClockDelayStabilityDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Geometry/ProbabilityTransport/ThreeClockDelayStability.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The 55-command design admits error bounds for a common delay and a table with known margins. "
            + "The delay bound scales inversely with the mass of the highest-rate cell.",
        H("Stability of the shared-delay schedule"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("fixed-schedule-stability"),
                DeclarationHandle.Create(Prefix + "fixed_schedule_stability"),
                H("Joint error bounds"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Use the same 55 commands as the exact identification theorem. Both offsets have "
                            + "magnitude at most 10 to the power -10. The tables have equal margins. "
                            + "The first table has highest-rate mass at least a positive number mu, and "
                            + "the second table is a probability table. If each pair of modeled means "
                            + "differs by at most eta, the absolute offset difference is at most "
                            + "80 eta divided by mu. The largest cellwise difference is at most "
                            + "620000 times the sum of eta and 160 eta divided by mu.")),
                    Paragraph(Text(
                        "Multiply the two early mean differences by the opposite hyperbolic sine "
                            + "factors for the second offset and subtract. The second table's top mass "
                            + "cancels. The determinant factors into the hyperbolic sines of the "
                            + "command separation and the offset difference, both scaled by the top "
                            + "rate. Lower bounds on the gain and command separation control the "
                            + "offset. The same-offset inverse estimate follows from the fixed-margin "
                            + "decoder and the perturbation bound. Aligning the second table's offset "
                            + "changes each of its remaining means by at most twice the offset difference."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("small-top-mass-delay-ambiguity"),
                DeclarationHandle.Create(Prefix + "small_top_mass_delay_ambiguity"),
                H("Loss of delay sensitivity at small highest-rate mass"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "There are two fixed distinct admissible offsets. For each positive mu at most "
                            + "one sixty-fourth, two strictly positive probability tables with uniform "
                            + "one-coordinate margins and highest-rate mass mu give 55 pairs of means "
                            + "whose absolute differences are at most 128 mu times the offset separation.")),
                    Paragraph(Text(
                        "Average two rectangle moves from the uniform table to remove only the top "
                            + "cell while preserving the margins. At the other offset, fit the 54 main "
                            + "means and the ten margins by inverting their stacked linear system. The "
                            + "first main mean forces the fitted top mass to be zero. The inverse estimate "
                            + "preserves positivity of the other cells, and the extra early mean vanishes "
                            + "for both tables. Mix each table with uniform mass of weight 64 mu. The "
                            + "matched parts cancel, leaving only the response of the common uniform "
                            + "component to the offset difference.")),
                    Paragraph(Text(
                        "These estimates concern the specified schedule and deterministic discrepancies "
                            + "in model population means. In the first-prime interpretation, the frozen "
                            + "D5/S3/Zeros/GRH.riemannHypothesis places the nontrivial zeros on the critical "
                            + "line in the phase reduction. The model uses a calibrated background and a "
                            + "common zero ordinate independent of the full rate triple within one "
                            + "preparation. Finite-trial sampling and other schedules remain open here."))),
                DescribeRole.Theorem))));
}
