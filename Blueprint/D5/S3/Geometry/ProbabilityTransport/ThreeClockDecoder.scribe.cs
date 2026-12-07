using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.ProbabilityTransport;

internal sealed class ThreeClockDecoderDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Geometry/ProbabilityTransport/ThreeClockDecoder.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Fifty-four specified first-prime settings reconstruct a three-clock table with known margins.",
        H("Explicit stable measurements of a three-clock table"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("stable-pair"),
                DeclarationHandle.Create(Prefix + "stable_pair"),
                H("Cellwise separation at the 54 selected settings"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "The three rate coordinates take values 3/4 + a/1024 with a equal to "
                            + "-6, -1, 1, or 6. Durations have ratio 2:4:13. Order the 64 rate "
                            + "jumps log(2)/s increasingly. Take jumps 2 through 63 and omit "
                            + "6, 16, 26, 28, 31, 32, 41, and 48.")),
                    Paragraph(Text(
                        "For two real tables with equal total mass and equal one-coordinate margins, "
                            + "their maximum cellwise difference is bounded by 600000 times the "
                            + "largest difference of the 54 means. The margins are represented by "
                            + "total mass and the nine nonbase marginal entries.")),
                    Paragraph(Text(
                        "A rational cubic approximation bounds the first-prime coefficients. "
                            + "The kernel checks each rational rounding enclosure and computes "
                            + "integer row sums for both parts of an approximate inverse. "
                            + "On a table difference the known marginal part vanishes. The "
                            + "remaining residual has operator norm at most 1/100, and the "
                            + "decoder on the measured means has norm at most 575000."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("stable-reconstruction"),
                DeclarationHandle.Create(Prefix + "stable_reconstruction"),
                H("Unique bounded-error affine reconstruction"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "A basis of 54 free cells expands into balanced changes of the full "
                            + "table. The 54 means induce an injective linear map on these "
                            + "coordinates. Its domain and target have equal finite dimension, "
                            + "so any vector of observed means has a unique fit with the original "
                            + "margins. Errors at most epsilon in the means yield errors "
                            + "at most 600000 times epsilon in each fitted cell.")),
                    Paragraph(Text(
                        "The affine fit allows signed cells. In the first-prime application "
                            + "all means describe the same preparation, the three legs share "
                            + "an independent ordinate, and the calibrated background is "
                            + "subtracted. The frozen theorem D5/S3/Zeros/GRH.riemannHypothesis "
                            + "places the nontrivial zeros at 1/2 + i gamma for the phase reduction. "
                            + "Finite-shot acquisition requires additional assumptions."))),
                DescribeRole.Theorem))));
}
