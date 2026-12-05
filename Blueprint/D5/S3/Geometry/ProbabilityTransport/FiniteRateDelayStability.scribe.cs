using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.ProbabilityTransport;

internal sealed class FiniteRateDelayStabilityDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Geometry/ProbabilityTransport/FiniteRateDelayStability.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A fixed schedule with two settings per distinct positive rate gives uniform recovery "
            + "of a finite probability law and one shared delay offset, including zero cells.",
        H("Uniform stability for finite rate laws"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("uniform-stability-of-gap"),
                DeclarationHandle.Create(Prefix + "uniform_stability_of_gap"),
                H("Two commands in each stable activation interval"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Take a finite list of positive rates. The activation time is "
                            + "log two divided by the rate. For each increasing pair of indices, the "
                            + "activation time difference is at least four times the positive offset "
                            + "radius. This forces the rates to decrease strictly. Use two commands at "
                            + "each activation time plus two and three times the radius. The mean is "
                            + "the mass-weighted clipped hyperbolic-sine response, with gain log two "
                            + "divided by the square root of two. For both offsets in the closed "
                            + "interval of that radius, if all paired mean discrepancies are at most "
                            + "eta, one constant C depending only on the rates and radius bounds both "
                            + "the offset error and every cell error by C times eta. Both tables may "
                            + "have signed entries. The first must have total mass one, which excludes "
                            + "an empty normalized input.")),
                    Paragraph(Text(
                        "A zero radius puts both commands exactly at activation. With one positive "
                            + "rate and both offsets zero, the mass-one table and the zero comparison "
                            + "table then give identical readings. A positive radius separates the "
                            + "commands.")),
                    Paragraph(Text(
                        "The active cells at each command are independent of the allowed offset. "
                            + "Expanding the hyperbolic sine gives a square linear system for the masses "
                            + "multiplied by the positive and negative offset exponentials. It is block "
                            + "lower triangular. Each diagonal block has two rows at distinct times "
                            + "and nonzero determinant. Its inverse bounds the error in both amplitude "
                            + "vectors by the largest error among the measured means.")),
                    Paragraph(Text(
                        "A cell of the first table has at least the reciprocal of the number of cells "
                            + "in probability mass. At this cell, eliminate the second table's mass by "
                            + "multiplying its negative amplitude by the exponential of twice its signed "
                            + "offset rate. The exponential has a uniform positive lower slope on the "
                            + "allowed interval, which bounds the offset gap. At each cell, combine its positive and negative "
                            + "amplitude errors to obtain the mass difference times the sum of the two "
                            + "positive exponentials. That sum has a positive uniform lower bound. One finite "
                            + "constant controls both errors at this fixed rate family and radius."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("exists-uniform-stable-schedule"),
                DeclarationHandle.Create(Prefix + "exists_uniform_stable_schedule"),
                H("A positive common radius exists"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Assume all rates are positive and strictly decrease with their indices. "
                            + "The activation times then strictly increase. Take one fifth of the "
                            + "minimum of one and the activation gaps over increasing index pairs. "
                            + "Including one covers zero or one rate. This radius is "
                            + "positive and the paired commands satisfy the gap hypothesis. With "
                            + "these fixed commands, one constant bounds the offset and every cell "
                            + "error by that constant times the largest mean discrepancy, with "
                            + "the same table and offset assumptions."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("three-clock-uniform-stability"),
                DeclarationHandle.Create(Prefix + "three_clock_uniform_stability"),
                H("A 128-command schedule for the existing three-clock law"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "For the 64 clock rates with duration ratio 2 to 4 to 13, the sorted rates "
                            + "have gaps of at least one divided by 19456. Write each catalogue value "
                            + "as minus six plus five times the low bit plus seven times the high bit. "
                            + "Equality of integer numerators would force all six bit differences "
                            + "to vanish by parity and the bounds on each difference. Since the rates "
                            + "are positive and at most one, the activation gaps are at least log two "
                            + "divided by 19456. "
                            + "The offset radius can therefore be set to 10 to the power -10.")),
                    Paragraph(Text(
                        "Use the 128 specified commands with the original first-prime population "
                            + "means. A single constant times the largest mean discrepancy bounds "
                            + "the offset difference and every cell error when both offsets lie in the "
                            + "allowed interval. The first table has total mass one, and both may have "
                            + "signed or zero entries. This includes all probability tables, even at "
                            + "zero highest-rate mass. The model reads one preparation "
                            + "with a common zero ordinate independent of the complete rate triple "
                            + "and subtracts the calibrated background. The frozen declaration "
                            + "D5/S3/Zeros/GRH.riemannHypothesis puts the nontrivial zeros on the critical "
                            + "line for the phase reduction. The small highest-rate mass example in "
                            + "ThreeClockDelayStability.small_top_mass_delay_ambiguity applies to the "
                            + "specified 55-command schedule, even with fixed uniform margins. The "
                            + "smallest uniformly stable schedule and finite-trial sampling remain open."))),
                DescribeRole.Theorem))));
}
