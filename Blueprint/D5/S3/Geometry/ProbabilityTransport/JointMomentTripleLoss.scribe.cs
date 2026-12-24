using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.ProbabilityTransport;

internal sealed class JointMomentTripleLossDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/Geometry/ProbabilityTransport/JointMomentTripleLoss";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A three-point interpolation defect determines the loss under two conserved moments.",
        H("Sharp loss under two conserved moments"),
        Blocks(Describe.Lean(
            DescribeId.Create("exact-two-moment-loss"),
            DeclarationHandle.Create(Gid + ".exact_two_moment_loss"),
            H("An attaining triple on a finite carrier"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text(
                    "Fix a finite set of real times and a real readout F there. The input "
                    + "weights have sum zero, time-weighted sum zero, and sum of absolute "
                    + "values at most a nonnegative budget. The greatest pairing with F is "
                    + "the budget times the largest half interpolation error over all "
                    + "ordered triples, including zero in the maximum.")),
                Paragraph(Text(
                    "At each time the admissible affine coefficients form a strip. A "
                    + "three-point fit shifts the line through the outer points by half "
                    + "the middle defect. Helly's theorem gives one fit for the whole "
                    + "finite set. Subtracting the fit leaves the pairing unchanged.")),
                Paragraph(Text(
                    "A maximizing triple gives signed weights proportional to the two "
                    + "adjacent spacings and the negative total spacing. They cancel both "
                    + "moments. Scaling by the budget and choosing the sign attains the "
                    + "bound. A zero maximum is attained by the zero weights."))),
            DescribeRole.Theorem))));
}
