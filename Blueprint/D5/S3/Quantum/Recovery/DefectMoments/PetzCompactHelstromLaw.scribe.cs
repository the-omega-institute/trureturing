using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Recovery.DefectMoments;

internal sealed class PetzCompactHelstromLawDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Recovery/DefectMoments/PetzCompactHelstromLaw";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The compact Helstrom measure.",
        H("The compact Helstrom measure"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("integral-compacthelstrommeasure"),
                DeclarationHandle.Create(Module + ".integral_compactHelstromMeasure"),
                H("Continuous tests of the compact measure"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                        "For arbitrary finite index types, let T be a positive trace-preserving complex-linear matrix map and R and "
                        + "X positive semidefinite endpoints. For every real B, push the density H(u) du on [0,B] to [0,1] by clipping "
                        + "u/B to [0,1]. Here H(u) is the positive-part trace difference for the endpoint pair before and after T. For "
                        + "each continuous real f on [0,1], its integral against this measure equals the integral of H(u) times f at "
                        + "the clipped threshold over [0,B]."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("integral-resolvent-eq-affineumegakiloss-of-interior"),
                DeclarationHandle.Create(Module + ".integral_resolvent_eq_affineUmegakiLoss_of_interior"),
                H("Resolvent of the compact Helstrom measure"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                        "For the same T and endpoints, assume 1≤B and R≤B X. For every 0<t<1 the compact measure tested against "
                        + "x↦(1+t B x/(1−t))⁻¹ equals (1−t)/t² times the real trace-log loss of (1−t)X+tR relative to X under T. "
                        + "Positivity and domination supply the joint and output support inclusions and truncate the gap integral at "
                        + "B."))),
                DescribeRole.Theorem))));
}
