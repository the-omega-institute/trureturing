using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse;

internal sealed class RadialShellDocument : IScribeDocumentDefinition
{
    private const string Module =
        "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/RadialShell";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Weighted radial shells",
        H("Weighted radial shells"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("normalized-clipped-quadratic-shell-tendsto"),
                DeclarationHandle.Create(Module + ".normalized_clipped_quadratic_shell_tendsto"),
                H("A shrinking shell with a cap constraint"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("The radial energy and its derivative converge uniformly to r² and 2r on a bounded interval. At a positive limiting level a, both ends of the shell tend to √a. A cap inequality that is strict at √a eventually includes or excludes the entire shell.")),
                    Paragraph(Text("Divide the shell integral by the spacing parameter. Its limit is the weight at √a times the limiting level increment divided by 2√a when the cap includes the shell."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("normalized-clipped-quadratic-shell-le"),
                DeclarationHandle.Create(Module + ".normalized_clipped_quadratic_shell_le"),
                H("Uniform bound for the clipped shell"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Near a positive limiting level a, the lower radial slope bounds the diameter of any clipped shell by the level separation divided by that slope. A uniform bound on its weight then bounds the normalized integral."))),
                DescribeRole.Theorem))));
}
