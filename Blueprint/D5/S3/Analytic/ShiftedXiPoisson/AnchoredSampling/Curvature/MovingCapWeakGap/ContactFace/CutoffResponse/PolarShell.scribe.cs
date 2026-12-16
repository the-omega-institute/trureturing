using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse;

internal sealed class PolarShellDocument : IScribeDocumentDefinition
{
    private const string Module =
        "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/PolarShell";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Planar shells in elliptic polar coordinates",
        H("Planar shells in elliptic polar coordinates"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("normalized-planar-cutoff-shell-tendsto"),
                DeclarationHandle.Create(Module + ".normalized_planar_cutoff_shell_tendsto"),
                H("The normalized planar shell limit"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Scale the two depth coordinates by √H and √D before passing to polar coordinates. The radial Jacobian in the original coordinates is r/(√H√D).")),
                    Paragraph(Text("At a=HD/(H+D) the limiting cap is tangent to the ellipse at one angle. All other angles satisfy the strict cap inequality. The divided radial shell is uniformly bounded, so integration over the angle and the unit threshold parameter gives 16k√a/(G√H) times the level increment."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("normalized-planar-cutoff-shell-rate"),
                DeclarationHandle.Create(Module + ".normalized_planar_cutoff_shell_rate"),
                H("Linear error for a clipped planar shell"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("On the disk Hq₁²+Dq₂²≤R², integrate the planar weight on b₁≤F<b₂ and q₁−q₂≤(x₂−x₁)/d, averaging the slice parameter over [0,1]. Divide the resulting integral by b₂−b₁. The radius bracket, radial slope and weight estimates give an error proportional to e on each fully retained radial interval.")),
                    Paragraph(Text("The band lies at most Bt² above the reference face value p. At a cap crossing the quadratic face growth bound allows a shift of Jt². The crossing point is therefore within normalized tangential distance t√((B+J)/κ) of the face minimizer. The corresponding angular measure is O(t), and t≤e lets the clipped contribution enter the same bound.")),
                    Paragraph(Text("The exact elliptic Jacobian is r/(√H√D). The angular integral of the leading normalized radial density is 16k√a/(G√H), and the conclusion bounds the absolute error by the sum of the explicit radial and angular constants times e."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/RadialShell"))
        ]));
}
