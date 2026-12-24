using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Weil.ZetaTail;

internal sealed class InverseOrdinateSurvivalKernelDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/Weil/ZetaTail/InverseOrdinateSurvivalKernel";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A uniform quadratic approximation to the rescaled first-transition survival kernel.",
        H("First-transition survival in inverse-ordinate coordinates"),
        Blocks(
            Describe.Lean(DescribeId.Create("inverse-ordinate-survival-kernel"),
                DeclarationHandle.Create(Gid + ".scaled_survivalKernel_sub_quadratic_bound"),
                H("Uniform error over the window and all nonnegative thresholds"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "For real a, B, G, A, x and y with a > 0, G ≥ 1, x ∈ [0,A] and y ≥ 0, "
                        + "write w(t) = a√(1 + B²t²/G²). The absolute difference between "
                        + "G² max(1 − w(y)/w(x), 0) and (B²/2) max(x² − y², 0) is at most "
                        + "B⁴A⁴/(2G²). Both terms vanish when y ≥ x.")),
                    Paragraph(Text(
                        "For y ≤ x the square-root ratio can be rationalized. With "
                        + "r(t) = √(1 + B²t²/G²), its scaled survival kernel is "
                        + "B²(x² − y²)/(r(x)(r(x)+r(y))). The denominator lies between 2 "
                        + "and 2(1 + B²x²/G²), which controls the difference of the two weights.")),
                    Paragraph(Text(
                        "For a finite reference measure on [0,A], integrating the error against a "
                        + "measurable signed density bounded in absolute value by Δ multiplies the "
                        + "error bound by at most Δ times the reference mass. For the actual scaled "
                        + "inverse-ordinate law, the strict reference mass estimate at A+1 supplies "
                        + "a uniform large-G mass bound for the closed window. The limiting admissible "
                        + "signed profiles and the optimal recovery coefficient remain open."))),
                DescribeRole.Theorem))));
}
