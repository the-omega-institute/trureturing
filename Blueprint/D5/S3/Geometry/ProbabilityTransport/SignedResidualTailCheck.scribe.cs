using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.ProbabilityTransport;

internal sealed class SignedResidualTailCheckDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/Geometry/ProbabilityTransport/SignedResidualTailCheck";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Two thresholds give the exact absolute tail test for a residual with one sign split.",
        H("Two thresholds for the fixed signed residual"),
        Blocks(Describe.Lean(
            DescribeId.Create("signed-tail-crossing-two-tests"),
            DeclarationHandle.Create(Gid + ".signed_tail_crossing_two_tests"),
            H("A sign split reduces the tail tolerance to two tests"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text(
                    "Let 0 < c ≤ a. The measure Q is carried by [c,∞), and the integrable "
                    + "residual density is Q-almost everywhere nonnegative on [c,a] "
                    + "and nonpositive on (a,∞). "
                    + "Let ρ be the restriction of Q to [c,a] weighted by g(w)/w. "
                    + "Let b be the integral of −g(w)/w on (a,∞).")),
                Paragraph(Text(
                    "The residual is the stop-loss integral of ρ plus an affine term of "
                    + "slope b on [c,a]. There is a minimizing q in [c,a] with open tail "
                    + "mass at most b. Unless q = c, its closed tail has mass at least b. "
                    + "These inequalities include atoms at q and a possible boundary minimum.")),
                Paragraph(Text(
                    "From a onward the low part contributes zero, and the high part gives "
                    + "a nonpositive residual bounded below by its value at a. On [c,a], "
                    + "convexity bounds the residual above by the maximum of its endpoints. "
                    + "The selected q therefore minimizes the residual over all t ≥ c. "
                    + "Thus for a nonnegative tolerance ε, the absolute residual is bounded "
                    + "by ε at every threshold from c onward exactly when the residual "
                    + "at c and the negative residual at q are both bounded by ε."))),
            DescribeRole.Theorem))));
}
