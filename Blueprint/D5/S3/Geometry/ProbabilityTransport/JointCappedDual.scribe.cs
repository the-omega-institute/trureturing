using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.ProbabilityTransport;

internal sealed class JointCappedDualDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/Geometry/ProbabilityTransport/JointCappedDual";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A finite two-moment pairing with baseline caps and an absolute-cost budget has an attained affine dual.",
        H("An attained affine dual for capped two-moment loss"),
        Blocks(Describe.Lean(
            DescribeId.Create("exists-primal-affine-dual"),
            DeclarationHandle.Create(Gid + ".exists_primal_affine_dual"),
            H("Equal attained primal and dual values"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text(
                    "On a finite family of real times with arbitrary real readouts, "
                    + "take nonnegative baseline masses and a nonnegative budget. A signed "
                    + "perturbation preserves both moments, leaves each mass nonnegative, "
                    + "and has absolute cost bounded by the budget. Its maximum readout "
                    + "pairing equals an attained dual minimum.")),
                Paragraph(Text(
                    "Subtract an affine function of time from the readout. The resulting "
                    + "residual at every site must be at most a common nonnegative multiplier. "
                    + "The objective is the multiplier times the budget plus a sum of "
                    + "baseline-weighted penalties. At each site the penalty per unit mass "
                    + "is the positive part of minus the residual minus the multiplier.")),
                Paragraph(Text(
                    "Split each signed coordinate into positive and negative parts to "
                    + "use finite linear-programming duality. In the lifted dual, the "
                    + "baseline multipliers are minimized independently at the positive "
                    + "parts. The matching objective values and the pointwise upper bound "
                    + "prove both attainment claims. The proof allows repeated times."))),
            DescribeRole.Theorem))));
}
