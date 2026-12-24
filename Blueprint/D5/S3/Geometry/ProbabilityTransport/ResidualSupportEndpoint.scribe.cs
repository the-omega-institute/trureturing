using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.ProbabilityTransport;

internal sealed class ResidualSupportEndpointDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/Geometry/ProbabilityTransport/ResidualSupportEndpoint";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The essential support endpoint classifies minima that survive a positive error budget.",
        H("Residual robustness at a bounded support endpoint"),
        Blocks(Describe.Lean(
            DescribeId.Create("stable-iff-endpoint-atom"),
            DeclarationHandle.Create(Gid + ".stable_iff_endpoint_atom"),
            H("The reciprocal-weighted endpoint atom gives the exact budget"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text(
                    "Fix a finite carrier measure on a ray bounded away from zero and a closed band "
                    + "whose upper ray has zero mass. The integrable density is nonnegative on the "
                    + "open band. The essential upper endpoint s bounds the carrier almost everywhere, "
                    + "and every open ray starting below s has positive carrier mass.")),
                Paragraph(Text(
                    "For a strictly positive reciprocal error budget, every threshold survives if s "
                    + "lies at or below the left band endpoint. Otherwise a threshold survives all "
                    + "signed integrable errors within the budget exactly when the threshold lies at "
                    + "or above s and the budget is at most the integral of g(w)/w over the singleton "
                    + "at s. Equality with that budget is allowed.")),
                Paragraph(Text(
                    "The absolute hinge difference is continuous and nondecreasing in w. Its "
                    + "essential supremum equals its value at s, which replaces each threshold by "
                    + "its minimum with s. Below s a larger threshold gives a strictly positive "
                    + "error allowance against a nonincreasing unperturbed residual. At and above s, "
                    + "the remaining comparisons are the minimum test at the right endpoint of a "
                    + "tilted stop-loss objective. The closed weighted tail at s consists of its "
                    + "atom. When s equals the right band endpoint, that atom has zero mass."))),
            DescribeRole.Theorem))));
}
