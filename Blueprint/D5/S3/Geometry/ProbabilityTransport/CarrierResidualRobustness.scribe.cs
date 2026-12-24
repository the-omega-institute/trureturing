using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.ProbabilityTransport;

internal sealed class CarrierResidualRobustnessDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/Geometry/ProbabilityTransport/CarrierResidualRobustness";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A sharp error bound for each competing threshold on a fixed carrier.",
        H("Exact robustness of a residual minimum on a finite carrier"),
        Blocks(Describe.Lean(
            DescribeId.Create("stable-iff-essential-gap"),
            DeclarationHandle.Create(Gid + ".stable_iff_essential_gap"),
            H("An essential-supremum test for preserving a minimum"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text(
                    "Fix a finite carrier measure on a ray bounded away from zero. "
                    + "For a competing threshold t, consider the absolute difference of the positive "
                    + "parts of w minus t and w minus the proposed threshold q. The essential "
                    + "supremum of this difference on the carrier is finite.")),
                Paragraph(Text(
                    "The threshold q remains a minimum for every signed integrable density error "
                    + "whose reciprocal norm is at most the budget exactly when every residual "
                    + "difference from q to t covers the budget times that essential supremum.")),
                Paragraph(Text(
                    "The essential supremum bounds the change of each residual difference. "
                    + "To prove necessity, choose a level below it and concentrate signed density "
                    + "on the corresponding positive-measure set. Reciprocal normalization "
                    + "gives the entire budget on this set. The sign of the perturbation "
                    + "is chosen according to the order of q and t."))),
            DescribeRole.Theorem))));
}
