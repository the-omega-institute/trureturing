using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.Convexity;

internal sealed class PositiveWeightConeCriterionDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Coordinate lifts and a strict lift of their sum characterize strict feasibility at all positive weights.",
        H("A finite test for strict positive-weight feasibility"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("positive-weight-cone-criterion"),
                DeclarationHandle.Create(
                    "D5/S3/Analytic/Convexity/PositiveWeightConeCriterion.forall_pos_lift_iff"),
                H("Strict lifts throughout a positive cone"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Let A be a matrix with finite row and column sets over an "
                        + "ordered field, and let the vectors vᵢ form a nonempty finite family. "
                        + "Every strictly positive weighted sum of the vᵢ has a strictly positive "
                        + "lift through A exactly when the unweighted sum has a strictly positive lift "
                        + "and each vᵢ has a nonnegative lift.")),
                    Paragraph(Text("A Farkas separator for one vᵢ makes the pairing negative when "
                        + "its weight is sufficiently large and all other weights are one. Conversely, "
                        + "multiply the strict lift of the sum by the minimum weight and add the "
                        + "nonnegative lifts of the remaining coordinate contributions."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(
                "D5/S3/Analytic/Convexity/FarkasAlternative"))
        ]));
}
