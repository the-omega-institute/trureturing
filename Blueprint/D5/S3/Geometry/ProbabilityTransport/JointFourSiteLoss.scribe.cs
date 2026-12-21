using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.ProbabilityTransport;

internal sealed class JointFourSiteLossDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/Geometry/ProbabilityTransport/JointFourSiteLoss";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The sharp two-moment four-site loss is attained under endpoint baseline capacities.",
        H("Pairing loss with baseline mass at the endpoints"),
        Blocks(Describe.Lean(
            DescribeId.Create("exists-greatest-four-site-loss"),
            DeclarationHandle.Create(Gid + ".exists_greatest_four_site_loss"),
            H("Attained four-site bound"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text(
                    "Take four strictly ordered real sites. The readout is minus one at "
                    + "the two endpoints and one at the two interior sites. The baseline "
                    + "is nonnegative and supported at the endpoints. Perturbations preserve "
                    + "both moments and nonnegativity, with absolute cost at most the "
                    + "nonnegative budget. The maximum pairing equals twice the largest "
                    + "mass transferable from the endpoints. This mass is the minimum of "
                    + "half the budget, the total baseline mass, and the two endpoint "
                    + "capacities divided by their smallest required fractions.")),
                Paragraph(Text(
                    "The two moment equalities force nonnegative removal at each endpoint "
                    + "and match its total mass and time mean with the interior addition. "
                    + "The removed mass at the right endpoint has a lower and upper bound "
                    + "from the interior times. The endpoint capacities restrict the same "
                    + "interval. A point in that interval determines the removed masses and "
                    + "their matching interior allocation."))),
            DescribeRole.Theorem))));
}
