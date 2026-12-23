using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.UnitQuaternions;

internal sealed class OctantLaunchCatalogueDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Geometry/UnitQuaternions/OctantLaunchCatalogue.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A verified endpoint-fibre checker gives 60 eligible ordered octant schedules in 30 mirror pairs.",
        H("The depth-three octant schedule count"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("octant-launch-fibre-checker"),
                DeclarationHandle.Create(Module + "checksEndpointCounts_iff"),
                H("The checker gives the ordered and paired counts"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "In each fibre of the endpoint key, a departing pivot excludes itself. "
                        + "It also excludes its reflection when the reflection is a distinct member "
                        + "of the same fibre. Membership in that row determines whether there "
                        + "is a second exclusion. These rows form a disjoint partition of the ordered pairs.")),
                    Paragraph(Text(
                        "The pairing theorem assumes symmetric exclusions on distinct members of "
                        + "the same endpoint fibre. One endpoint is the reflection of the other "
                        + "exactly when the reverse exclusion also holds. Under this premise, "
                        + "reversal preserves eligibility and a linear order selects one orientation."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("octant-launch-catalogue-counts"),
                DeclarationHandle.Create(Module + "native_counts"),
                H("The native catalogue has 60 ordered schedules and 30 mirror pairs"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Reflect the last pivot across the first two coordinates. The integer "
                        + "equal-outer-leg predicate becomes equality of the rational normalized "
                        + "endpoint keys. On these transformed pairs the reflected reverse simply "
                        + "swaps the endpoints.")),
                    Paragraph(Text(
                        "Lean checks the pivot fibre total on the original depth-three frame. "
                        + "Lexicographic order of the departure pivots picks 30 representatives. "
                        + "The count answers the request at "
                        + "https://github.com/the-omega-institute/trureturing-requests/issues/1411."))),
                DescribeRole.Theorem))));
}
