using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Convex.KhandhawitThresholdNonattainment;

internal sealed class AreaContactDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Geometry/Convex/KhandhawitThresholdNonattainment/AreaContact";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Equality in a rectangle-weighted area bound fixes the two coordinate widths and forces supporting contacts.",
        H("Width and contact from area equality"),
        Blocks(Describe.Lean(DescribeId.Create("khandhawit-area-widths-contacts"),
            DeclarationHandle.Create(Module + ".segment_widths_and_contacts_of_area_eq"),
            H("Exact coordinate widths and rectangle contacts"),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text("Let K be compact and convex and contain an axis-aligned rectangle of "
                + "positive side lengths a horizontally and b vertically, as well as (0, 0) and (c, −s). "
                + "If its Lebesgue area is (a s + b c)/2, its horizontal width is c and its vertical "
                + "width is s. Every supporting line containing two distinct points of K and leaving "
                + "some point of K strictly on one side meets the contained rectangle."))),
            DescribeRole.Theorem))));
}
