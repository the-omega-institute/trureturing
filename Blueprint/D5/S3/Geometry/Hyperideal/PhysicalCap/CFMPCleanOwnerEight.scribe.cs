using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Hyperideal.PhysicalCap;

internal sealed class CFMPCleanOwnerEightDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact clean-owner physical geometry on the literal hyperideal carrier",
        H("Exact clean-owner physical geometry on the literal hyperideal carrier"), Blocks(
            Describe.Lean(DescribeId.Create("cfmp-clean-eight-owner-literal-geometry"),
                DeclarationHandle.Create(
                    "D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPCleanOwnerEight.literal_clean_owner_geometry"),
                H("Exact local shape and owner-star geometry for eight independent owner variables"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The existing physical owner keys and face-pair order select the actual six readouts. " +
                    "The chosen eight owner keys have independent real variables and all other values are two. " +
                    "Each of the 960 readouts has an all-low, single-high, or opposite-double-high shape, " +
                    "with exact Gram, face-cofactor, and signed numerator identities in that shape. " +
                    "Every one of the 25 actual owner keys also has a selected all-low or single-high cell " +
                    "with its exact Gram and face values. The finite shape and incidence decisions are " +
                    "consumed by these symbolic physical formulas. Global convex co-volume, complete curvature " +
                    "fibers, the maximum size of a clean set, and unrestricted CFMP remain written mathematics, " +
                    "not claims of this native endpoint."))), DescribeRole.Theorem))));
}
