using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.CyclotomicFields;
internal sealed class AdjacentAugmentationGluingDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Adjacent augmentation gluing", H("Adjacent fixed-transfer and relative augmentation gluing"), Blocks(
            Describe.Lean(DescribeId.Create("adjacent-augmentation-gluing"), DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/AdjacentAugmentationGluing.adjacent_augmentation_gluing"),
                H("Exact relative intersection, sum quotient, and whole-module trace correction"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("In an additive linear class model with an injective relative inclusion, a surjective relative quotient, the stated exact lower-transfer kernel and commuting rotation data, the whole rotation difference factors through the relative model. The fixed-transfer criterion, relative-intersection criterion, and actual linear equivalence of the quotient by the sum of the two images with the relative rotation quotient are derived. The protected ordinary trace and its potential give the exact whole-module multiplication-minus-transfer/norm correction, its actual image, and the whole-module power identity whenever the relative correction is annihilated. No upper-module annihilator or split extension is assumed. The arithmetic attachment in an actual inert class-field tower, the local DVR calculation of the relative correction, and the resulting complete conditional mixed Smith lists remain written number-field results, not native claims of this interface."))), DescribeRole.Theorem))));
}
