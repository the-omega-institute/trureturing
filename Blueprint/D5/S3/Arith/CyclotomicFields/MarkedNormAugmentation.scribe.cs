using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.CyclotomicFields;
internal sealed class MarkedNormAugmentationDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Norm-zero cyclic class augmentation",
        H("Norm-zero cyclic class augmentation"), Blocks(
            Describe.Lean(DescribeId.Create("norm-zero-augmentation-iterate"), DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/MarkedNormAugmentation.norm_zero_augmentation_iterate"),
                H("The norm-zero prime-power action yields the sharp uniform augmentation upper bound"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The actual endomorphism norm is expanded using the integral polynomial identity and exact prime-power binomial factorization. Weighted recurrence gives the zero iterate one degree below the full group-ring bound. Universal sharpness and attachment to ideal classes are written arguments."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("marked-generation-norm-zero-action"), DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/MarkedNormAugmentation.marked_generation_of_norm_zero_action"),
                H("A fixed marked class hitting the actual genus quotient generates the whole module"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The norm-zero operator theorem supplies the nilpotent iterate to the existing frozen fixed_hits_quotient theorem on integer multiples. No independent nilpotent Nakayama duplication; the actual number-field class attachment remains written."))), DescribeRole.Theorem))));
}
