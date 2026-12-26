using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.CyclotomicFields;
internal sealed class MarkedCayleyQuotientDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Marked Cayley quotient fixed classes and genus visibility",
        H("Marked Cayley quotient fixed classes and genus visibility"), Blocks(
            Describe.Lean(DescribeId.Create("marked-cayley-negative-fixed-lift"), DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/MarkedCayleyQuotient.marked_cayley_negative_fixed_lift"),
                H("Exact negative-reflection fixed lift from the positive marked augmentation image"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("On the actual supplied additive quotient, every positive-reflection marked augmentation element corresponds to exactly one negative-reflection fixed quotient element, through the Cayley value of any lift. The proof consumes the protected Cayley reflection identity, uses explicit odd-order doubling hypotheses, and proves equivalence of vanishing of these two subgroups. The marked subgroup is fixed and contains every absolute negative-reflection fixed element. The attachment to relative integral-unit norms and the sign reversal of their reflection are separate written number-field arguments."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("marked-genus-visibility"), DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/MarkedCayleyQuotient.marked_genus_visibility"),
                H("Exact genus visibility in a marked quotient"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The actual supplied genus map and marked reduction have exact kernels, and commute with the quotient maps. These imply the exact genus kernel in the marked quotient and characterize which genus coordinates have a fixed representative by membership of the augmentation in its second image. This is a native finite additive model, not the class-field or unit-norm identification."))), DescribeRole.Theorem))));
}
