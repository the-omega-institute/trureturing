using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.CyclotomicFields;

internal sealed class RelativeNormGenusDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Marked genus depth under relative norm",
        H("Marked genus depth under relative norm"), Blocks(
            Describe.Lean(DescribeId.Create("relative-genus-norm-order"),
                DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/RelativeNormGenus.lower_norm_order_dvd"),
                H("A marked upper anchor forces lower class-group thickness"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Apply the invariant character to extension after the actual relative norm. The subgroup trace multiplies the primitive genus value by its degree, so the norm of the same anchor has order divisible by the remaining precision. In particular a depth-two genus value obstructs first appearance in the final layer."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("first-layer-norm-cayley-obstruction"),
                DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/RelativeNormGenus.first_layer_anchor_no_thickness"),
                H("Wild first-layer rank two cannot carry an anchor of order divisible by p squared"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("With the actual transported first-layer norm polynomial and the quadratic Cayley relation on an even anchor, the constant coefficient is p and all other terms vanish modulo p squared. This rules out a thick rank-two first layer for odd p at least five. The class-group trace to the base and geometric-sum transport are an arithmetic interpretation, not a Lean class-field-theory result."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("relative-genus-tame-mate-carry"),
                DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/RelativeNormGenus.cubic_mate_discrepancy"),
                H("The degree-weighted tame mate discrepancy is the literal second Cayley carry"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For rotation of order three with zero full trace, the exact Cayley square is minus three on the whole carrier. When the degree-one anchor and its degree-two mate sum to a principal class, the discrepancy after subtracting twice the anchor is this second carry. This identifies what must be checked in the actual number field; nonzero genus alone does not imply nonzero discrepancy."))), DescribeRole.Theorem))));
}
