using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.CyclotomicFields;

internal sealed class RelativeNormGenusDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "First-layer Cayley norm obstruction",
        H("First-layer Cayley norm obstruction"), Blocks(
            Describe.Lean(DescribeId.Create("first-layer-norm-cayley-obstruction"),
                DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/RelativeNormGenus.first_layer_anchor_no_thickness"),
                H("Wild first-layer rank two cannot carry an anchor of order divisible by p squared"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Assume p=2r+1 is prime with r at least two, p divides a, and the square of the Cayley operator sends the anchor z to a times z. The theorem assumes the displayed first-layer norm polynomial annihilates z. Its constant term is p and the other terms vanish modulo p squared, so p squared cannot divide the additive order of z. A class-group application supplies the polynomial annihilation."))), DescribeRole.Theorem))));
}
