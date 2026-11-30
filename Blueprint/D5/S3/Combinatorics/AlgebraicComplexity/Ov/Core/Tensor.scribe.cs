using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.AlgebraicComplexity.Ov.Core;

internal sealed class TensorDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Tensors over a finite set of parties", H("Tensors over a finite set of parties"),
        Blocks(
            Paragraph(Text("Paper: the subsection \"Tensors\". A tensor over a set I of parties is an array with one index for each party. This file defines local maps, restrictions, sums of restrictions, products, powers, push-forwards (`push`), and spectral points. The field is any field (where more is needed, it is a hypothesis).")),
            Describe.Lean(DescribeId.Create("result-1"),
                DeclarationHandle.Create("D5/S3/Combinatorics/AlgebraicComplexity/Ov/Core/Tensor.e"),
                H("e"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/Combinatorics/anthropic2026vp")),
                Blocks(Paragraph(Text("The paper's d_φ(p,q), the exponent of a wire: log₂ of the value at the wire of dimension 2 between p and q."))), DescribeRole.Definition))));
}
