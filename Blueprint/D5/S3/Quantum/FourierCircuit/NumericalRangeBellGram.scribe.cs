using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.FourierCircuit;

internal sealed class NumericalRangeBellGramDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact planar signed axes and paired Bell Gram cap",
        H("Exact planar signed axes and paired Bell Gram cap"), Blocks(
            Describe.Lean(DescribeId.Create("bell-gram-ambient-signed-axes"),
                DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/NumericalRangeBellGram.ambient_two_mode"),
                H("Actual ambient coefficients split into orthogonal signed modes"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Independently rotate the two supplied orthonormal support planes. The same ambient coefficient tensor then becomes a sum of two signed outer products, and each resulting pair remains orthonormal. Neither a shared eigenframe nor positive singular values are assumed."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("bell-gram-square-free-invariant"),
                DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/NumericalRangeBellGram.actual_planar_gram_cap"),
                H("The literal planar Bell cap is a two-inequality Gram test"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The first two cyclic moments of the actual paired Grams determine a square-root-free polynomial cap. No Gram commutativity is assumed. A physical Pauli positivity application additionally requires presenting the actual support planes and invoking the corresponding Bell witness."))), DescribeRole.Theorem))));
}
