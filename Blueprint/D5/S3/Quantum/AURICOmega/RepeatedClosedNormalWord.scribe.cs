using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega;

internal sealed class RepeatedClosedNormalWordDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Repeating a nonzero closed word twice gives a signed rational spinor.",
        H("Signed normalization of a repeated closed normal word"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("repeated-closed-normal-word"),
                DeclarationHandle.Create("D5/S3/Quantum/AURICOmega/RepeatedClosedNormalWord.repeated_closed_normal_word"),
                H("The signed numerator is scalar modulo the guard squared"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("A single traversal has an integer quaternion product. "
                        + "The native PythSpinor lift of that product has squared numerator and positive denominator equal to the one-pass squared norm.")),
                    Paragraph(Text("The first traversal differs from a scalar by a multiple of the guard squared. "
                        + "Multiplying that difference from its conjugate by the first product proves the repeated numerator congruence at the actual denominator."))),
                DescribeRole.Theorem))));
}
