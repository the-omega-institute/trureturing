using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega;

internal sealed class ClosedNormalWordCongruenceDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Closing a word of equal-norm integer normals cancels its linear guard term.",
        H("A congruence for closed normal transport"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("closed-normal-word-congruence"),
                DeclarationHandle.Create("D5/S3/Quantum/AURICOmega/ClosedNormalWordCongruence.closed_normal_word_congruence"),
                H("The spinor product is scalar modulo the guard squared"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Start with integer quaternion normals of the same squared norm. "
                        + "Write each normal as a common base plus the guard times an integer quaternion offset. "
                        + "The cleared leg factor is the common squared norm plus the product of the conjugate finish normal and the start normal.")),
                    Paragraph(Text("At each nonempty prefix the coefficient of the first-order term records the difference between the initial and current offsets. "
                        + "Multiplying the next leg on the left adds the corresponding difference to this term. "
                        + "When the last offset equals the first, only the scalar power and a quaternion multiple of the guard squared remain."))),
                DescribeRole.Theorem))));
}
