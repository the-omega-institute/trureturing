using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega;

internal sealed class RegisteredClosedNormalReturnDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Register the ambient return of a closed equal-norm normal word using one based integer remainder.",
        H("Registered return of a closed normal word"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("normal-word-registration"),
                DeclarationHandle.Create("D5/S3/Quantum/AURICOmega/RegisteredClosedNormalReturn.normal_word_registration"),
                H("The two numerator products carry the initial normal to the same registration"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("In one leg, multiplying the left numerator by the starting normal agrees with multiplying the finishing normal by the right numerator. "
                        + "Both products are the common squared norm times the sum of the two normals.")),
                    Paragraph(Text("Associativity transports this equality through the ordered prefix products."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("registered-closed-normal-return"),
                DeclarationHandle.Create("D5/S3/Quantum/AURICOmega/RegisteredClosedNormalReturn.registered_closed_normal_return"),
                H("One remainder controls every registered ambient probe"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Closure identifies the final normal with the initial normal. "
                        + "The two numerator products therefore agree on the registration between the ambient and based probes.")),
                    Paragraph(Text("Apply the based commutator identity for the right word, then carry that identity to the ambient probe by left multiplication by the initial normal."))),
                DescribeRole.Theorem))));
}
