using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Entanglement.StabilizerMultiEntropy.RecordProfile;
internal sealed class PuncturedEvenTwoFlagDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The attained total punctured Walsh mass of an even-binary two-record router, with all equality cases.", H("Sharp two-record bound and bent equality"),
        Blocks(Describe.Lean(DescribeId.Create("even-two-record-bent"),
            DeclarationHandle.Create("D5/S3/Quantum/Entanglement/StabilizerMultiEntropy/RecordProfile/PuncturedEvenTwoFlag.two_flag_bent_bound"),
            H("Sharp two-record bound and bent equality"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text("For N binary labels in positive even dimension the exact punctured total is (N−1)√N. Equality is equivalent to a deterministic router with bent routing sign. The proof separates the constant mode, forces dyadic divisibility and uses a real supporting sign to rule out a stochastic maximizer."))),
            DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("attained-even-two-record-budget"),
                DeclarationHandle.Create("D5/S3/Quantum/Entanglement/StabilizerMultiEntropy/RecordProfile/PuncturedEvenTwoFlag.two_flag_sharp"),
                H("The bilinear router attains the bound"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The bilinear sign gives the attained two-record mass. The finite statement is independent of the separate choice of physical ribbon chart."))),
                DescribeRole.Theorem))));
}
