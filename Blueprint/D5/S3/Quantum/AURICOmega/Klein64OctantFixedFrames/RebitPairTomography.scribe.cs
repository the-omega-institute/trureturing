using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames;

internal sealed class RebitPairTomographyDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Real product statistics and a normalized-square update on two rebits.",
        H("Two rebits already show the change in product statistics"),
        Blocks(
            Describe.Lean(DescribeId.Create("two-rebit-exact-separation"),
                DeclarationHandle.Create(
                    "D5/S3/Quantum/AURICOmega/Klein64OctantFixedFrames/RebitPairTomography.two_rebit_exact_separation"),
                H("Equal input product statistics can give distinct Z⊗Z expectations"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "The two inputs are the identity plus half the sum or difference of "
                        + "the XX and YY Pauli words, divided by four. Both are real rational "
                        + "positive semidefinite matrices of trace one. Their expectations "
                        + "agree for every product of two real symmetric observables.")),
                    Paragraph(Text(
                        "Retain the diagonal, multiply the other entries by c, and divide "
                        + "the square by its trace. The Z⊗Z output expectation for the minus "
                        + "input exceeds the one for the plus input by 2c²/(2+c²)."))),
                DescribeRole.Theorem)),
        []));
}
