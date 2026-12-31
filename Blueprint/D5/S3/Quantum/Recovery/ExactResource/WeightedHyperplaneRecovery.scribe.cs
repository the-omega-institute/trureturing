using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Recovery.ExactResource;
internal sealed class WeightedHyperplaneRecoveryDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "WeightedHyperplaneRecovery", H("Exact weighted-hyperplane recovery permutations"), Blocks(
            Paragraph(Text("The all-output arbitrary-unitary resource construction answering Roy and Gupta, arXiv:2609.28241v2, Section 6, uses an explicit weighted hyperplane over a finite field. This module proves the encoder and every authorized decoder are basis permutations, including their exact action on the actual encoded symbol. The quantum Schmidt-space instantiation, Choi-state reduction, and field characteristic case division are proved in the separate written resource-classification theorem.")),
            Describe.Lean(DescribeId.Create("encoder"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/ExactResource/WeightedHyperplaneRecovery.encoder"),
                H("Exact weighted-hyperplane encoder equivalence"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("If the sum of weights is nonzero, adding the input scalar to every hyperplane coordinate gives an equivalence to the full signal-coordinate space. Its inverse divides the weighted sum by the total weight."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("delete-coordinate"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/ExactResource/WeightedHyperplaneRecovery.deleteCoordinate"),
                H("Every nonzero-weight deletion is a bijection"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The deleted coordinate is uniquely restored from the other coordinates by the defining weighted equation. This proves uniformity of the remaining signal symbols for a uniform hyperplane label."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("authorized-decoder"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/ExactResource/WeightedHyperplaneRecovery.authorizedDecoder"),
                H("Exact authorized decoder equivalence"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A selected encoded output symbol and the common hyperplane label determine the input symbol and the complementary output labels by an explicit inverse, so the authorized operation is a basis permutation."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("decoder-on-encoder"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/ExactResource/WeightedHyperplaneRecovery.decoder_on_encoder"),
                H("The authorized decoder recovers the original encoded input"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Applying an authorized decoder to the actual selected symbol of the actual encoder gives exactly the original input scalar and all complementary encoder symbols, without abstract surrogates or separate compatibility premises."))), DescribeRole.Theorem)
        )));
}
