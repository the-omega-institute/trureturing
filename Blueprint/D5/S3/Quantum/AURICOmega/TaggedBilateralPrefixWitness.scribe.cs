using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega;

internal sealed class TaggedBilateralPrefixWitnessDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Integer readouts persist through denominator-cleared bilateral prefixes.",
        H("Transporting the radial readout"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("bilateral-dot-step"),
                DeclarationHandle.Create("D5/S3/Quantum/AURICOmega/TaggedBilateralPrefixWitness.dot_after_bilateral_step"),
                H("A normalized step scales the transported dot product"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Apply the same integer bilateral numerator to the original readout witness. "
                        + "If the product of the two squared norms is the square of the ordinary denominator, "
                        + "the new state's dot product with this witness equals the old dot product multiplied by the denominator.")),
                    Paragraph(Text("The two-sided dot-product identity gives one factor of the denominator squared. "
                        + "The integral update equation contributes one denominator on the output side. "
                        + "Cancellation leaves the other factor."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("bilateral-guard-prefix"),
                DeclarationHandle.Create("D5/S3/Quantum/AURICOmega/TaggedBilateralPrefixWitness.transported_guard_coprime_prefix"),
                H("A guard-coprime readout persists through every integral prefix"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("The witness sequence starts at the supplied integer witness and is updated by the bilateral numerator. "
                        + "If each ordinary denominator is coprime to the guard, every prefix through the given length "
                        + "keeps the absolute dot product coprime to the guard.")),
                    Paragraph(Text("The preceding step identity transfers the absolute dot product by multiplication with the denominator. "
                        + "Euclidean divisibility shows that a product of two guard-coprime factors is guard-coprime, "
                        + "so induction gives the result with the same guard used in the exact instruction test."))),
                DescribeRole.Theorem))));
}
