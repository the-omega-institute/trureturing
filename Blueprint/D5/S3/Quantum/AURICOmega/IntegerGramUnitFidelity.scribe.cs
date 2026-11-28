using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega;

internal sealed class IntegerGramUnitFidelityDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "How much can two unit-reading rows differ under integer Gram tests?",
        H("Bounded integer Gram weights at unit fidelity"),
        Blocks(Describe.Lean(DescribeId.Create("attainable-integer-gram-gap"),
            DeclarationHandle.Create(
                "D5/S3/Quantum/AURICOmega/IntegerGramUnitFidelity.exists_integer_gram_gap_iff"),
            H("The closed interval of compatible reading gaps"),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text("Fix a positive integer B and a rational d. Consider a symmetric "
                    + "three-point kernel with unit diagonal, first mutual reading one, and "
                    + "other readings a and b in the closed unit interval. The kernel can have "
                    + "absolute gap d and pass all Gram tests with integer coefficient vectors "
                    + "of coordinate magnitudes at most B exactly when 0 ≤ d and 2 B d ≤ 1.")),
                Paragraph(Text("The tests at (B, -B, 1) and (B, -B, -1) give the upper bound. "
                    + "Conversely, take a = d and b = 0. The mixed term in the Gram form has "
                    + "magnitude at most the absolute value of the third coefficient. The square "
                    + "of that coefficient dominates its absolute value by integrality, and "
                    + "the square of the sum of the first two coefficients is nonnegative."))),
            DescribeRole.Theorem)),
        []));
}
