using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Entanglement.AbsolutePPT;

internal sealed class RealProductFlatPPTPurityDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Purity bound for real product-flat Grams with positive partial transpose.",
        H("Purity of a real product-flat PPT Gram"),
        Blocks(Describe.Lean(
            DescribeId.Create("real-product-flat-ppt-raw-purity"),
            DeclarationHandle.Create(
                "D5/S3/Quantum/Entanglement/AbsolutePPT/RealProductFlatPPTPurity.raw_purity_le_of_real_product_flat_ppt"),
            H("The raw purity is at most the dimension plus twice its integer half"),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text(
                    "A real positive Gram C has the identity quadratic values on all real " +
                    "product vectors. Suppose its complex second-factor partial transpose is " +
                    "positive. The purity bound in dimension N is N plus twice the floor of N/2. " +
                    "For two factors of dimension five this is 49 in raw units.")),
                Paragraph(Text(
                    "Center the spectrum by subtracting one from each eigenvalue. Partial " +
                    "transpose and positivity place the centered eigenvalues between minus one " +
                    "and one. The positive and negative parts have equal total mass, bounded by " +
                    "the smaller of their index counts. Each squared centered eigenvalue is " +
                    "bounded by its absolute value."))),
            DescribeRole.Theorem))));
}
