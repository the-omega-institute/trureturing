using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Foundation;

internal sealed class FlatRealCompositionGramDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Real product statistics as squared norms of Gram factors.",
        H("Gram factors of flat real-product densities"),
        Blocks(
            Describe.Lean(DescribeId.Create("normalized-gram-density-iff"),
                DeclarationHandle.Create(
                    "D5/S3/Quantum/Foundation/FlatRealCompositionGram.normalized_gram_density_iff"),
                H("The product norm identity characterizes normalized flat Gram densities"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let G have one column per pair of computational coordinates and any finite " +
                        "set of rows. Apply G to the real product vector with entries uᵢvⱼ. " +
                        "Its squared norm equals the product of the two squared norms for all u and v " +
                        "exactly when the Gram matrix, divided by the number of columns, gives the " +
                        "flat product expectations. The normalized matrix is positive semidefinite " +
                        "with trace one and has the same rank as G."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("exists-square-gram-of-flat"),
                DeclarationHandle.Create(
                    "D5/S3/Quantum/Foundation/FlatRealCompositionGram.exists_square_gram_of_flat"),
                H("A flat positive semidefinite density has a norm-preserving Gram factor"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "For nonempty finite factors, positive semidefiniteness gives a real square " +
                        "Gram factor of the density scaled by the product dimension. The factor has " +
                        "the same rank as the density and its product-vector image satisfies the " +
                        "bilinear norm identity."))),
                DescribeRole.Theorem)),
        []));
}
