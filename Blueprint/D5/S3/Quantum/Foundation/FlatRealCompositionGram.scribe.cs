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
            Describe.Lean(DescribeId.Create("exists-rank-gram-of-flat"),
                DeclarationHandle.Create(
                    "D5/S3/Quantum/Foundation/FlatRealCompositionGram.exists_rank_gram_of_flat"),
                H("A flat positive semidefinite density has a norm-preserving Gram factor with exactly its rank many rows"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Factor the density scaled by the product dimension. Express the factor's " +
                        "column range in an orthonormal basis to obtain exactly as many rows as " +
                        "the rank of the density. The Gram matrix and the norm identity on " +
                        "all input product vectors follow from the preserved inner products."))),
                DescribeRole.Theorem)),
        []));
}
