using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Recovery.ProjectiveTwist;
internal sealed class ProductRayGramResidualDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The oriented residual of four product rays",
        H("The oriented residual of four product rays"), Blocks(
            Describe.Lean(DescribeId.Create("physical-product-gram-determinant"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/ProjectiveTwist/ProductRayGramResidual.physical_product_gram_determinant"),
                H("The product Gram determinant is the squared wedge residual"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The actual four product spinors have a Gram matrix given by the entrywise product of the two spinor Grams. Its determinant is the squared modulus of the alternating product of four wedges, including when some wedges vanish. The identity uses the four tensor-product rows and no abstract Gram-rank or projectivity assumption."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("physical-product-cross-ratio"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/ProjectiveTwist/ProductRayGramResidual.physical_product_cross_ratio"),
                H("The residual is the oriented cross-ratio mismatch"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("When the two anchor-wedge products are nonzero, the same determinant is the squared cross-ratio mismatch weighted by the squared anchor products. An RT application uses the conjugated companion Gram in the actual supported branch, not just its chord moduli. The result does not close the reciprocal pencil, the phase and positivity constraints, or the full RT problem."))),
                DescribeRole.Theorem))));
}
