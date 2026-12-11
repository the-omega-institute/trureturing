using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Information.GramGeometry;

internal sealed class AnchoredFiveByFiveCharpolyDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The characteristic polynomial of a real five-by-five norm composition with Gram eigenvalue five.",
        H("Characteristic polynomial at eigenvalue five"),
        Blocks(Describe.Lean(
            DescribeId.Create("characteristic-polynomial-at-eigenvalue-five"),
            DeclarationHandle.Create(
                "D5/S3/Quantum/Information/GramGeometry/AnchoredFiveByFiveCharpoly.ordered_gram_anchored_charpoly"),
            H("The anchored Gram spectrum"),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text(
                    "Take a finite-output real factor G for two five-dimensional inputs. Assume " +
                    "G preserves the product of squared norms on every real product vector and " +
                    "the raw Gram GᵀG has a unit eigenvector of eigenvalue five. For some q in " +
                    "[0,2], the characteristic polynomial has factors X¹⁴, X−5, (X−2)⁴, " +
                    "(X−(2−q))³ and (X−(2+q))³.")),
                Paragraph(Text(
                    "An eleven-column factor with the same output covariance splits its Gram " +
                    "into the eigenvalue-five block and the shifted wedge block. The signed wedge " +
                    "spectrum determines the shifted roots. The rectangular Gram identity supplies " +
                    "fourteen further zero roots. At q = 0 the shifted roots all equal two. " +
                    "At q = 2 the raw Gram has seventeen zero roots."))),
            DescribeRole.Theorem))));
}
