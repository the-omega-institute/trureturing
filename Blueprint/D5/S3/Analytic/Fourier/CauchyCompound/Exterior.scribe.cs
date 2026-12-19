using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.Fourier.CauchyCompound;

internal sealed class ExteriorDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Analytic/Fourier/CauchyCompound/Exterior.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The signed ordered-chamber extension and the Cauchy product kernel.",
        H("The continued Cauchy compound on the antisymmetric cube"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("cauchy-cube-permutation-preserves-measure"),
                DeclarationHandle.Create(Prefix + "permute_cubeMeasure"),
                H("Coordinate permutations preserve the cube measure"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The cube measure is the product of copies of Lebesgue measure restricted to "
                    + "the open interval from zero to m. The permutation action sends a tuple x to "
                    + "the tuple whose i-th coordinate is x at the inverse image of i."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("cauchy-cube-measure-sum-chambers"),
                DeclarationHandle.Create(Prefix + "cubeMeasure_eq_sum"),
                H("The ordered chambers give an exact decomposition of the cube measure"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Every tuple with distinct coordinates in the cube has a unique sorting permutation. "
                    + "The chambers are pairwise disjoint. A coordinate equality defines a proper linear "
                    + "hyperplane, so the finite union of all such equalities has Lebesgue measure zero. "
                    + "Each contribution to the product measure is the pushforward of the original "
                    + "Lebesgue measure restricted to the ordered chamber."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("cauchy-signed-extension-on-chambers"),
                DeclarationHandle.Create(Prefix + "signedExtension_ae"),
                H("Signed extension on each copy of the ordered chamber"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "On the chamber indexed by a permutation, evaluate the input at the inverse-permuted "
                    + "tuple, multiply by the permutation sign, and divide by the square root of k factorial. "
                    + "The squared norms of the unnormalized copies are equal and sum over all k factorial "
                    + "chambers."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("cauchy-chamber-antisymmetric-equivalence"),
                DeclarationHandle.Create(Prefix + "chamberAntisymmetricEquiv"),
                H("The chamber and antisymmetric cube spaces are unitarily equivalent"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "An antisymmetric function transforms almost everywhere by the sign under each coordinate "
                    + "permutation. Restricting it to the ordered chamber and multiplying by the square root of "
                    + "k factorial recovers the input of the signed extension. At degree one there is a single "
                    + "chamber and the normalization is one."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("cauchy-product-kernel-intertwines"),
                DeclarationHandle.Create(Prefix + "continuedCauchyProductOp_intertwines"),
                H("The product operator transports to the determinant operator"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Integrating over the permuted input chambers gives one signed product per permutation. "
                        + "Reindexing each coordinate product puts that sum in the determinant expansion. "
                        + "Permuting the output tuple permutes the determinant rows and supplies its sign. "
                        + "These two identities give the operator equality after normalized signed extension.")),
                    Paragraph(Text(
                        "The existing square-integrable scalar majorant controls the product kernel throughout "
                        + "the closed interval from minus N to N. At either endpoint a shift N minus b or N plus b "
                        + "vanishes, and the corresponding open-interval coordinate keeps the denominator positive.")),
                    Paragraph(Text(
                        "Kushel and Zabreiko, Theorems 2–4, give the exterior-square spectral product formula "
                        + "under their ideal-space hypotheses and use the chamber reduction for the second "
                        + "associated integral kernel. https://arxiv.org/pdf/0812.0902"))),
                DescribeRole.Theorem))));
}
