using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Algebra.CommutativeAlgebra;

internal sealed class AffineDomainLocalizationDimensionDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Algebra/CommutativeAlgebra/AffineDomainLocalizationDimension.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Nonzero principal localizations preserve the dimension of affine domains.",
        H("Dimension of a principal localization of an affine domain"),
        Blocks(Describe.Lean(DescribeId.Create("ring-krull-dim-away-eq"),
            DeclarationHandle.Create(Owner + "ringKrullDim_away_eq"),
            H("Dimension is preserved by localization at a nonzero element"),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(), Blocks(
                Paragraph(Text(
                    "Let k be any field and A a commutative domain that is a finite-type " +
                    "k-algebra. For every nonzero t in A, the Krull dimension of the actual " +
                    "principal localization A[1/t] equals the Krull dimension of A.")),
                Paragraph(Text(
                    "Noether normalization gives an injective integral algebra homomorphism " +
                    "from a polynomial ring over k in n variables to A. Incomparability " +
                    "makes contraction strict on prime chains. Lying over and going up lift " +
                    "each finite strict prime chain of the polynomial ring to A. Consequently " +
                    "the Krull dimensions agree, and each equals n. Additivity of transcendence " +
                    "degree and the algebraicity of the integral extension also give " +
                    "transcendence degree n for A over k.")),
                Paragraph(Text(
                    "The powers of t are nonzero divisors, so the localization is a domain " +
                    "and the map from A is injective. The localization is a finite-type " +
                    "k-algebra and an algebraic extension of A. Additivity of transcendence " +
                    "degree therefore gives the same degree over k for A and A[1/t]. Applying " +
                    "the normalization argument to the localization gives the claimed equality."))),
            DescribeRole.Theorem),
            new DocumentBlock.Section(H("Use in Question 2.18"),
                Blocks(Paragraph(Text(
                    "For a polynomial ring over an affine domain, inverting the variable " +
                    "preserves dimension. This provides a dimension input for the component " +
                    "comparison in Question 2.18 of Cummings and Da Silva. " +
                    "<https://arxiv.org/html/2612.22507v1#S2.E18>")))))));
}
