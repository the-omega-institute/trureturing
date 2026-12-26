using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Algebra.AffineWalsh;

internal sealed class ImageDimensionDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/Quantum/Algebra/AffineWalsh/ImageDimension";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The forward affine matrices span a 2197-dimensional space.",
        H("Dimension of the affine matrix image"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("affine-image-dimension-kernel"),
                DeclarationHandle.Create(Gid + ".affine_image_dimension_kernel"),
                H("Dimensions of the image and kernel of the affine coefficient map"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "A coefficient array has one coordinate for each pair of three-axis affine "
                        + "parameters. The representation sends it to the linear combination of "
                        + "the corresponding forward matrices. The coefficients may lie in "
                        + "any field of characteristic zero.")),
                    Paragraph(Text(
                        "Composition of forward matrices and the identity belong to the affine "
                        + "family, so its linear span equals the unital algebra it generates. "
                        + "Conjugating by the rational Walsh matrix carries the span to the "
                        + "matrices whose input support is contained in their output support.")),
                    Paragraph(Text(
                        "Every permitted matrix unit already lies in the rational span and "
                        + "keeps that property after extending scalars. Each axis permits "
                        + "thirteen positions, because a constant output allows only a "
                        + "constant input and each nonconstant output allows four inputs. "
                        + "Reading the permitted entries identifies the image with the space "
                        + "of arrays on all 13³ positions. The parameter array has dimension "
                        + "4096, so rank-nullity gives a kernel of dimension 1899."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("affine-image-walsh-support"),
                DeclarationHandle.Create(Gid + ".mem_affineCoefficients_iff_walsh_support"),
                H("The affine coefficient image is exactly the allowed Walsh support"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "The forward affine matrices contain the identity and are closed under "
                        + "composition. Their linear span therefore equals the algebra that they "
                        + "generate over any field of characteristic zero.")),
                    Paragraph(Text(
                        "The existing Walsh change of coordinates sends that algebra onto the "
                        + "matrices whose input support is contained in their output support. "
                        + "Consequently a matrix belongs to the original coefficient image "
                        + "exactly when its Walsh matrix vanishes at every forbidden position."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("affine-monoid-algebra-hom"),
                DeclarationHandle.Create(Gid + ".affineMonoidAlgebraHom"),
                H("Algebra representation of the finite affine monoid"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The affine forward matrices respect identity and composition. The universal "
                    + "property of the monoid algebra lifts that action to an algebra homomorphism. "
                    + "Expanding the finite coefficients gives the existing affine coefficient map."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("affine-monoid-algebra-range"),
                DeclarationHandle.Create(Gid + ".affineMonoidAlgebraHom_algebraRange"),
                H("The representation surjects onto the affine matrix algebra"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "An arbitrary finite coefficient array comes from a finitely supported monoid "
                    + "coefficient function because the encoded affine monoid is finite. The range "
                    + "therefore equals the coefficient image, which is the algebra generated "
                    + "by the forward affine matrices."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("affine-monoid-algebra-dimensions"),
                DeclarationHandle.Create(Gid + ".affineMonoidAlgebraHom_dimensions"),
                H("Image and kernel of the monoid algebra representation"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The coefficient image has dimension 2197 in Walsh coordinates. "
                    + "The source monoid algebra has one basis vector per encoded affine map, "
                    + "so its dimension is 4096 and the kernel has dimension 1899."))),
                DescribeRole.Theorem))));
}
