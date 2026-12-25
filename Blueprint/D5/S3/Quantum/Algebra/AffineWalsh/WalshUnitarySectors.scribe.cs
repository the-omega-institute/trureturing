using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Algebra.AffineWalsh;

internal sealed class WalshUnitarySectorsDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/Quantum/Algebra/AffineWalsh/WalshUnitarySectors";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The allowed support sectors determine the unitary factors.",
        H("Unitary factorization by Walsh support"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("walsh-unitary-factorization"),
                DeclarationHandle.Create(Gid + ".walsh_unitary_factorization"),
                H("Unitary support inclusion is equivalent to a product of sector unitaries"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let the matrix be complex and square, indexed by cell words. "
                        + "Support inclusion together with the adjoint times the matrix equaling "
                        + "the identity is equivalent to the matrix, after reindexing by sector, "
                        + "being the block diagonal of a unique family of sector unitaries.")),
                    Paragraph(Text(
                        "On each axis, a zero Walsh coordinate of the output forces a zero "
                        + "coordinate of the input for any allowed entry. This makes the matrix "
                        + "triangular by the two corresponding coordinate classes. Unitarity "
                        + "makes it invertible, and its inverse has the same triangular form. "
                        + "The inverse is also the adjoint, so the other off-diagonal block vanishes.")),
                    Paragraph(Text(
                        "Applying this argument on all axes leaves precisely the sectors with "
                        + "identical Walsh support. Every block must be unitary, and independent "
                        + "unitary blocks combine to give an allowed unitary matrix."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("affine-unitary-factorization"),
                DeclarationHandle.Create(Gid + ".affine_unitary_factorization"),
                H("Unitary matrices in the affine image have unique Walsh factors"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Start with a matrix in the original computational coordinates. "
                        + "Membership in the complex affine coefficient image is equivalent "
                        + "to support inclusion after the existing Walsh conjugation.")),
                    Paragraph(Text(
                        "The Walsh matrix is self-adjoint and its square is the identity. "
                        + "The conjugation therefore preserves and reflects the condition "
                        + "that the adjoint times the matrix is the identity. Applying the "
                        + "sector theorem then gives a unique family of unitary factors."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("affine-unitary-subgroup-membership"),
                DeclarationHandle.Create(Gid + ".mem_affineUnitarySubgroup_iff"),
                H("Membership of the affine unitary subgroup"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "An original-coordinate unitary matrix belongs to this subgroup "
                    + "exactly when its underlying matrix belongs to the complex affine "
                    + "coefficient image. The factorization realizes every such member "
                    + "by its unique sector family."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("affine-unitary-sector-product"),
                DeclarationHandle.Create(Gid + ".affineUnitarySectorMulEquiv"),
                H("Group isomorphism with the product of the Walsh sector unitary groups"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Assemble the sector factors as a block-diagonal matrix, undo the sector "
                    + "reindexing, and undo the existing Walsh conjugation. Block-diagonal "
                    + "multiplication and the two coordinate equivalences preserve products. "
                    + "The uniqueness of the sector decomposition makes this product map "
                    + "an isomorphism onto the affine unitary subgroup."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("walsh-sector-cardinality"),
                DeclarationHandle.Create(Gid + ".walsh_sector_cardinality"),
                H("Each active Walsh axis contributes a factor of three"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "On each axis there is one zero index and three nonzero indices. "
                    + "The sector sizes are one, three on each of the three single-axis supports, "
                    + "nine on each of the three two-axis supports, and twenty-seven on full support."))),
                DescribeRole.Theorem))));
}
