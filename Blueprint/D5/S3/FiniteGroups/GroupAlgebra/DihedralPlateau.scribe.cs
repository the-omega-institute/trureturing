using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.FiniteGroups.GroupAlgebra;

internal sealed class DihedralPlateauDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/FiniteGroups/GroupAlgebra/DihedralPlateau.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A pentagon kernel realizes the exact real overlap interval for equal probe readings "
        + "and unit order discrepancy.",
        H("The dihedral plateau at zero probe contrast"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("pentagon-dihedral-displacement"),
                DeclarationHandle.Create(Prefix + "pentagonDisplacement"),
                H("Displacement profile on the order-ten dihedral group"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The profile is one at the identity, t at the two unit rotations, "
                    + "and zero at all other rotations and all reflections."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("pentagon-dihedral-kernel"),
                DeclarationHandle.Create(Prefix + "pentagonDihedralKernel"),
                H("Dihedral kernel from the displacement"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The entry at x and y is the profile at x⁻¹y. The definitions "
                    + "of the profile and the kernel require only zero and one in the coefficient type."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("pentagon-dihedral-psd"),
                DeclarationHandle.Create(Prefix + "pentagonDihedralKernel_posSemidef_iff"),
                H("Positive semidefiniteness of both coset blocks"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Index the two cosets by two copies of Fin 5. The kernel has zero cross "
                    + "entries and the same pentagon circulant on each diagonal block. "
                    + "Over a linearly ordered commutative ring with strict ordered-ring laws "
                    + "and trivial star, its exact PSD test is 0 ≤ 1 + 2t and t² + t ≤ 1. "),
                    Ref("D5/S3/FiniteGroups/GroupAlgebra/PentagonCirculant.pentagonCirculant_posSemidef_iff"))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("pentagon-dihedral-witness"),
                DeclarationHandle.Create(Prefix + "pentagonDihedralKernel_plateau"),
                H("Explicit rotation and reflection witness"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "With the same ring hypotheses, 0 ≤ t and t² + t ≤ 1 suffice. "
                    + "Take g to be the unit rotation and h the chosen reflection. The kernel "
                    + "is PSD, normalized at the identity, entrywise nonnegative, and "
                    + "left- and right-translation invariant. Its readings are K(1, g) = t, "
                    + "K(1, h) = 0, K(g, h) = 0, K(gh, hg) = 0, and K(h⁻¹(gh), g²) = 0. "
                    + "This statement also applies to rational coefficients."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("fixed-dihedral-plateau-iff"),
                DeclarationHandle.Create(Prefix + "exists_dihedralGroupKernel_plateau_iff"),
                H("Exact real interval on the fixed dihedral group"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For every real t, there exist a kernel on the order-ten dihedral group and "
                    + "group elements g and h satisfying the stated PSD, normalization, "
                    + "nonnegativity, translation and reading conditions exactly when "
                    + "0 ≤ t ≤ (√5 − 1)/2. Both endpoints are attained."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("universal-group-plateau-iff"),
                DeclarationHandle.Create(Prefix + "exists_groupKernel_plateau_iff"),
                H("Exact real interval with the group allowed to vary"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Allowing an arbitrary group as a witness gives the same interval. "
                    + "Whole-group PSD supplies PSD on (g, g², h⁻¹(gh), h⁻¹(gh)g), "
                    + "including coincident words. At K(gh, hg) = 0 the signed determinant gives t² ≤ (1 − t)(1 − m), "
                    + "where m = K(h⁻¹(gh), g²). The determinant theorem also supplies t ≤ 1. "
                    + "The local sign m ≥ 0 then gives t² + t ≤ 1 and the upper endpoint "
                    + "(√5 − 1)/2, including when t is negative. The local sign K(1, g) ≥ 0 "
                    + "supplies the lower endpoint. The fixed dihedral kernel supplies every "
                    + "permitted t with entrywise nonnegativity and both probe readings zero. "),
                    Ref("D5/S3/FiniteGroups/GroupAlgebra/GroupKernelOrder.groupKernel_order_overlap_bound"))),
                DescribeRole.Theorem))));
}
