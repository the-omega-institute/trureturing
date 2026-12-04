using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.FiniteGeometry.BinaryHyperplaneSections;

internal sealed class BinarySectionSymplecticSpreadsDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Geometry/FiniteGeometry/BinaryHyperplaneSections/SymplecticSpreads.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/FiniteGeometry/kurz2026alphapoints");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Spreads in four-dimensional binary symplectic geometry.",
        H("Spreads in four-dimensional binary symplectic geometry"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("symplecticspreads-binary-spread"), DeclarationHandle.Create(Prefix + "BinarySpread"),
                H("Binary spread"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("A binary spread partitions the nonzero vectors into projective lines."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("symplecticspreads-isotropic-line"), DeclarationHandle.Create(Prefix + "IsotropicLine"),
                H("Isotropic line"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("A line is isotropic if its form vanishes on every pair of points on it."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("symplecticspreads-symplectic-spreads-four-not-disjoint"), DeclarationHandle.Create(Prefix + "symplectic_spreads_four_not_disjoint"),
                H("Symplectic spreads four not disjoint"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("Two totally isotropic spreads of a nondegenerate alternating binary four-space meet. Splitting into two orthogonal nondegenerate two-spaces gives two sets of three nonzero axis points. A spread matches these axis points and its remaining lines are graphs of bijections. Two fixed-point-free permutations of three elements that agree once are equal, which forces a shared line."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("symplecticspreads-symplectic-spread-parity"), DeclarationHandle.Create(Prefix + "symplectic_spread_parity"),
                H("Symplectic spread parity"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The number of nonisotropic lines of any spread of a nondegenerate alternating binary four-space is even. Summing the quadratic refinement by lines equals its total over the point set. In symplectic coordinates, each quadratic monomial is repeated four times, so the total is zero in the binary field."))),
                DescribeRole.Theorem))));
}
