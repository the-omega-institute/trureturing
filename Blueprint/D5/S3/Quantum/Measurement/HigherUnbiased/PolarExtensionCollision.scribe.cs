using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Measurement.HigherUnbiased;

internal sealed class PolarExtensionCollisionDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Measurement/HigherUnbiased/PolarExtensionCollision.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Actual polarized submodule extension intersections",
        H("Actual polarized submodule extension intersections"),
        Blocks(
            Paragraph(Text("The geometric extension criterion for an elliptic spread uses two maximal singular subspaces with a nondegenerate cross pairing and directions in their common perpendicular. This module uses the mathlib bilinear orthogonal-submodule construction and proves their actual submodule intersection identity and disjointness equivalence. The actual maximal-singular-submodule property now supplies the cross annihilator theorem without assuming a perfect pairing. The identification of maximal rank with maximal singularity in the minus-type space, quotient-plane isometries and holonomy count remain in the written proof.")),
            Describe.Lean(DescribeId.Create("orthogonal-antitone"), DeclarationHandle.Create(Module + "orth_le"),
                H("Bilinear orthogonal complement is antitone"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A vector annihilating a larger submodule annihilates its submodule."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("extension-intersection"), DeclarationHandle.Create(Module + "extension_intersection"),
                H("Exact intersection of two polarized extensions"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Use actual sums and intersections of submodules, and nondegenerate cross pairings to remove the two base components."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("collision-iff"), DeclarationHandle.Create(Module + "collision_iff"),
                H("Actual collision equivalence"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Two extensions are disjoint precisely when their common-perpendicular direction submodules are disjoint."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("singular-le-polar"), DeclarationHandle.Create(Module + "singular_le_polar"),
                H("Totally singular submodules are polar-isotropic"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Use the actual quadratic polarization identity on a sum of two singular vectors."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("singular-extension"), DeclarationHandle.Create(Module + "singular_extension"),
                H("Adjoining an orthogonal singular vector preserves singularity"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Expand the actual submodule sum and the quadratic value of a scalar multiple."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("maximal-singular-cross-annihilator"), DeclarationHandle.Create(Module + "maximal_singular_cross_annihilator"),
                H("Disjoint maximal singular members have zero cross annihilator"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A singular vector in the cross annihilator would extend the other maximal singular submodule; disjointness forces zero."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("maximal-singular-collision-iff"), DeclarationHandle.Create(Module + "maximal_singular_collision_iff"),
                H("Actual maximal singular quadratic-space collision equivalence"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Derive both cross annihilators and both isotropic facts from the quadratic-space hypotheses, then apply the intersection theorem."))), DescribeRole.Theorem)
        )));
}
