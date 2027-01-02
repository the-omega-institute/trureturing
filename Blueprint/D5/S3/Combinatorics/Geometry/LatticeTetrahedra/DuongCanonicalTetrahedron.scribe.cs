using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Geometry.LatticeTetrahedra;
internal sealed class DuongCanonicalTetrahedronDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Geometry/LatticeTetrahedra/DuongCanonicalTetrahedron.";
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "DuongCanonicalTetrahedron", H("Exact lattice geometry of Duong's extremal family"), Blocks(
            Paragraph(Text("Duong's clean lattice tetrahedron conjecture is resolved in the separate written Dedekind and exact finite-template certificate. This native geometry proves the actual affine equivalence of its two canonical normal forms, the exact barycentric permutation and preservation of interior and closed lattice regions, the literal all-parameter interior point characterization and the absence of other boundary lattice points. It does not claim the global Dedekind upper bound or its exhaustive classification is already kernel native.")),
            Describe.Lean(DescribeId.Create("forward"), DeclarationHandle.Create(Prefix + "forward"),
                H("Integer affine map between the two extremal simplex normal forms"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Integer affine map between the two extremal simplex normal forms."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("inverse"), DeclarationHandle.Create(Prefix + "inverse"),
                H("Explicit integer affine inverse"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Explicit integer affine inverse."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("inverse-forward"), DeclarationHandle.Create(Prefix + "inverse_forward"),
                H("Inverse recovers every original lattice point"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Inverse recovers every original lattice point."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("forward-inverse"), DeclarationHandle.Create(Prefix + "forward_inverse"),
                H("Forward recovers every target lattice point"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Forward recovers every target lattice point."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("forward-vertices"), DeclarationHandle.Create(Prefix + "forward_vertices"),
                H("Exact permutation of the four actual vertices"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Exact permutation of the four actual vertices."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("forward-bary"), DeclarationHandle.Create(Prefix + "forward_bary"),
                H("Permutation of the four actual barycentric numerators"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Permutation of the four actual barycentric numerators."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("inverse-bary"), DeclarationHandle.Create(Prefix + "inverse_bary"),
                H("Inverse barycentric numerator transport"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Inverse barycentric numerator transport."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("forward-inside"), DeclarationHandle.Create(Prefix + "forward_inside"),
                H("Actual positive interior inequalities are preserved in both directions"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Actual positive interior inequalities are preserved in both directions."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("forward-closed"), DeclarationHandle.Create(Prefix + "forward_closed"),
                H("Actual nonnegative closed simplex inequalities are preserved in both directions"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Actual nonnegative closed simplex inequalities are preserved in both directions."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("canonical-inside-iff"), DeclarationHandle.Create(Prefix + "canonical_inside_iff"),
                H("All and only the collinear integer interior points for every positive k"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("All and only the collinear integer interior points for every positive k."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("canonical-inside-index"), DeclarationHandle.Create(Prefix + "canonical_inside_index"),
                H("Exact index interval for the k lattice interior points"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Exact index interval for the k lattice interior points."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("canonical-clean"), DeclarationHandle.Create(Prefix + "canonical_clean"),
                H("All boundary lattice points are precisely the four original vertices, for every positive k"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("All boundary lattice points are precisely the four original vertices, for every positive k."))), DescribeRole.Theorem)
        )));
}
