using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Geometry.Ehrhart;

internal sealed class LatticePolytopeEhrhartDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Geometry/Ehrhart/LatticePolytopeEhrhart.";
    private static readonly LibraryNoteRef Tsuchiya = LibraryNoteRef.Create("D5/L/Convexity/tsuchiya2026scott");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Lattice polytopes and the degree-one coefficient",
        H("Lattice polytopes and the degree-one coefficient"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("zpoint"),
                DeclarationHandle.Create(Owner + "ZPoint"),
                H("ZPoint"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Integral points in dimension d are vectors of d integers."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("rpoint"),
                DeclarationHandle.Create(Owner + "RPoint"),
                H("RPoint"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Real points in dimension d are vectors of d reals."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("latticepolytope"),
                DeclarationHandle.Create(Owner + "LatticePolytope"),
                H("LatticePolytope"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A finite family of integral generators spans the real vector space affinely in the coordinates of its affine lattice."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("latticepolytope-carrier"),
                DeclarationHandle.Create(Owner + "carrier"),
                H("LatticePolytope.carrier"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The underlying real set is the convex hull of the integral generators after casting."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("dilatepoints"),
                DeclarationHandle.Create(Owner + "DilatePoints"),
                H("DilatePoints"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Take the integral points whose real casts belong to the indicated nonnegative dilate."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("ehrhart"),
                DeclarationHandle.Create(Owner + "ehrhart"),
                H("ehrhart"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Count integral points in each nonnegative dilate."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("simplex-of-hstar-one-zero"),
                DeclarationHandle.Create(Owner + "simplex_of_hStar_one_zero"),
                H("simplex_of_hStar_one_zero"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Tsuchiya),
                Blocks(Paragraph(Text("The first numerator coefficient is the number of lattice points minus (d + 1). A spanning affine-independent subset already contains d plus one points. When the coefficient vanishes, the integral points in the polytope are exactly the range of the chosen vertices, which have the original convex hull. Conversely, when such vertices exhaust the integral points, their affine independence gives exactly d plus one points and the coefficient vanishes."))),
                DescribeRole.Theorem))));
}
