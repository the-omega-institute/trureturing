using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Geometry.Ehrhart;

internal sealed class SimplexConeDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Geometry/Ehrhart/SimplexCone.";
    private static readonly LibraryNoteRef Tsuchiya = LibraryNoteRef.Create("D5/L/Convexity/tsuchiya2026scott");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The cone over the lifted vertices",
        H("The cone over the lifted vertices"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("vertices"),
                DeclarationHandle.Create(Owner + "Vertices"),
                H("Vertices"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A d-dimensional simplex uses d plus one vertex indices."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("lift"),
                DeclarationHandle.Create(Owner + "Lift"),
                H("Lift"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A lifted vertex matrix is a square integral matrix on the vertex indices."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("liftvertices"),
                DeclarationHandle.Create(Owner + "liftVertices"),
                H("liftVertices"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Use a leading coordinate one and place the original integer coordinates below it."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("height"),
                DeclarationHandle.Create(Owner + "height"),
                H("height"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The height is the natural floor of the sum of the half-open representatives."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("mulvec-zero"),
                DeclarationHandle.Create(Owner + "mulVec_zero"),
                H("mulVec_zero"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("When the leading row is one, the leading output is the sum of the coefficients."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("cast-height"),
                DeclarationHandle.Create(Owner + "cast_height"),
                H("cast_height"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("With leading row one, the sum of the representatives is integral and equals the real cast of the height."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("height-zero"),
                DeclarationHandle.Create(Owner + "height_zero"),
                H("height_zero"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The identity has height zero."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("height-add-neg"),
                DeclarationHandle.Create(Owner + "height_add_neg"),
                H("height_add_neg"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Tsuchiya),
                Blocks(Paragraph(Text("For a leading row of ones, the heights of an element and its inverse sum to the number of nonzero circle coordinates. Each coordinate contributes zero or one."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("conepoint"),
                DeclarationHandle.Create(Owner + "ConePoint"),
                H("ConePoint"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("An integral point of the cone has nonnegative coordinates under the inverse real matrix."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("splitcone"),
                DeclarationHandle.Create(Owner + "splitCone"),
                H("splitCone"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Split the coefficients into their integer floors and fractional parts. This identifies cone points with pairs consisting of a kernel element and nonnegative integral vertex multiplicities."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("splitcone-height"),
                DeclarationHandle.Create(Owner + "splitCone_height"),
                H("splitCone_height"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The leading coordinate equals the group height plus the sum of the nonnegative integral multiplicities when the leading row is one."))),
                DescribeRole.Theorem))));
}
