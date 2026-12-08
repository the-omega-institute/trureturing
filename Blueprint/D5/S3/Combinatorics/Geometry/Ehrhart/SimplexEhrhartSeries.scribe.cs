using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Geometry.Ehrhart;

internal sealed class SimplexEhrhartSeriesDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Geometry/Ehrhart/SimplexEhrhartSeries.";
    private static readonly LibraryNoteRef Tsuchiya = LibraryNoteRef.Create("D5/L/Convexity/tsuchiya2026scott");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The Ehrhart numerator of a simplicial cone",
        H("The Ehrhart numerator of a simplicial cone"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("coneslice"),
                DeclarationHandle.Create(Owner + "ConeSlice"),
                H("ConeSlice"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The integral cone points with leading coordinate equal to the given nonnegative integer."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("hstar"),
                DeclarationHandle.Create(Owner + "hStar"),
                H("hStar"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Tsuchiya),
                Blocks(Paragraph(Text("Multiply the lattice-point generating series with integer coefficients by the power d plus one of one minus the series variable."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("hstar-cone-coeff"),
                DeclarationHandle.Create(Owner + "hStar_cone_coeff"),
                H("hStar_cone_coeff"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For an invertible lift with leading row one, coefficient j of the cone numerator counts exactly the group elements of height j. The nonzero determinant ensures the torus kernel is finite. A weak composition of the remaining height accounts for each contribution to the slice series."))),
                DescribeRole.Theorem))));
}
