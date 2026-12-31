using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.LinearAlgebra;
internal sealed class RationalCPOrderSixStationarityDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "RationalCPOrderSixStationarity", H("Six-dimensional simplex stationarity"), Blocks(
            Paragraph(Text("The actual quadratic form of a real symmetric six-by-six matrix attains its minimum on the nonnegative unit simplex. Coordinate derivatives force the exact stationarity equations on every positive support; normalization preserves the quadratic form up to a positive square.")),
            Describe.Lean(DescribeId.Create("quad-add-smul"),
                DeclarationHandle.Create("D5/S3/LinearAlgebra/RationalCPOrderSixStationarity.quad_add_smul"),
                H("Exact quadratic expansion"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The symmetric matrix quadratic form expands along arbitrary real increments."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("simplex-compact"),
                DeclarationHandle.Create("D5/S3/LinearAlgebra/RationalCPOrderSixStationarity.simplex_compact"),
                H("Compact actual simplex"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The actual nonnegative unit simplex is a compact closed subset of the coordinate cube."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("exists-minimum"),
                DeclarationHandle.Create("D5/S3/LinearAlgebra/RationalCPOrderSixStationarity.exists_minimum"),
                H("Quadratic minimum exists"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Any real six-by-six matrix quadratic form attains its minimum on the simplex."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("row-eq-of-min"),
                DeclarationHandle.Create("D5/S3/LinearAlgebra/RationalCPOrderSixStationarity.row_eq_of_min"),
                H("Stationary positive coordinates"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("At a symmetric quadratic minimum, feasible two-coordinate directions give equal row actions."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("stationary-of-min"),
                DeclarationHandle.Create("D5/S3/LinearAlgebra/RationalCPOrderSixStationarity.stationary_of_min"),
                H("Exact positive-support stationarity"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Every positive coordinate has row action equal to the quadratic minimum."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("quad-normalize"),
                DeclarationHandle.Create("D5/S3/LinearAlgebra/RationalCPOrderSixStationarity.quad_normalize"),
                H("Exact homogeneous normalization"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Normalizing by any nonzero real scalar rescales the form by its squared reciprocal."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("normalized-simplex"),
                DeclarationHandle.Create("D5/S3/LinearAlgebra/RationalCPOrderSixStationarity.normalized_simplex"),
                H("Nonzero nonnegative normalization"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Every nonzero nonnegative real six-vector normalizes to the actual simplex."))), DescribeRole.Theorem)
        )));
}
