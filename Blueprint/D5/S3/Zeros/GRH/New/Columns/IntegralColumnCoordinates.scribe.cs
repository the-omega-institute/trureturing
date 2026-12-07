using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Zeros.GRH.New.Columns;

internal sealed class IntegralColumnCoordinatesDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Integral coordinates for stage-zero columns",
        H("Integral coordinates for stage-zero columns"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("integral-column-evaluation"),
                DeclarationHandle.Create(
                    "D5/S3/Zeros/GRH/New/Columns/IntegralColumnCoordinates.integralColumnCoordinates"),
                H("Evaluation at integral class representatives"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/Zeros/alpoge2026dirichletgrh")),
                Blocks(
                    Paragraph(Text(
                        "Let K be D.columnLevel 0, C the set of double cosets StdClasses K, "
                        + "I the Weyl indices of X₀ at weight κ, and O the valuation ring of the fixed "
                        + "p-adic embedding. For any p-integral system of representatives ρ of C, "
                        + "evaluation at ρ gives an O-linear equivalence from D.integralColumns "
                        + "to the functions C → I → O. "
                        + "The gauge test at each representative gives the forward map. The inverse "
                        + "includes the coordinates in ℂ and applies complex free-level interpolation. "
                        + "Every adelic point is a rational translate of a representative followed by "
                        + "right multiplication by an element of K. Equivariance and gauge invariance "
                        + "under these two operations carry the bound from the representative to that point.")),
                    Paragraph(Text(
                        "The forward coordinates, included in ℂ, are the Weyl coordinates of the "
                        + "original form at ρ. The interpolated form evaluates at ρ to the input "
                        + "coordinates. The product |C| · |I| is both the O-finrank of the integral "
                        + "lattice and the complex dimension of D.Column."))),
                DescribeRole.Definition))));
}
