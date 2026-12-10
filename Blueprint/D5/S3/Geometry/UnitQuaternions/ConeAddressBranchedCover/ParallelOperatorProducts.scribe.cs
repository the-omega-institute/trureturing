using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover;

internal sealed class ParallelOperatorProductsDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/ParallelOperatorProducts";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/LinearAlgebra/omegainstitute2026paralleladdressproducts");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Parallel address operators in eight orbit coordinates",
        H("Parallel address operators in eight orbit coordinates"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("unique-eight-orbit-coordinates"),
                DeclarationHandle.Create(Owner + ".unique_assembled_parallel"),
                H("Unique equal- and unequal-corner coefficients"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("Every globally fixed operator has one pair of two-by-two rational side matrices. The first multiplies the corner identity and the second multiplies the corner-change matrix."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("corner-change-matrix-square"),
                DeclarationHandle.Create(Owner + ".corner_change_square"),
                H("Square of the corner-change matrix"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("Two changes of corner have three choices of intermediate corner when the endpoints coincide and two when they differ."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("parallel-operator-coordinate-product"),
                DeclarationHandle.Create(Owner + ".assembled_mul"),
                H("Parallel operator multiplication in orbit coordinates"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("Multiplying the ordered side matrices and using the corner-change square computes the equal- and unequal-corner coefficients of every product."))),
                DescribeRole.Theorem))));
}
