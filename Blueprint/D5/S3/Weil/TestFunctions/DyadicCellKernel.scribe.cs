using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Weil.TestFunctions;

internal sealed class DyadicCellKernelDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Weil/TestFunctions/DyadicCellKernel.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The dyadic cell matrix minus the identity has one null direction precisely in sizes one modulo four.",
        H("The null mode of the dyadic cell operator"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("geometric-dyadic-cell-action"),
                DeclarationHandle.Create(Prefix + "dyadicToeplitz"),
                H("The geometric cell action"), StatementSource.FromLean(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The action sums q to the distance between the row and column, multiplied "
                    + "by the column coefficient, over the first N coordinates. It includes the unit "
                    + "diagonal. Fixed vectors are the null vectors of this matrix minus the identity. "
                    + "For q equal to the reciprocal of square root two, these are the dyadic "
                    + "correlation weights between equally spaced logarithmic source cells."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("normalized-dyadic-cell-mode"),
                DeclarationHandle.Create(Prefix + "mode"),
                H("The normalized mode"), StatementSource.FromLean(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The eight consecutive values are 1, q, 0, minus q, minus 1, minus q, 0 and q. "
                    + "The values then repeat. When q squared is one half, this sequence solves "
                    + "the second-order recurrence with first values 1 and q."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("all-size-dyadic-cell-kernel"),
                DeclarationHandle.Create(Prefix + "dyadic_cell_kernel_iff"),
                H("Complete classification in every cell count"), StatementSource.FromLean(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "The parameter q is real and only its square is prescribed; no positivity "
                        + "assumption is needed. All natural cell counts are included. Coordinates "
                        + "past N are arbitrary, so the conclusion classifies the finite coordinate "
                        + "window and places no condition on an unused tail.")),
                    Paragraph(Text(
                        "Subtracting q times the adjacent row leaves a single endpoint coefficient. "
                        + "The interior combination has coefficients minus q, 1 plus q squared, "
                        + "and minus q. Its strict diagonal dominance proves that the two endpoint "
                        + "equations and the interior recurrence imply the original matrix equations. "
                        + "An induction then fixes every coordinate from the first one. The last "
                        + "boundary equation permits a nonzero first coordinate exactly when N is "
                        + "one modulo four.")),
                    Paragraph(Text(
                        "On a nonempty finite coordinate window the permitted mode is nonzero, "
                        + "because its first coordinate is one. In five cells its entries are "
                        + "1, q, 0, minus q and minus 1. This is a cell-operator prerequisite for "
                        + "a dyadic prime spectral analysis. Passing from source support to the "
                        + "complete prime functional requires its separate localization argument; "
                        + "a prime ceiling or Weil positivity is not part of this statement.")),
                    Paragraph(Text(
                        "The geometric matrix belongs to classical Kac–Murdock–Szego theory. "
                        + "The matrix inverse and related spectral background are described in "
                        + "Nick Higham, What Is the Kac–Murdock–Szego Matrix?, "
                        + "https://nhigham.com/2021/07/06/what-is-the-kac-murdock-szego-matrix/."))),
                DescribeRole.Theorem)),
        []));
}
