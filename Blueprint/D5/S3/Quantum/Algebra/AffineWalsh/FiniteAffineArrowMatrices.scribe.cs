using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Algebra.AffineWalsh;

internal sealed class FiniteAffineArrowMatricesDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/Quantum/Algebra/AffineWalsh/FiniteAffineArrowMatrices";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The local pair arrows act as matrix units on the original three-axis cell.",
        H("Matrix units of local pair arrows"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("arrow-matrix"),
                DeclarationHandle.Create(Gid + ".arrowMatrix"),
                H("Matrix unit of a local arrow"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "A local arrow has a single unit entry in its target row and source column."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("arrow-matrix-mul"),
                DeclarationHandle.Create(Gid + ".arrowMatrix_mul"),
                H("Partial composition in matrix multiplication"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Multiplying the later arrow's unit by the earlier arrow's unit returns "
                    + "the composite unit when the middle endpoints match. Mismatched "
                    + "endpoints give the zero matrix, corresponding to an absent partial composite."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("diagonal-arrow-geometry"),
                DeclarationHandle.Create(Gid + ".diagonal_arrow_geometry"),
                H("The 64 diagonal arrows and their codes"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "A diagonal arrow is uniquely determined by its common endpoint. "
                    + "The original arrow encoding stores that endpoint in both fields, so "
                    + "a cell with code x has diagonal arrow code 65x."))),
                DescribeRole.Theorem))));
}
