using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic;

internal sealed class AndreiefDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Andréief's identity for two finite evaluation determinants.",
        H("Integrating a product of determinants"),
        Blocks(Describe.Lean(
            DescribeId.Create("integral-det-mul-det"),
            DeclarationHandle.Create("D5/S3/Analytic/Andreief.integral_det_mul_det"),
            H("Andréief's identity"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/Analysis/forrester2019andreief")),
            Blocks(Paragraph(Text(
                "Integrate the product of two evaluation determinants against a finite product "
                + "of copies of the same sigma-finite measure. If all mixed products of the scalar "
                + "functions are integrable, the result is the determinant of their pairwise "
                + "integrals times the factorial of the dimension. Expand both determinants, "
                + "integrate each product of coordinate functions, and use column permutation "
                + "of the mixed pairing matrix to sum the two signs."))),
            DescribeRole.Theorem))));
}
