using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.AlgebraicComplexity.Nc;

internal sealed class PermCoeffDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The permanent as a coefficient", H("The permanent as a coefficient"),
        Blocks(
            Paragraph(Text("The permanent of a matrix is the coefficient of the product of all variables in the product of the linear forms given by the rows. This coefficient does not change modulo the squares of the variables.")),
            Describe.Lean(DescribeId.Create("result-1"),
                DeclarationHandle.Create("D5/S3/Combinatorics/AlgebraicComplexity/Nc/PermCoeff.mk_gadget"),
                H("mk_gadget"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/Combinatorics/anthropic2026vp")),
                Blocks(Paragraph(Text("Modulo squares, a product of two linear forms in four variables has only two terms.")))))));
}
