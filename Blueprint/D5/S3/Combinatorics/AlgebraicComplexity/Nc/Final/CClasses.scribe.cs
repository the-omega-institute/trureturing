using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.AlgebraicComplexity.Nc.Final;

internal sealed class CClassesDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The classes VP and VNP", H("The classes VP and VNP"),
        Blocks(
            Describe.Lean(DescribeId.Create("result-1"),
                DeclarationHandle.Create("D5/S3/Combinatorics/AlgebraicComplexity/Nc/Final/CClasses.bits_inr"),
                H("bits_inr"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/Combinatorics/anthropic2026vp")),
                Blocks(Paragraph(Text("Valiant's classes over a commutative semiring: families of polynomials with polynomially many variables, polynomial degree and circuits of polynomial size; and sums of such polynomials over all values 0, 1 of some of the variables.")))))));
}
