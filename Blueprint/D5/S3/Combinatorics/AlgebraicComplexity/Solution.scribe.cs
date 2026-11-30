using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.AlgebraicComplexity;

internal sealed class SolutionDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact algebraic circuit lower bounds", H("Exact algebraic circuit lower bounds"),
        Blocks(
            Paragraph(Text("One positive exponent constant works for the Hamiltonian cycle family over every field and for the permanent outside characteristic two. The class inclusion is strict over every field.")),
            Describe.Lean(DescribeId.Create("result-1"),
                DeclarationHandle.Create("D5/S3/Combinatorics/AlgebraicComplexity/Solution.mainTheorem"),
                H("mainTheorem"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/Combinatorics/anthropic2026vp")),
                Blocks(Paragraph(Text("The threshold may depend on the characteristic. The exponent constant is common to all fields.")))),
            Describe.Lean(DescribeId.Create("result-2"),
                DeclarationHandle.Create("D5/S3/Combinatorics/AlgebraicComplexity/Solution.separation"),
                H("separation"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/Combinatorics/anthropic2026vp")),
                Blocks(Paragraph(Text("VP and VNP use the same finite-variable families and exact polynomial identity throughout the proof.")))))));
}
