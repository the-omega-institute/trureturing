using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.AlgebraicComplexity;

internal sealed class StatementDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact circuits and polynomial families", H("Exact circuits and polynomial families"),
        Blocks(
            Paragraph(Text("The circuit lists input and scalar gates and binary addition and multiplication gates in dependency order. The family classes bound size, variable count and degree.")),
            Describe.Lean(DescribeId.Create("result-1"),
                DeclarationHandle.Create("D5/S3/Combinatorics/AlgebraicComplexity/Statement.Computes"),
                H("Computes"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/Combinatorics/anthropic2026vp")),
                Blocks(Paragraph(Text("A variable or an arbitrary field element can occupy an input gate."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("result-2"),
                DeclarationHandle.Create("D5/S3/Combinatorics/AlgebraicComplexity/Statement.VP"),
                H("VP"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/Combinatorics/anthropic2026vp")),
                Blocks(Paragraph(Text("A single exponent bounds variable count, total degree and circuit size in the family index."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("result-3"),
                DeclarationHandle.Create("D5/S3/Combinatorics/AlgebraicComplexity/Statement.VNP"),
                H("VNP"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/Combinatorics/anthropic2026vp")),
                Blocks(Paragraph(Text("Sum over Boolean assignments to an auxiliary block of polynomially many variables."))), DescribeRole.Definition))));
}
