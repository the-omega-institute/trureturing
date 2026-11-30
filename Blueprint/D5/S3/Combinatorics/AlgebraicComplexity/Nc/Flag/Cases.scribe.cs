using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.AlgebraicComplexity.Nc.Flag;

internal sealed class CasesDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The flat case, in the form in which the later sections use it", H("The flat case, in the form in which the later sections use it"),
        Blocks(
            Describe.Lean(DescribeId.Create("result-1"),
                DeclarationHandle.Create("D5/S3/Combinatorics/AlgebraicComplexity/Nc/Flag/Cases.CaseOne"),
                H("CaseOne"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/Combinatorics/anthropic2026vp")),
                Blocks(Paragraph(Text("The flat case: all finite families of points of Euclidean spaces, with their distances, are prices."))), DescribeRole.Definition))));
}
