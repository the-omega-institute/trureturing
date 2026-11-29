using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.DecayRamsey.Supplier;

internal sealed class RecursiveColoringDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Recursive triangle-free coloring from palette packings.",
        H("The recursive palette coloring"),
        Blocks(
            Describe.Lean(DescribeId.Create("recursive-palette-certificate"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Graph/DecayRamsey/Supplier/RecursiveColoring.recursivePaletteCertificate"),
                H("A certificate from the internal and crossing edges"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/Combinatorics/openai2026multicolortriangleramsey")),
                Blocks(Paragraph(Text("Given a triangle-free base coloring whose label graphs are j-colorable, a separated family of palettes and a coordinate covering with H at least j, the recursive labeling has the palette block certificate. Its conditions cover the internal label graphs and the active colors on edges crossing between blocks."))),
                DescribeRole.Definition)),
        []));
}
