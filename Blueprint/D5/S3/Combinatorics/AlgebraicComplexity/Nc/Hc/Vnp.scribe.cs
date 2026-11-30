using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.AlgebraicComplexity.Nc.Hc;

internal sealed class VnpDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The Hamiltonian cycle polynomial is in VNP", H("The Hamiltonian cycle polynomial is in VNP"),
        Blocks(
            Paragraph(Text("A cycle through all vertices is written as the order in which it visits them from a fixed first vertex on, with one bit for every position and vertex. A product of local tests singles out the bit tables that are such orders.")),
            Describe.Lean(DescribeId.Create("result-1"),
                DeclarationHandle.Create("D5/S3/Combinatorics/AlgebraicComplexity/Nc/Hc/Vnp.quartic_bound"),
                H("quartic_bound"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/Combinatorics/anthropic2026vp")),
                Blocks(Paragraph(Text("A polynomial bound in the form of the definition of VP.")))))));
}
