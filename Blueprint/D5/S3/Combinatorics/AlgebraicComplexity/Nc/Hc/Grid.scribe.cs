using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.AlgebraicComplexity.Nc.Hc;

internal sealed class GridDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Grid completeness of the permanent and of the Hamiltonian cycle polynomial", H("Grid completeness of the permanent and of the Hamiltonian cycle polynomial"),
        Blocks(
            Paragraph(Text("A sum over two families of bits of products of weights, one for every incidence, is a Hamiltonian cycle polynomial with affine entries, in every characteristic. For every incidence there are seven segments and ten gadgets.")),
            Describe.Lean(DescribeId.Create("result-1"),
                DeclarationHandle.Create("D5/S3/Combinatorics/AlgebraicComplexity/Nc/Hc/Grid.aeval_genHC"),
                H("aeval_genHC"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/Combinatorics/anthropic2026vp")),
                Blocks(Paragraph(Text("Substitution in the Hamiltonian cycle polynomial gives the sum over the cycles.")))))));
}
