using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.SpectralGraph;

internal sealed class LaplacianConeDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Preservation of simplicity under coning",
        H("Preservation of simplicity under coning"),
        Blocks(Describe.Lean(
            DescribeId.Create("cone-simple-lap-spectrum"),
            DeclarationHandle.Create("D5/S3/Combinatorics/SpectralGraph/LaplacianCone.cone_simple_lap_spectrum"),
            H("Preservation of simplicity under coning"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/LinearAlgebra/aguilar2020strongly")),
            Blocks(Paragraph(Text(
                "Suppose a graph has simple real Laplacian spectrum and its complement is connected. "
                + "The old order is excluded from the old spectrum. At the new order an eigenvector is "
                + "determined by its apex coordinate, while at every other nonzero eigenvalue it "
                + "restricts to an old eigenvector with eigenvalue one less. The cone is connected, so "
                + "its zero eigenspace is a line."))),
            DescribeRole.Theorem))));
}
