using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Topology.GraphRealization;

internal sealed class SimplyConnectedDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Finite graph maps into simply connected spaces",
        H("Finite graph maps into simply connected spaces"),
        Blocks(Describe.Lean(
            DescribeId.Create("finite-graph-map-nullhomotopic-simply-connected-target"),
            DeclarationHandle.Create("D5/S3/Topology/GraphRealization/SimplyConnected.homotopic_const"),
            H("A finite graph map contracts to a prescribed point"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(
                LibraryNoteRef.Create("D5/L/Topology/trureturing2026relativeconecovers")),
            Blocks(Paragraph(Text(
                "Choose a path to the prescribed point for every vertex image. "
                + "Simple connectivity gives the endpoint-fixed edge homotopies. "
                + "Pasting on the finitely many closed faces gives one continuous homotopy."))),
            DescribeRole.Theorem))));
}
