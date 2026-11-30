using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Topology.StableCategory.JoinAttachments;

internal sealed class RelativeConeExteriorDistanceDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Topology/StableCategory/JoinAttachments/RelativeConeExteriorDistance";
    private const string Note = "D5/L/Topology/trureturing2026relativeconecovers";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exterior transitions in a relative derived cone",
        H("Exterior transitions in a relative derived cone"),
        Blocks(Describe.Lean(
            DescribeId.Create("relative-cone-fixed-literal-trace"),
            DeclarationHandle.Create($"{Module}.positive_of_fixed_literal_coface"),
            H("A fixed literal trace constrains exterior transitions"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(LibraryNoteRef.Create(Note)),
            Blocks(Paragraph(Text(
                "An order map that fixes a literal trace must keep that trace in the image of each of its cofaces. "
                + "A purely exterior face is incomparable to every literal face. "
                + "This forces any flag below such a coface, and any flag containing it, to retain some old support in its image."))),
            DescribeRole.Theorem),
        Describe.Lean(
            DescribeId.Create("relative-cone-exterior-comparability-distance"),
            DeclarationHandle.Create($"{Module}.singleton_literal_exterior_edist"),
            H("A literal support and its exterior label have distance four"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(LibraryNoteRef.Create(Note)),
            Blocks(Paragraph(Text(
                "In the comparability graph on nonempty chains, no walk of length at most three connects a fully literal flag to a purely exterior flag. "
                + "The four-step walk through the mixed face containing a support and its label attains the bound for their singleton flags."))),
            DescribeRole.Theorem))));
}
