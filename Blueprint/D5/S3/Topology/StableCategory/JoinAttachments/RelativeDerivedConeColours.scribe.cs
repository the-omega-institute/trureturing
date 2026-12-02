using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Topology.StableCategory.JoinAttachments;

internal sealed class RelativeDerivedConeColoursDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Topology/StableCategory/JoinAttachments/RelativeDerivedConeColours";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Categorical colours of a relative derived cone",
        H("Categorical colours of a relative derived cone"),
        Blocks(
            Theorem("relative-cone-colour-transfer", "two_cover_of_relative_derived_cone",
                "Two categorical vertex colours of the base give a lower two-cover after one subdivision",
                "Keep the first colour in the base and give the second colour all exterior labels. "
                + "Project each exterior label to its second-colour support and lift the base contraction. "
                + "Its terminal image lies in a path, which contracts to its middle vertex."))));

    private static DocumentBlock Theorem(string id, string declaration, string title,
        string explanation) => Describe.Lean(
            DescribeId.Create(id),
            DeclarationHandle.Create($"{Module}.{declaration}"),
            H(title),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(
                LibraryNoteRef.Create("D5/L/Topology/trureturing2026relativeconecovers")),
            Blocks(Paragraph(Text(explanation))),
            DescribeRole.Theorem);
}
