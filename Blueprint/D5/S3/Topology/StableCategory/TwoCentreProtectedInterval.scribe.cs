using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Topology.StableCategory;

internal sealed class TwoCentreProtectedIntervalDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Gap selection outside protected consecutive links",
        H("Gap selection outside protected consecutive links"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("two-centre-gap-endpoint"),
                DeclarationHandle.Create("D5/S3/Topology/StableCategory/TwoCentreProtectedInterval.exists_unprotected_gap_endpoint"),
                H("Find a fold outside a protected pair or triple"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(
                    LibraryNoteRef.Create("D5/L/Topology/trureturing2026trianglefreedualblocks")),
                Blocks(Paragraph(Text("Two adjacent holes yield a long-gap endpoint. An isolated hole in the interior has two eligible neighbours of distinct residues. The path endpoints give the stated exception for a protected pair and require the middle residue for a protected triple."))),
                DescribeRole.Theorem))));
}
