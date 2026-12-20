using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.HoffmanLondon;

internal sealed class HomCountsDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Connectedness determines the target summand along walks.",
        H("Homomorphisms into sums and blowups"),
        Blocks(
            Describe.Lean(DescribeId.Create("hoffman-london-hom-count-sum"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Graph/HoffmanLondon/HomCounts.homCount_sum"),
                H("Disjoint target sums"), StatementSource.FromLean(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The summand containing the image of one vertex contains the entire image."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("hoffman-london-hom-count-copies"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Graph/HoffmanLondon/HomCounts.homCount_copies"),
                H("Indexed copies"), StatementSource.FromLean(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A map chooses one copy index and a homomorphism to the base graph."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("hoffman-london-hom-count-blowup"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Graph/HoffmanLondon/HomCounts.homCount_blowup"),
                H("Independent blowups"), StatementSource.FromLean(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Projection gives a base homomorphism. Each source vertex chooses its own copy of the projected vertex."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("hoffman-london-hom-count-le"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Graph/HoffmanLondon/HomCounts.homCount_le"),
                H("Bound by all vertex maps"), StatementSource.FromLean(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Forgetting adjacency is injective."))),
                DescribeRole.Theorem)
        )));
}
