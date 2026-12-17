using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.Klein64.PhysicalReadoutPermutations;

internal sealed class EdgeFlipGroupDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Quantum/AURICOmega/Klein64/PhysicalReadoutPermutations/EdgeFlipGroup";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The group of realizable ordered-cell permutations",
        H("The group of realizable ordered-cell permutations"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("physically-realizable-cell-permutation-group"),
                DeclarationHandle.Create(Owner + ".physically_realizable_semidirect_product"),
                H("The semidirect product acts faithfully on ordered cells"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Take the group of functions from unordered pairs of distinct labels to the cyclic group of order two. A label permutation acts on this group by pulling back the edge along the inverse label permutation.")),
                    Paragraph(Text("The semidirect product acts injectively on the ordered cells. Its image consists precisely of the readout permutations realizable on every input density.")),
                    Paragraph(Text("There are two choices for each unordered pair of distinct labels. In dimension d the order of the full group is d factorial times two to the power d choose two."))),
                DescribeRole.Theorem))));
}
