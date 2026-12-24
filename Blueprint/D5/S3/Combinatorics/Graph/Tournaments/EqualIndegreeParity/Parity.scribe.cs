using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Tournaments.EqualIndegreeParity;

internal sealed class EqualIndegreeParityOrientationDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/Tournaments/EqualIndegreeParity/Parity.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Sorted odd selections with alternating label parity induce regular tournaments.",
        H("The parity tournament and its regular induced selections"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("parity-tournament-orientation"),
                DeclarationHandle.Create(Prefix + "tournament"),
                H("Parity tournament orientation"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("An increasing pair is oriented forward exactly when the labels have the same parity. A decreasing pair is oriented forward in the listed order exactly when the label parities differ."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("parity-tournament-regular-selection"),
                DeclarationHandle.Create(Prefix + "regular_of_sorted_alternating"),
                H("Regularity of a sorted alternating selection"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Suppose the selected set has 2k + 1 vertices and consecutive labels in increasing order have opposite parities. The vertex at index i has floor(i/2) earlier and k − floor(i/2) later incoming neighbors. Every selected vertex therefore has induced indegree k."))),
                DescribeRole.Theorem)),
        []));
}
