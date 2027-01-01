using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.Computability.HalfDuplex;

internal sealed class ConnectedSenderDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S0/Computability/HalfDuplex/ConnectedSender.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "When do private views force the same speaker?",
        H("Exactly one sender on a reachability graph"),
        Blocks(
            Paragraph(Text("Let the left and right vertices be the private views appearing in at least one jointly reachable pair. Join two vertices by an edge when that pair is reachable. Exactly one endpoint sends on every edge.")),
            Paragraph(Text("Complement the send bit on the right. The resulting labels agree along each edge and therefore along every walk. Conversely a Boolean choice for each connected component realizes the local send rules. Views that occur in no pair are not counted.")),
            Describe.Lean(DescribeId.Create("local-actions-equiv"),
                DeclarationHandle.Create(Prefix + "localActionsEquiv"),
                H("Local send actions correspond to component choices"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The correspondence is a bijection on arbitrary types, with no choice of marked anchor required."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("forced-same-iff"),
                DeclarationHandle.Create(Prefix + "forced_same_iff"),
                H("Forced agreement is equivalent to reachability"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A walk forces equal normalized labels. If two views are disconnected, choose different labels for their components."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("card-local-actions"),
                DeclarationHandle.Create(Prefix + "card_localActions"),
                H("Finite assignment count"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For c components of the active graph there are exactly 2^c valid action pairs; each component contributes one independent bit."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("three-pairs-uniform"),
                DeclarationHandle.Create(Prefix + "three_pairs_uniform"),
                H("Three pairs force uniformity"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The three reachable pairs form a path through all four views. The missing fourth pair does not break the path."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("diagonal-pairs-nonuniform"),
                DeclarationHandle.Create(Prefix + "diagonal_pairs_nonuniform"),
                H("Deleting the bridge permits distinct speakers"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The diagonal pairs split into two components, and assigning opposite speaker directions is valid."))),
                DescribeRole.Theorem)
        )));
}
