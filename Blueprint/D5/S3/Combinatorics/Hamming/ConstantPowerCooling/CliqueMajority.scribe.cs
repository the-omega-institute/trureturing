using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Hamming.ConstantPowerCooling;

internal sealed class CliqueMajorityDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Hamming/ConstantPowerCooling/CliqueMajority.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Equality in Hajnal's clique lemma makes pairwise compatibility sufficient for gluing.",
        H("Majority in tight families of maximum cliques"),
        Blocks(
            Describe.Lean(DescribeId.Create("tight-subfamily"),
                DeclarationHandle.Create(Prefix + "tight_clique_subfamily"),
                H("Equality descends to every nonempty subfamily"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Adding a maximum clique increases the union by at least the loss from the common core. "
                    + "Hajnal's lower bound and equality for the final family force equality at every earlier step."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("tight-majority"),
                DeclarationHandle.Create(Prefix + "tight_clique_majority"),
                H("Majority preserves maximum size"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Take the vertices lying in at least two of three chosen cliques. Any two of these vertices "
                    + "share a clique. The union, majority and intersection sizes sum to three times the clique "
                    + "size, so equality for this triple makes the majority a maximum clique."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("pairwise-gluing"),
                DeclarationHandle.Create(Prefix + "tight_clique_pairwise_gluing"),
                H("Combining constraints on clique vertices"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Assume the family contains every maximum clique in its union. If each subsystem of at most "
                    + "two constraints admits a clique whose vertices satisfy that subsystem, all constraints admit "
                    + "one such clique. Delete three distinct constraints in turn and take the majority of the three "
                    + "solutions. Each constraint holds on at least two solutions. This gives the gluing step of "
                    + "Research 23 without choosing a complement matching."))), DescribeRole.Theorem)),
        [DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Combinatorics/Hamming/ConstantPowerCooling/ForcedCoreProduct"))]));
}
