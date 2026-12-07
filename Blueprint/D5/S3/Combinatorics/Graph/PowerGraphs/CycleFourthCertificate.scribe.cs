using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.PowerGraphs;

internal sealed class CycleFourthCertificateDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/PowerGraphs/CycleFourthCertificate.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A finite lower bound for the fourth-power deficit of cyclic binary words.",
        H("The fourth-power cyclic deficit"),
        Blocks(
            Node("cycle-fourth-closed-walk-budget", "closedWalk_not_cost_le_ten",
                "Budget exclusion for closed walks", DescribeRole.Theorem,
                "The register stores four preceding bits. An appended one pays one unit for every zero in the register. "
                + "The search caps the length, zero, one and rise counters at eleven, five, five and two. "
                + "A verified return-cost potential prunes branches above budget ten. The rank decreases whenever "
                + "the capped state changes within budget, so the finite search covers walks of arbitrary length."),
            Node("cycle-fourth-local-charge", "cyclicCharge",
                "Charge at a cyclic position", DescribeRole.Definition,
                "A position colored one pays one unit for each of the preceding four positions colored zero. "
                + "A position colored zero pays zero."),
            Node("cycle-fourth-cyclic-budget", "cyclic_not_charge_le_ten",
                "Budget exclusion for cyclic words", DescribeRole.Theorem,
                "Seeding the register with the four bits preceding index zero makes a full period into a closed walk. "
                + "The counters record the length, the two color counts, the number of zero-to-one transitions "
                + "and the sum of the cyclic charges."))));

    private static DocumentBlock Node(string id, string name, string title, DescribeRole role, string prose) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Owner + name),
            H(title), StatementSource.FromLean(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(prose))), role);
}
