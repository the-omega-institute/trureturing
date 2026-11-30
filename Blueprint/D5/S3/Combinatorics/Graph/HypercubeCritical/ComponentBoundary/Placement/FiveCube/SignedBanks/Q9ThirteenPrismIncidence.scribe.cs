using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks;

internal sealed class Q9ThirteenPrismIncidenceDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A pair of synchronized three-leaf stars gives a capacity contradiction in the thirteen-pure branch of Q9.",
        H("The thirteen-pure red prism"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("q9-thirteen-pure-red-prism-exclusion"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/Q9ThirteenPrismIncidence.no_prism"),
                H("The two-colour prism layout is impossible"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("This layout occurs in the five-free-axis reduction of the 258-vertex branch of Hong, Wu and Xia’s Problem 2. https://arxiv.org/html/2610.09483v1#Thmproblem2")),
                    Paragraph(Text("The red transverse support consists of two three-leaf stars joined along the fourth transverse coordinate. Each exterior square corner has only two possible red neighbours. Exterior evenness equates the full free-word supports of the incident leaves, so permutations of the three leaf axes preserve the red component.")),
                    Paragraph(Text("A centre sees either zero or three leaves. Centres that see zero form a closed balanced cubic subset, because a centre already meeting three leaves has no other red neighbours. An axis without edges forces this subset to be empty by the uniform direction count. The two centres therefore have no free edges and no edges joining each other. Adding these four equalities to the incidence rows gives a checked integer contradiction."))),
                DescribeRole.Theorem)),
        []));
}
