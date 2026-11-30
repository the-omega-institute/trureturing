using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks;

internal sealed class Q9ThirteenSiblingExclusionDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Transverse cube actions give Cases 37 and 48 the same red star as Case 27.",
        H("Transverse transport of the two red star distributions"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("q9-thirteen-pure-cases37-and48-exclusion"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/Q9ThirteenSiblingExclusion.excludes_siblings"),
                H("Cases 37 and 48 are impossible"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Transverse coordinate permutations and even translations send the red supports of Cases 37 and 48 to the Case 27 support. These actions preserve the chosen parity and the restrictions on distance-two contacts. Two exterior Huang rows synchronize the three mixed blue banks in each transported layout.")),
                    Paragraph(Text("The red star still has the two Case 27 coefficient distributions. The first gives only 30 red chosen vertices. In both transported blue layouts, the second gives a common bound of 127 for the total chosen population. The 258-vertex branch of Hong, Wu and Xia’s Problem 2 requires 129. https://arxiv.org/html/2610.09483v1#Thmproblem2"))),
                DescribeRole.Theorem)),
        []));
}
