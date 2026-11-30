using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks;

internal sealed class Q9ThirteenCase27Document : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The two free-axis orbits of a two-mode red star both violate the size of the cubic pair.",
        H("Two leaf distributions in the thirteen-pure branch"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("q9-thirteen-pure-case27-exclusion"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/Q9ThirteenCase27.no_case27"),
                H("The Case 27 layout is impossible"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("The three common blue banks share one free-word support. A free translation places a common point at zero, which confines the two red Huang fields to the five neighbours of the all-ones word.")),
                    Paragraph(Text("Two leaf receiver rows and four centre rows depend only on the multiset of the five red coefficient pairs. Cubicity and exterior evenness leave two possible multisets. In the first, the nonzero coefficient pairs lie on the two coordinate axes. The chosen red support then has 30 vertices, below the required 33.")),
                    Paragraph(Text("In the second multiset, the four nonzero pairs are the four sign pairs. The chosen red support and the opposite receivers in transverse bank zero forbid blue contacts. The three common blue banks must all clear those forbidden positions. Over all free-axis orderings the two chosen supports together have at most 127 vertices. The normalized branch of Hong, Wu and Xia’s Problem 2 requires 129. https://arxiv.org/html/2610.09483v1#Thmproblem2"))),
                DescribeRole.Theorem)),
        []));
}
