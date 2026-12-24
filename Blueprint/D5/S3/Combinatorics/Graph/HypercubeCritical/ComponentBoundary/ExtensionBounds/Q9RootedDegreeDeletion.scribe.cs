using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.ExtensionBounds;

internal sealed class Q9RootedDegreeDeletionDocument : IScribeDocumentDefinition
{
    private const string Module =
        "D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/ExtensionBounds/Q9RootedDegreeDeletion";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "An extension bound for a rooted cubic component in the nine-cube",
        H("Subcubic extensions of a 102-point component"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("q9-rooted-degree-deletion-support"),
                DeclarationHandle.Create(Module + ".coreSupport"),
                H("The cubic support in little-endian coordinates"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The listed vertices have three neighbors each within the support. "
                    + "They leave 175 vertices outside the closed neighborhood."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("q9-rooted-degree-deletion-claim"),
                DeclarationHandle.Create(Module + ".claim"),
                H("A proposed extension of an automorphic image above 233 vertices"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The extension contains an image of the support under a cube automorphism "
                    + "and every vertex has induced degree at most three."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("q9-rooted-degree-deletion-result"),
                DeclarationHandle.Create(Module + ".result"),
                H("Every such extension has at most 233 vertices"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Each vertex of the cubic support has reached the degree limit. An extension "
                        + "can therefore add vertices only outside its closed neighborhood. In that "
                        + "residual graph, a retained vertex of degree d greater than three forces "
                        + "at least d minus three of its neighbors to be omitted. If the vertex is "
                        + "itself omitted, its omission covers that same requirement.")),
                    Paragraph(Text(
                        "Nonnegative integer weights give a combined requirement of 91,696. "
                        + "The contribution per omitted vertex is at most 2,048 plus a vertex-specific "
                        + "allowance. The allowances total 3,588 even if all are charged. Hence at "
                        + "least 44 residual vertices are omitted and the extension has at most "
                        + "102 + 175 minus 44 vertices.")),
                    Paragraph(Text(
                        "Pulling an extension back along a cube automorphism preserves its "
                        + "cardinality and induced degrees. The bound excludes this entire orbit "
                        + "as a component of a 258-vertex subcubic candidate in Hong, Wu and Xia's "
                        + "Problem 2. https://arxiv.org/html/2610.09483v1#Thmproblem2"))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.NarrativeReference.ToDocument(GidRef.Create(
                "D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Q9StarDegreeDeletion"))
        ]));
}
