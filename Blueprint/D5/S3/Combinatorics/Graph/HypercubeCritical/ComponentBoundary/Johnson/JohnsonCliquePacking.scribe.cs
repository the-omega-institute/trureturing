using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Johnson;

internal sealed class JohnsonCliquePackingDocument : IScribeDocumentDefinition
{
    private const string Module =
        "D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Johnson/JohnsonCliquePacking";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Cliques and facet-disjoint pairs in Johnson graphs",
        H("A common facet or a common coface"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("johnson-clique-dichotomy"),
                DeclarationHandle.Create(Module + ".johnson_clique_dichotomy"),
                H("A Johnson clique is concentrated around a facet or a coface"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Consider a finite family of (k+1)-sets in which any two distinct members meet in k elements. Fix two distinct members A and B. Either every member contains A ∩ B, or every member is contained in A ∪ B.")),
                    Paragraph(Text("If some member C misses an element of A ∩ B, the two k-element intersections C ∩ A and C ∩ B together cover C. A member D that contains A ∩ B and extends outside A ∪ B meets A ∪ B precisely in A ∩ B. It would therefore meet C in fewer than k elements, a contradiction."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("q9-facet-disjoint-pair"),
                DeclarationHandle.Create(Module + ".nine_label_tetrahedral_packing"),
                H("Seven tetrahedra on nine labels contain a facet-disjoint pair"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("For a common triangle, each member has precisely one extra label and there are six extra labels. Within a common five-set there are five distinct four-subsets. A family of at least seven distinct four-sets must therefore contain two whose intersection has at most two elements.")),
                    Paragraph(Text("In the signed exterior model for Hong–Wu–Xia Problem 2, a tetrahedron meeting three occupied triangles coherently permits a boundary replacement. Two tetrahedra whose intersection has at most two labels alter disjoint triangle sites, so the two replacements commute. This is the pair selection step used when reducing the twenty-face Hodge endpoint to sixteen faces."))),
                DescribeRole.Theorem)),
        []));
}
