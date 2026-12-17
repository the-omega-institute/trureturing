using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.EdgeLabeling;

internal sealed class LauConjecture31RefutationDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/EdgeLabeling/LauConjecture31Refutation.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/EdgeLabeling/lau2026cutmergependant");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A triangle with three leaves at each hub has ordinary chromatic number three and local antimagic total chromatic number four. Its one-member disjoint union has the same minimum.",
        H("Lau's Conjecture 3.1 on local antimagic total labelings"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("lau-lat-minimum"),
                DeclarationHandle.Create(Prefix + "HasLATNumber"),
                H("The attained local antimagic total minimum"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(
                    Paragraph(Text(
                        "For a finite simple graph G, use one bijection from the disjoint sum of vertices and unordered edges "
                        + "onto the inclusive interval from 1 through the vertex count plus the edge count. "
                        + "A vertex weight is its own label plus the labels of the edges in its incidence set. "
                        + "Admissibility requires unequal weights at every pair of adjacent vertices.")),
                    Paragraph(Text(
                        "HasLATNumber G n says that every admissible labeling produces at least n distinct vertex weights "
                        + "and that an admissible labeling produces exactly n. Each distinct weight is counted once."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("lau-disjoint-union"),
                DeclarationHandle.Create(Prefix + "disjointUnion"),
                H("Disjoint union on a family of vertex types"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text(
                    "A vertex of disjointUnion is a component index paired with a vertex in that component. "
                    + "Each component graph is mapped along its inclusion into this dependent sum. "
                    + "The supremum of the mapped graphs has the edges of the components, with no edges between distinct indices."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("lau-conjecture-three-one"),
                DeclarationHandle.Create(Prefix + "claim"),
                H("The two assertions of Conjecture 3.1"),
                StatementSource.FromAuthor(Disp(new Formula.Logic(
                    F.Id("claim"), FormulaLogicOperator.Iff, Par(ClaimBody())))),
                AssessedProvenance.FromLiterature(Source),
                Blocks(
                    Paragraph(Text(
                        "Conjecture 3.1 on page 13 says “Every connected unicyclic tripartite graph G satisfies χlat(G) = 3. "
                        + "More generally, if G is a disjoint union of finitely many connected unicyclic tripartite graphs, then χlat(G) = 3.”")),
                    Paragraph(Text(
                        "IsUnicyclic includes connectedness and equality of the vertex and edge counts. "
                        + "The preceding discussion describes odd-cycle examples and distinguishes the bipartite case. "
                        + "The ordinary chromatic number condition is therefore written as equality to three. "
                        + "The union clause allows any finite index type and finite vertex type in each component, "
                        + "including a family with one member. The conjecture states no extra order bound or component count. "
                        + "The labeling in its conclusion covers the whole union."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("lau-conjecture-three-one-result"),
                DeclarationHandle.Create(Prefix + "result"),
                H("Refutation of Lau’s Conjecture 3.1"),
                StatementSource.FromAuthor(Disp(new Formula.Not(Par(ClaimBody())))),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "Attach three leaves to each vertex of a triangle. This connected graph has twelve vertices, "
                        + "twelve edges and ordinary chromatic number three. The indexed edges enumerate the unordered Mathlib "
                        + "edges once, and the index sets of the incident edges agree at every vertex. "
                        + "Consequently the indexed weight calculation applies to every admissible total labeling.")),
                    Paragraph(Text(
                        "If there were at most three weights, the three distinct hub weights would account for all of them. "
                        + "Let a and b be the two smallest. Their sum is at least 67 because the two hubs use eleven distinct "
                        + "labels in total and count their shared edge label twice. The nine leaves use eighteen distinct labels, "
                        + "so their weights sum to at most 279. The three leaves at the lightest hub each weigh at least b, "
                        + "and the other six each weigh at least a. This gives 2a + b ≤ 93 and hence a ≤ 26 and b ≥ 41. "
                        + "The three leaves at that hub sum to at most a + 69 by counting their edge labels in the hub weight "
                        + "and adding at most 22 + 23 + 24 for their own labels. Their sum would then be at most 95 and at least 123.")),
                    Paragraph(Text(
                        "For attainment, label the hubs A, B, C by 1, 2, 3 and the triangle edges AB, BC, CA by 4, 5, 6. "
                        + "Use pendant edge labels 7 through 15 in consecutive triples at A, B, C. "
                        + "Assign each leaf 31 minus its incident edge label, using the nine remaining labels 16 through 24. "
                        + "Every leaf weighs 31 and the hubs weigh 35, 44 and 56. This gives the exact minimum four.")),
                    Paragraph(Text(
                        "The graph itself contradicts the connected assertion. The disjoint union indexed by Unit "
                        + "is isomorphic to it. The isomorphism transports the global label bijection, incidence sums, "
                        + "adjacency condition and the set of distinct weights, so the singleton union also has minimum four. "
                        + "That union contradicts the second sentence on its own."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("lau-2026-conjecture-three-one"),
                    ResolutionKind.Refuted)))));

    private static Formula ClaimBody()
    {
        var vertex = F.Id("V");
        var graph = F.Id("G");
        var index = F.Id("I");
        var fiber = F.Id("B");
        var i = F.Id("i");
        var family = F.Id("H");
        var type = new Formula.NamedConstant(FormulaIdentifier.Create("Type"));
        var connected = All("V", type, Instance(Call("Finite", vertex),
            All("G", Call("SimpleGraph", vertex), Implies(InClass(graph), Call("HasLATNumber", graph, D(3))))));
        var fiberFinite = All("i", index, Call("Finite", new Formula.Apply(fiber, [i])));
        var familyType = new Formula.TypeArrow(Typed("i", index), Call("SimpleGraph", new Formula.Apply(fiber, [i])));
        var componentClass = All("i", index, InClass(new Formula.Apply(family, [i])));
        var union = All("I", type, Instance(Call("Finite", index),
            All("B", new Formula.TypeArrow(index, type), Instance(fiberFinite,
                All("H", familyType, Implies(Par(componentClass),
                    Call("HasLATNumber", Call("disjointUnion", family), D(3))))))));
        return new Formula.Logic(Par(connected), FormulaLogicOperator.And, Par(union));
    }

    private static Formula InClass(Formula graph) => Par(new Formula.Logic(
        Call("IsUnicyclic", graph), FormulaLogicOperator.And,
        new Formula.Relation(Call("chromaticNumber", graph), FormulaRelationOperator.Equal, D(3))));
    private static Formula Call(string name, params Formula[] args) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. args]);
    private static Formula All(string name, Formula type, Formula body) =>
        Seq(Forall, Sp, Typed(name, type), Comma, Sp, body);
    private static Formula Typed(string name, Formula type) => Par(Seq(F.Id(name), Colon, Sp, type));
    private static Formula Instance(Formula type, Formula body) =>
        Seq(OpenBracket, type, CloseBracket, Comma, Sp, body);
    private static Formula Implies(Formula a, Formula b) => new Formula.Logic(a, FormulaLogicOperator.Implies, b);
    private static Formula Par(Formula body) => Seq(Open, body, Close);
}
