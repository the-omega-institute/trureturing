using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.FiniteGeometry;

internal sealed class FrasserFlagAutomorphismsDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Geometry/FiniteGeometry/FrasserFlagAutomorphisms.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/GraphMetrics/frasser2026flagexpansion");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Expanded flag graph automorphisms are exactly incidence automorphisms with independent point-fiber permutations.",
        H("Automorphisms of expanded flag graphs"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("frasser-expanded-flag-graph"), DeclarationHandle.Create(Prefix + "graph"),
                H("The expanded graph"), StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Source),
                Blocks(
                    Paragraph(Text("Definition 3.1 specifies the expansion, with Definition 2.2 giving the flag graph at K = 1. In Theorem 4.1 Frasser starts with a symmetric 2-(v,k,1) design and expands each point to a clique of size K. The vertex set is the disjoint union of the point-coordinate pairs and the incident point-block pairs.")),
                    Paragraph(Text("Distinct point clones are adjacent exactly when they have the same point. Distinct flags are adjacent exactly when they have the same block. A point clone and a flag are adjacent exactly when they have the same point."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("frasser-flag-automorphism-classification"),
                DeclarationHandle.Create(Prefix + "classification"),
                H("Unique incidence and coordinate permutations"), StatementSource.FromAuthor(Disp(Classification())),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Problem 3 in §6.5, p. 21 of arXiv:2612.17499v1 asks for the automorphism group and how design automorphisms extend. The classification applies to any point-block incidence relation with at least three incident points per block and K positive. In Frasser's setting the common block size k is at least three.")),
                    Paragraph(Text("For K at least two, the nonsingleton classes of equal closed neighborhoods are exactly the point fibers. Flags in different blocks are nonadjacent. Two distinct flags in the same block see different points, and the neighborhood of an incident flag also contains a flag at another point of that block. For K equal to one, every flag lies in a block triangle. Distinct neighbors of a point are flags belonging to that point in different blocks, so they do not form a triangle with it.")),
                    Paragraph(Text("Among flags, equality or adjacency recovers the block classes. An edge between a recovered point class and a block class exists exactly for an incident point-block pair. Each flag then has its image forced by the images of its point and block. Within a point fiber the image coordinates give a permutation of Fin K.")),
                    Paragraph(Text("Conversely, applying the incidence permutations to the point and block coordinates of flags and the chosen coordinate permutations to clones preserves and reflects all three types of adjacency. Each incidence automorphism lifts by taking identity coordinate permutations.")),
                    Paragraph(Text("With K = 1 and complete incidence on two points p0, p1 and two blocks b0, b1, the graph is the six-cycle in the order p0, (p0, b0), (p1, b0), p1, (p1, b1), (p0, b1). A one-step rotation sends p0 to a flag and lies outside the image of lift, which preserves the two vertex sorts. Thus allowing blocks with only two points can break the classification even for positive K.")),
                    Paragraph(Text("With K = 0 and complete incidence on three points and two blocks, there are no point vertices and the flags form two disjoint block triangles. Swapping two flags in the first triangle and fixing the second is an automorphism. Fixing every flag of the second block forces the common point permutation of any lift to be the identity, which rules out the swap. Thus the classification can fail at K = 0 even with three points per block. Both examples are verified by finite adjacency enumeration."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("frasser-2026-expanded-flag-graph-automorphisms"),
                    ResolutionKind.Proved,
                    [DeclarationHandle.Create(Prefix + "lift_comp")])),
            Describe.Lean(
                DescribeId.Create("frasser-flag-automorphism-composition"),
                DeclarationHandle.Create(Prefix + "lift_comp"),
                H("Composition in the classification"), StatementSource.FromAuthor(Disp(Composition())),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Apply the second automorphism first. The point and block permutations compose in that order. At a source point p, the second coordinate permutation at p is followed by the first coordinate permutation at the image of p under the second point map.")),
                    Paragraph(Text("Projection to the incidence automorphism is a homomorphism. Its kernel is the product of the fiber symmetric groups, and the identity-coordinate lift is a homomorphic section. Conjugation by that lift reindexes the factors by the point permutation, giving the semidirect product."))),
                DescribeRole.Theorem))));

    private static Formula Call(string name, params Formula[] args) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. args]);

    private static Formula Eqn(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.Equal, right);

    private static Formula ForEach(string binder, Formula type, Formula body) =>
        Seq(Forall, Sp, F.Id(binder), Sp, Colon, Sp, type, Comma, Sp, body);

    private static Formula Classification()
    {
        Formula i = F.Id("I"), k = F.Id("K"), a = F.Id("a"), d = F.Id("d");
        Formula unique = Seq(Exists, Bang, Sp, d, Sp, Colon, Sp,
            Call("AutomorphismData", i, k), Comma, Sp, Eqn(Call("lift", d), a));
        Formula graphAut = Call("Aut", Call("graph", i, k));
        Formula positive = new Formula.Relation(D(0), FormulaRelationOperator.LessThan, k);
        Formula hypotheses = new Formula.Logic(Call("ThreePoints", i), FormulaLogicOperator.And, positive);
        return new Formula.Logic(hypotheses, FormulaLogicOperator.Implies, ForEach("a", graphAut, unique));
    }

    private static Formula Composition()
    {
        Formula d = F.Id("d"), e = F.Id("e");
        Formula data = Call("AutomorphismData", F.Id("I"), F.Id("K"));
        return ForEach("d", data, ForEach("e", data,
            Eqn(Call("lift", Call("comp", d, e)), Seq(Call("lift", d), Sp, Circ, Sp, Call("lift", e)))));
    }
}
