using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.DoubleStars;

internal sealed class StarDominantThreeColorDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/DoubleStars/StarDominantThreeColor.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/EdgeLabeling/khamsehsafareh2026doublestars");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Three-color counterexamples to the double-star formula in the star-dominant regime.",
        H("Star-dominant double stars with three colors"),
        Blocks(
            Node("star-dominant-three-color-counterexamples", "star_dominant_counterexamples",
                "An infinite family above the spanning order", Family(),
                "For the three-color clause of the last sentence of Problem 9.2, take b = 2a+2. "
                + "Forces and HasCopy are the shared AffinePalette predicates. StarGraph(k) is "
                + "Mathlib's starGraph centered at the Unit vertex of Unit ⊕ Fin k. DoubleStar(a,b) "
                + "is AffinePalette.doubleStar, with adjacent centers and a and b pendant leaves. "
                + "The exact forcing order for the star with b+1 leaves is 3a+5, by OneOmissionStar.star_threshold "
                + "at m = a+1. The double star has one fewer vertex. Color the host using its residue "
                + "classes modulo sixteen. Use "
                + "the cubic cosets of the differences in the Greenwood–Gleason coloring between classes "
                + "and color zero within a class. Distinct classes with an eligible center edge have "
                + "two common neighbor classes of the omitted color. Centers in the same class have "
                + "five common neighbor classes of that color. All classes are inhabited, so in both "
                + "cases two distinct host vertices are joined to both centers in the omitted color. "
                + "Neither vertex can be in the image of the double star. Since the host permits only "
                + "one unused vertex, this contradicts the prediction of Question 1.2 for every "
                + "a in the family. The map preserves the tree edges and permits additional host edges "
                + "on its image. Colorings may use any subset of the palette. "
                + "[Problem 9.2](https://arxiv.org/html/2612.18292v1#S9.Thmtheorem2) · "
                + "[Question 1.2](https://arxiv.org/html/2612.18292v1#S1.Thmtheorem2) · "
                + "[Greenwood–Gleason, Section 4, Theorem 4](https://doi.org/10.4153/CJM-1955-001-4)",
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("khamseh-safareh-2026-problem-9-2-three-color-star-dominant"),
                    ResolutionKind.Refuted)),
            Node("sixteen-class-common-neighbors", "exists_coloring_common_neighbors",
                "Common neighbors in the omitted color", CommonNeighbors(),
                "If 16q ≤ n, the residue-class coloring has at least q vertices in every class. "
                + "Every center pair adjacent in the complement of a color graph has two distinct "
                + "common neighbor classes in that color. Taking q vertices from each class gives "
                + "a set of exactly 2q common neighbors. The same coloring works for all eligible "
                + "pairs and colors at a fixed host order.",
                DescribeRole.Theorem))));

    private static Formula Family() =>
        Bind(FormulaQuantifier.ForAll, "a", Naturals,
            new Formula.Logic(
                new Formula.Relation(D(4), FormulaRelationOperator.LessThanOrEqual, A),
                FormulaLogicOperator.Implies,
                new Formula.Logic(ExactStarThreshold(), FormulaLogicOperator.And,
                    new Formula.Logic(
                        new Formula.Relation(Seq(A, Plus, Open, LargeLeafCount, Close, Plus, D(2)),
                            FormulaRelationOperator.LessThan, Order),
                        FormulaLogicOperator.And, AvoidingColoring()))));

    private static Formula ExactStarThreshold() =>
        Call("IsLeast",
            Seq(OpenBrace, F.Id("n"), Sp, InMacro, Sp, Naturals, Sp, Mid, Sp,
                Call("Forces", D(3), Call("StarGraph", Seq(LargeLeafCount, Plus, D(1))), F.Id("n")),
                CloseBrace),
            Order);

    private static Formula AvoidingColoring() =>
        Bind(FormulaQuantifier.Exists, "chi", Call("TopEdgeLabeling", Call("Fin", Order), Call("Fin", D(3))),
            new Formula.Not(Call("HasCopy", Call("DoubleStar", A, LargeLeafCount), F.Id("chi"))));

    private static Formula CommonNeighbors()
    {
        var n = F.Id("n");
        var q = F.Id("q");
        var x = F.Id("x");
        var y = F.Id("y");
        var z = F.Id("z");
        var w = F.Id("W");
        var vertices = Call("Fin", n);
        var colors = Call("Fin", D(3));
        var g = Call("labelGraph", F.Id("chi"), F.Id("c"));
        var adj = Call("Adj", Call("compl", g), x, y);
        var common = new Formula.Logic(Call("Adj", g, x, z), FormulaLogicOperator.And,
            Call("Adj", g, y, z));
        var membership = Seq(z, Sp, InMacro, Sp, w);
        var count = new Formula.Relation(Call("card", w), FormulaRelationOperator.Equal, Seq(D(2), q));
        var witnesses = Bind(FormulaQuantifier.Exists, "W", Call("Finset", vertices),
            new Formula.Logic(count, FormulaLogicOperator.And,
                Bind(FormulaQuantifier.ForAll, "z", vertices,
                    new Formula.Logic(membership, FormulaLogicOperator.Implies, common))));
        var coloring = Bind(FormulaQuantifier.Exists, "chi", Call("TopEdgeLabeling", vertices, colors),
            Bind(FormulaQuantifier.ForAll, "c", colors,
                Bind(FormulaQuantifier.ForAll, "x", vertices,
                    Bind(FormulaQuantifier.ForAll, "y", vertices,
                        new Formula.Logic(adj, FormulaLogicOperator.Implies, witnesses)))));
        var capacity = new Formula.Relation(Seq(Num(16), q), FormulaRelationOperator.LessThanOrEqual, n);
        return Bind(FormulaQuantifier.ForAll, "n", Naturals,
            Bind(FormulaQuantifier.ForAll, "q", Naturals,
                new Formula.Logic(capacity, FormulaLogicOperator.Implies, coloring)));
    }

    private static Formula A => F.Id("a");
    private static Formula LargeLeafCount => Seq(D(2), A, Plus, D(2));
    private static Formula Order => Seq(D(3), A, Plus, D(5));
    private static Formula Naturals => Seq(Mathbb, Grp(F.Id("N")));

    private static Formula Call(string name, params Formula[] args) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. args]);

    private static Formula Bind(FormulaQuantifier quantifier, string name, Formula type, Formula body) =>
        new Formula.Bind(quantifier, FormulaIdentifier.Create(name), type, body);

    private static DocumentBlock Node(string id, string declaration, string title, Formula statement,
        string prose, DescribeRole role, OpenProblemResolutionClaim? resolution = null) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration), H(title),
            StatementSource.FromAuthor(Disp(statement)), AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(prose))), role, resolution);
}
