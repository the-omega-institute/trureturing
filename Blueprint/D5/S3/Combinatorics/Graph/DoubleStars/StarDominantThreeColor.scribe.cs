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
            Node("star-dominant-double-star", "starDominantDoubleStar", "The target double star",
                Bind(FormulaQuantifier.ForAll, "a", Naturals,
                    new Formula.Relation(Call("D", A),
                        FormulaRelationOperator.Equal,
                        Call("comap", Call("leafInclusion", A), Call("balancedDoubleStar", LargeLeafCount)))),
                "The target has two centers and disjoint sets of a and 2a+2 leaves. Its vertex set "
                + "V(a) is the disjoint sum of Bool and the two leaf sets. In the balanced double star "
                + "with 2a+2 leaves at each center, keep the first a leaves on the false side and "
                + "all leaves on the true side. The restricted graph keeps the center edge and precisely "
                + "the corresponding pendant edges.", DescribeRole.Definition),
            Node("star-dominant-three-color-counterexamples", "star_dominant_counterexamples",
                "An infinite family above the spanning order", Family(),
                "For the three-color clause of the last sentence of Problem 9.2, take b = 2a+2. "
                + "The exact forcing order for the star with b+1 leaves is 3a+5. The double star has "
                + "one fewer vertex. Color the host using its residue classes modulo sixteen. Use "
                + "the cubic cosets of the differences in the Greenwood–Gleason coloring between classes "
                + "and color zero within a class. Distinct classes with an eligible center edge have "
                + "two common neighbor classes of the omitted color. Centers in the same class have "
                + "five common neighbor classes of that color. All classes are inhabited, so in both "
                + "cases two distinct host vertices are joined to both centers in the omitted color. "
                + "Neither vertex can be in the image of the double star. Since the host permits only "
                + "one unused vertex, this contradicts the prediction of Question 1.2 for every "
                + "a in the family. The map preserves the tree edges and permits additional host edges "
                + "on its image. Colorings may use any subset of the palette.", DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("khamseh-safareh-2026-problem-9-2-three-color-star-dominant"),
                    ResolutionKind.Refuted)))));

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
                Call("StarForces", Seq(LargeLeafCount, Plus, D(1)), F.Id("n")), CloseBrace),
            Order);

    private static Formula AvoidingColoring() =>
        Bind(FormulaQuantifier.Exists, "chi", Call("TopEdgeLabeling", Call("Fin", Order), Call("Fin", D(3))),
            Bind(FormulaQuantifier.ForAll, "c", Call("Fin", D(3)),
                Bind(FormulaQuantifier.ForAll, "f", Call("Embedding", Call("V", A), Call("Fin", Order)),
                    Seq(Neg, Sp, Open, new Formula.Relation(
                        Call("map", Call("D", A), F.Id("f")), FormulaRelationOperator.LessThanOrEqual,
                        Call("complement", Call("G", F.Id("chi"), F.Id("c")))), Close))));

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
