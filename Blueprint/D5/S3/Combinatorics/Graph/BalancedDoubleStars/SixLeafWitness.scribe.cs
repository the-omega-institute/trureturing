using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.BalancedDoubleStars;

internal sealed class SixLeafWitnessDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/BalancedDoubleStars/SixLeafWitness.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/EdgeLabeling/khamsehsafareh2026doublestars");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The balanced double star with six leaves at each center in a three-colored complete graph.",
        H("A spanning double-star obstruction on fourteen vertices"),
        Blocks(
            Node("balanced-double-star-spanning-copy", "HasSpanningCopy", "Spanning copy",
                Bind(FormulaQuantifier.ForAll, "a", Naturals,
                    Bind(FormulaQuantifier.ForAll, "chi", Call("Coloring", A),
                        Seq(Call("HasSpanningCopy", Chi), Iff,
                            Bind(FormulaQuantifier.Exists, "c", Call("Fin", D(3)),
                                Bind(FormulaQuantifier.Exists, "f", Call("Equiv", Call("V", A), Call("Fin", Order)),
                                    Seq(Call("map", Call("D", A, A), F.Id("f")), Le,
                                        Call("complement", Call("G", Chi, F.Id("c"))))))))),
                "The source vertex set V(a) consists of two centers and two disjoint sets of a leaves. "
                + "The edge map must land in the complement of the graph of the omitted color. "
                + "The bijection makes the copy spanning and additional host edges impose no condition.",
                DescribeRole.Definition),
            Node("balanced-double-star-criterion-test", "hasSpanningCopyCheck", "Finite test",
                Bind(FormulaQuantifier.ForAll, "a", Naturals,
                    Bind(FormulaQuantifier.ForAll, "chi", Call("Coloring", A),
                        Seq(Call("hasSpanningCopyCheck", Chi), Eq,
                            Call("decide", Bind(FormulaQuantifier.Exists, "c", Call("Fin", D(3)),
                                Bind(FormulaQuantifier.Exists, "x", Call("Fin", Order),
                                    Bind(FormulaQuantifier.Exists, "y", Call("Fin", Order),
                                        Call("CriterionAt", Chi, F.Id("c"), F.Id("x"), F.Id("y"))))))))),
                "The centers are distinct, their edge omits c, their degrees in color c are at most a, "
                + "and their neighbor sets in color c are disjoint.",
                DescribeRole.Definition),
            Node("balanced-double-star-criterion", "hasSpanningCopy_iff_criterion",
                "The balanced zero-slack criterion",
                Bind(FormulaQuantifier.ForAll, "a", Naturals,
                    Bind(FormulaQuantifier.ForAll, "chi", Call("Coloring", A),
                        Seq(Call("HasSpanningCopy", Chi), Iff,
                            Seq(Call("hasSpanningCopyCheck", Chi), Eq, Op("true"))))),
                "In the reverse direction, choose a leaves at the first center by extending the "
                + "second center's omitted-color neighbor set within the vertices available to "
                + "the first center. The remaining a vertices are leaves at the second center. "
                + "This proves the zero-slack balanced case of Lemma 2.2 and also allows zero leaves.",
                DescribeRole.Theorem),
            Node("balanced-double-star-six-witness-predicate", "SixWitness", "Six-leaf witness condition",
                Bind(FormulaQuantifier.ForAll, "chi", Call("Coloring", D(6)),
                    Seq(Call("SixWitness", Chi), Iff,
                        Seq(Open, Bind(FormulaQuantifier.ForAll, "c", Call("Fin", D(3)),
                            Bind(FormulaQuantifier.ForAll, "x", Call("Fin", D(1, 4)),
                                Bind(FormulaQuantifier.ForAll, "y", Call("Fin", D(1, 4)),
                                    Seq(Call("edist", Call("G", Chi, F.Id("c")), F.Id("x"), F.Id("y")),
                                        Le, D(2))))), Close, Land, Neg, Call("HasSpanningCopy", Chi)))),
                "Here G(chi,c) is the graph of color c. The extended distance takes the value infinity "
                + "on disconnected pairs, so the bound includes connectivity.",
                DescribeRole.Definition),
            Node("balanced-double-star-six-witness", "exists_six_witness", "A three-color witness",
                Bind(FormulaQuantifier.Exists, "chi", Call("Coloring", D(6)),
                    Seq(Call("allPairsTwoSteps", Chi), Eq, Op("true"), Land, Call("SixWitness", Chi))),
                "The explicit color table gives every distinct pair an edge or a common neighbor "
                + "in each color. An omitted-color edge between the centers is forbidden, "
                + "and a common neighbor cannot be a leaf at either center.",
                DescribeRole.Theorem),
            Node("balanced-double-star-fourteen-universal-property", "claim", "Universal property at order fourteen",
                Bind(FormulaQuantifier.ForAll, "chi", Call("Coloring", D(6)), Call("HasSpanningCopy", Chi)),
                "The universal coloring property asks whether every three-coloring at this order "
                + "contains a spanning copy with at most two colors.", DescribeRole.Definition),
            Node("balanced-double-star-six-refutation", "result", "Failure of the universal property",
                Seq(Neg, Op("claim")),
                "The witness shows that the "
                + "three-color Ramsey number with one omitted color in Problem 9.1 exceeds fourteen.",
                DescribeRole.Theorem))));

    private static Formula A => F.Id("a");
    private static Formula Chi => F.Id("chi");
    private static Formula Naturals => Seq(Mathbb, Grp(F.Id("N")));
    private static Formula Order => Seq(D(2), A, Plus, D(2));
    private static Formula Op(string name) => Seq(Operatorname, Grp(F.Id(name)));
    private static Formula Call(string name, params Formula[] args) => new Formula.Apply(Op(name), [.. args]);

    private static Formula Bind(FormulaQuantifier quantifier, string name, Formula type, Formula body) =>
        new Formula.Bind(quantifier, FormulaIdentifier.Create(name), type, body);

    private static DocumentBlock Node(string id, string declaration, string title, Formula statement,
        string prose, DescribeRole role) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration),
            H(title), StatementSource.FromAuthor(Disp(statement)), AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(prose))), role);
}
