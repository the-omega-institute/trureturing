using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.BalancedDoubleStars;

internal sealed class BlowupLowerBoundDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/BalancedDoubleStars/BlowupLowerBound.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/GraphInvariants/khamsehsafareh2026doublestars");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A three-color blow-up excludes balanced double stars that omit a color.",
        H("A blow-up lower bound for balanced double stars"),
        Blocks(
            Node("balanced-double-stars-ordinary-copy", "HasCopy", "Ordinary copy",
                Bind(FormulaQuantifier.ForAll, "a", Naturals,
                    Bind(FormulaQuantifier.ForAll, "n", Naturals,
                        Bind(FormulaQuantifier.ForAll, "chi", Colorings(N),
                            Seq(Call("HasCopy", A, Chi), Iff,
                                Bind(FormulaQuantifier.Exists, "c", Call("Fin", D(3)),
                                    Bind(FormulaQuantifier.Exists, "f",
                                        Call("Embedding", Call("V", A), Call("Fin", N)),
                                        Seq(Call("map", Call("D", A, A), F.Id("f")), Le,
                                            Call("complement", Call("G", Chi, F.Id("c")))))))))),
                "The vertex set V(a) has two adjacent centers and two disjoint sets of a leaves. "
                + "The graph G(chi,c) consists of the host edges of color c. The injective vertex map "
                + "need only preserve the edges of the double star into the complement of G(chi,c). "
                + "Additional host edges among the chosen vertices are allowed.", DescribeRole.Definition),
            Node("balanced-double-stars-blowup-obstruction", "exists_blowup_avoiding", "Blow-up obstruction",
                ForLargeLeafCounts(Bind(FormulaQuantifier.Exists, "chi", Colorings(BlowupOrder),
                    Seq(Neg, Call("HasCopy", A, Chi)))),
                "Put t equal to the natural quotient of 2a+1 by 13 and take N = 2a+1+t. "
                + "Reduce each vertex modulo 14. Color distinct classes by the coloring in "
                + "exists_six_witness and use color zero within each class. Each class w contains "
                + "the t distinct indices 14i+w for i from 0 through t−1, since 14t ≤ N. "
                + "If the centers lie in distinct classes and omit c on their edge, allPairsTwoSteps "
                + "gives a common c-neighbor class. For equal classes, apply the same certificate "
                + "against any different base vertex to obtain a c-neighbor. Every index in that class "
                + "is joined to both centers in color c and is excluded from the copy. A copy together "
                + "with these t indices would use 2a+2+t vertices, one more than the host has. "
                + "For a ≥ 13 the host exceeds 2a+2 vertices. This answers the linear lower-bound question in Problem 9.2. "
                + "The Ramsey number is at least 2a+2+t, which is greater than (2+2/13)a. "
                + "The existence and value of the limit remain open here.", DescribeRole.Theorem),
            Node("balanced-double-stars-spanning-excess", "exists_no_spanning_copy", "Strict spanning excess",
                ForLargeLeafCounts(Bind(FormulaQuantifier.Exists, "chi", Call("Coloring", A),
                    Seq(Neg, Call("HasSpanningCopy", Chi)))),
                "For a ≥ 6, the quotient t is at least one. Restrict the host coloring to the first "
                + "2a+2 vertices. A spanning copy in the restriction would give an ordinary copy "
                + "in the original host by composing with the inclusion. This rules out equality "
                + "above five in the balanced cases of Problem 9.1.", DescribeRole.Theorem))));

    private static Formula A => F.Id("a");
    private static Formula N => F.Id("n");
    private static Formula Chi => F.Id("chi");
    private static Formula Naturals => Seq(Mathbb, Grp(F.Id("N")));
    private static Formula TwoAPlusOne => Seq(D(2), A, Plus, D(1));
    private static Formula BlowupOrder =>
        Seq(TwoAPlusOne, Plus, new Formula.Floor(new Formula.Fraction(TwoAPlusOne, D(1, 3))));

    private static Formula Colorings(Formula order) => Call("TopEdgeLabeling", Call("Fin", order), Call("Fin", D(3)));

    private static Formula ForLargeLeafCounts(Formula body) =>
        Bind(FormulaQuantifier.ForAll, "a", Naturals,
            new Formula.Logic(Seq(D(6), Sp, Le, Sp, A), FormulaLogicOperator.Implies, body));

    private static Formula Call(string name, params Formula[] args) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. args]);

    private static Formula Bind(FormulaQuantifier quantifier, string name, Formula type, Formula body) =>
        new Formula.Bind(quantifier, FormulaIdentifier.Create(name), type, body);

    private static DocumentBlock Node(string id, string declaration, string title, Formula statement,
        string prose, DescribeRole role) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration),
            H(title), StatementSource.FromAuthor(Disp(statement)), AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(prose))), role);
}
