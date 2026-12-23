using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.CliquePolynomial;

internal sealed class FaalStabilityDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/CliquePolynomial/FaalStability.";
    private const string NonStable = "D5/S3/Combinatorics/Graph/CliquePolynomial/FaalNonStable.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/GraphInvariants/teimoorifaal2026brestricted");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The marked clique polynomial is real stable exactly when the mark is empty and the "
            + "ordinary clique polynomial has only real roots. Stable examples with an empty mark "
            + "show that neither vertex connectivity nor chordality is necessary.",
        H("Real stability of the marked clique polynomial"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("faal-stability-classification"),
                DeclarationHandle.Create(Prefix + "realStable_C_B_iff"),
                H("An empty mark and real-rootedness characterize stability"),
                StatementSource.FromAuthor(Disp(Classification())),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("For a finite simple graph G and a subset B of its vertices, C_B(G) "
                        + "denotes the clique polynomial of Definition 2.1, including the empty clique. "
                        + "The notation C_B(G,x,y) gives its evaluation. Remark 2.2 identifies the empty-mark "
                        + "case with the ordinary clique polynomial. Real stability requires a nonzero "
                        + "polynomial that does not vanish when both variables are in the open upper "
                        + "half-plane, as in Definition 2.4. See "), Ref(NonStable + "C_B"), Text(" and "),
                        Ref(NonStable + "RealStable"), Text(".")),
                    Paragraph(Text("Set p(x) = C_B(G,x,i). The empty clique gives p(0) = 1, and the "
                        + "singleton cliques give Im p′(0) = |B| because a marked vertex contributes i "
                        + "and an unmarked vertex contributes 1. The logarithmic derivative p′(0)/p(0) "
                        + "is the sum of −1/ρ over the roots ρ counted with multiplicity. Each term has "
                        + "imaginary part Im ρ / |ρ|². If |B| is positive, some root has positive imaginary "
                        + "part, giving a zero with both x and y in the open upper half-plane.")),
                    Paragraph(Text("For the empty mark, the polynomial is independent of y and has real "
                        + "coefficients. A nonreal root below the real axis has a conjugate root above it. "
                        + "Thus excluding upper-half-plane roots is equivalent to requiring every complex "
                        + "root to be real. The value at x = 0 is one, including for the graph with no vertices."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("faal-stability-necessity-claim"),
                DeclarationHandle.Create(Prefix + "claim"),
                H("The two proposed necessities at a specified mark"),
                StatementSource.FromAuthor(Disp(NecessityClaim())),
                AssessedProvenance.FromLiterature(Source),
                Blocks(
                    Paragraph(Text("The first question of Open Problem 1 in Section 7 asks whether "
                        + "r-connectivity and chordality are necessary. Each implication ranges over "
                        + "all positive r, finite simple graphs and specified marks B. It assumes "
                        + "clique exclusion, real stability and the other graph condition. The "
                        + "disjunction asserts that at least one of the two implications holds universally."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("faal-stability-necessity"),
                DeclarationHandle.Create(Prefix + "result"),
                H("Stable examples without chordality or vertex connectivity"),
                StatementSource.FromAuthor(Disp(new Formula.Not(F.Id("claim")))),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Each universal implication in "), Ref(Prefix + "claim"),
                        Text(" has a counterexample with the permitted mark B = ∅. The two fixed values "
                            + "of r suffice to refute their disjunction.")),
                    Paragraph(Text("At r = 2, the four-cycle stays connected after deletion of at most one "
                        + "vertex. It has too few vertices for a five-clique and its four-cycle lacks a chord. "
                        + "The empty clique, four vertices and four edges give 1 + 4x + 4x² = (1 + 2x)², "
                        + "whose sole root is real.")),
                    Paragraph(Text("At r = 1, the edgeless graph on two vertices is disconnected even with "
                        + "no deletions. It is chordal because it has no cycles, and has too few vertices for "
                        + "a four-clique. The empty clique and the two vertices give 1 + 2x, again with a "
                        + "real root. The classification gives real stability in both examples.")),
                    Paragraph(Text("The second question of Open Problem 1 asks for an unstable polynomial "
                        + "on an r-connected, K_{r+3}-free, nonchordal graph. For every r ≥ 1 the join "
                        + "of a four-cycle with a complete graph on max(r − 2, 0) vertices gives such a "
                        + "graph when one cycle vertex is marked. See "), Ref(NonStable + "result"), Text("."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("teimoori-faal-2026-b-restricted-clique-real-stability-necessity"),
                    ResolutionKind.Refuted))),
        []));

    private static Formula Classification()
    {
        Formula vertex = F.Id("V"), graph = F.Id("G"), mark = F.Id("B"), x = F.Id("x");
        Formula realRoots = All("x", Seq(Mathbb, Grp(F.Id("C"))),
            new Formula.Logic(Equal(CliquePolynomial(graph, Emptyset, x, D(0)), D(0)),
                FormulaLogicOperator.Implies, Equal(QualifiedCall("Complex", "im", x), D(0))));
        Formula body = new Formula.Logic(Stable(graph, mark), FormulaLogicOperator.Iff,
            Parenthesized(And(Equal(mark, Emptyset), Parenthesized(realRoots))));
        return Seq(Forall, Sp, OpenBrace, vertex, Sp, Colon, Sp, F.Id("Type"), CloseBrace, Sp,
            OpenBracket, Call("Fintype", vertex), CloseBracket, Sp,
            OpenBracket, Call("DecidableEq", vertex), CloseBracket, Comma, Sp,
            All("G", Call("SimpleGraph", vertex), All("B", Call("Finset", vertex), body)));
    }

    private static Formula NecessityClaim()
    {
        Formula graph = F.Id("G"), r = F.Id("r");
        Formula connected = Call("RConnected", graph, r);
        Formula chordal = Call("Chordal", graph);
        Formula either = new Formula.Logic(
            Parenthesized(NecessityImplication(connected, chordal)), FormulaLogicOperator.Or,
            Parenthesized(NecessityImplication(chordal, connected)));
        return new Formula.Logic(F.Id("claim"), FormulaLogicOperator.Iff, Parenthesized(either));
    }

    private static Formula NecessityImplication(Formula otherCondition, Formula conclusion)
    {
        Formula vertex = F.Id("V"), graph = F.Id("G"), mark = F.Id("B"), r = F.Id("r");
        Formula positive = new Formula.Relation(D(1), FormulaRelationOperator.LessThanOrEqual, r);
        Formula body = Implies(positive, Implies(CliqueFree(graph, r),
            Implies(Stable(graph, mark), Implies(otherCondition, conclusion))));
        return All("r", Seq(Mathbb, Grp(F.Id("N"))),
            Seq(Forall, Sp, Parenthesized(Seq(vertex, Sp, Colon, Sp, F.Id("Type"))), Sp,
                OpenBracket, Call("Fintype", vertex), CloseBracket, Sp,
                OpenBracket, Call("DecidableEq", vertex), CloseBracket, Comma, Sp,
                All("G", Call("SimpleGraph", vertex), All("B", Call("Finset", vertex), body))));
    }

    private static Formula CliquePolynomial(Formula graph, Formula mark, params Formula[] evaluation) =>
        new Formula.Apply(new Formula.Subscript(F.Id("C"), mark), [graph, .. evaluation]);

    private static Formula Stable(Formula graph, Formula mark) =>
        Call("RealStable", CliquePolynomial(graph, mark));

    private static Formula CliqueFree(Formula graph, Formula r) =>
        QualifiedCall("SimpleGraph", "CliqueFree", graph, Add(r, D(3)));

    private static Formula QualifiedCall(string qualifier, string name, params Formula[] arguments) =>
        new Formula.Apply(Seq(Operatorname, Grp(Seq(F.Id(qualifier), Dot, F.Id(name)))), [.. arguments]);

    private static Formula All(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), type, body);

    private static Formula And(Formula left, Formula right) =>
        new Formula.Logic(left, FormulaLogicOperator.And, right);

    private static Formula Implies(Formula premise, Formula conclusion) =>
        new Formula.Logic(premise, FormulaLogicOperator.Implies, conclusion);

    private static Formula Parenthesized(Formula formula) => Seq(Open, formula, Close);
}
