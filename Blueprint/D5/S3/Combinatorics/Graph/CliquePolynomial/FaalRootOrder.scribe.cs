using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.CliquePolynomial;

internal sealed class FaalRootOrderDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/CliquePolynomial/FaalRootOrder.";
    private const string Polynomial = "D5/S3/Combinatorics/Graph/CliquePolynomial/FaalNonStable.C_B";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/GraphInvariants/teimoorifaal2026brestricted");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Two connected graphs with singleton marks have identical largest-negative-root profiles and lie in different rooted homomorphism classes.",
        H("The largest negative clique root and antisymmetry"),
        Blocks(
            Describe.Lean(DescribeId.Create("faal-root-order-claim"), DeclarationHandle.Create(Prefix + "claim"),
                H("Antisymmetry of an order extending the root comparisons"),
                StatementSource.FromAuthor(Disp(new Formula.Logic(F.Id("claim"), FormulaLogicOperator.Iff,
                    Parenthesized(ClaimBody())))),
                AssessedProvenance.FromLiterature(Source),
                Blocks(
                    Paragraph(Text("The first question of Section 7, Open Problems, item 6 (Homomorphism Order and Root Monotonicity) asks whether the largest negative root induces a partial order on rooted graph pairs compatible with graph homomorphisms. Under pointwise weak comparison of the root profiles, the proposition asks whether every comparison can be retained in an antisymmetric relation even after identifying pairs by mutual rooted homomorphism.")),
                    Paragraph(Text("Section 2.3 defines ζ_G(B;y) for fixed y in [0,1] as the greatest negative real zero in x, with value −∞ when no negative root exists. The Lean predicate below uses actual greatest negative real roots at every real y > 0. For the two witnesses, the polynomial identity also determines their common actual greatest negative real root at y = 0.")),
                    Paragraph(Math(F.Id("P")), Text(" consists of pairs of a connected simple graph on Fin n, for arbitrary n, and a marked vertex subset. "),
                        Math(F.Id("Q")), Text(" is its quotient by homomorphisms in both directions that send each marked vertex into the target marked set. On singleton marks this means sending the marked vertex to the marked vertex. "), Math(ClassOf(F.Id("A"))), Text(" is the class of the pair "), Math(F.Id("A")), Text(".")),
                    Paragraph(Text("The predicate "), Math(DefinitionDsl.Call("RootCompare", F.Id("A"), F.Id("B"))),
                        Text(" requires that at each positive real parameter y both largest negative real roots exist and the root for A is at most the root for B. A largest negative real root r is negative, makes the evaluation zero, and is at least as large as every negative real zero at the same parameter. Evaluations use the polynomial of Definition 2.1 through "), Ref(Polynomial), Text(", with real inputs cast to the complex numbers."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("faal-root-order-result"), DeclarationHandle.Create(Prefix + "result"),
                H("Two graphs with equal root profiles and distinct classes"),
                StatementSource.FromAuthor(Disp(new Formula.Not(Parenthesized(ClaimBody())))),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("On vertices 0 through 5, take the six-cycle G and the graph H with five-cycle 0–1–2–3–4–0 and leaf 5 attached to 0. Both graphs are connected. Mark vertex 1 in each. Each clique list consists of the empty clique, six vertices and six edges. One vertex and two edges contain the mark. The two evaluations therefore equal "), Math(PolynomialFormula()), Text(".")),
                    Paragraph(Text("For each real y > 0, the discriminant is "), Math(Discriminant()),
                        Text(". It is positive, the leading coefficient is positive and the discriminant is strictly less than the square of 5 + y. The larger quadratic root is therefore real and negative. This root gives both weak comparisons at every positive y, in particular for 0 < y ≤ 1.")),
                    Paragraph(Text("At y = 0 the shared quadratic is 1 + 5x + 4x² = (1 + x)(1 + 4x), with negative roots −1 and −1/4. Its greatest negative real root is −1/4 in both graphs. This endpoint calculation from the polynomial identity extends the obstruction to the full source interval [0,1]. The −∞ convention is never needed for these witnesses.")),
                    Paragraph(Text("A homomorphism from H to G would pull the two-coloring of G back to a two-coloring of the odd cycle in H. Thus there is no such homomorphism even with the marks forgotten. The witnesses lie in distinct rooted isomorphism classes and in distinct mutual rooted homomorphism classes. Any relation containing both comparisons violates antisymmetry on these classes. This refutes the first question of item 6 under pointwise weak root comparison. The second question, asking for a classification of minimal obstructions under the proposed order, remains separate."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("teimoori-faal-2026-root-homomorphism-order"),
                    ResolutionKind.Refuted))),
        []));

    private static Formula Parenthesized(Formula value) => Seq(Open, value, Close);

    private static Formula Binder(Formula quantifier, Formula variables, Formula type, Formula body) =>
        Seq(quantifier, Sp, Parenthesized(Seq(variables, Sp, Colon, Sp, type)), Comma, Sp, body);

    private static Formula Logic(Formula a, FormulaLogicOperator op, Formula b) =>
        new Formula.Logic(Parenthesized(a), op, Parenthesized(b));

    private static Formula ClassOf(Formula pair) => Seq(OpenBracket, pair, CloseBracket);

    private static Formula ClaimBody()
    {
        Formula p = F.Id("P"), q = F.Id("Q"), a = F.Id("a"), b = F.Id("b");
        Formula first = F.Id("A"), second = F.Id("B");
        Formula antisymmetric = Binder(Forall, Seq(a, Sp, b), q,
            Logic(DefinitionDsl.Call("R", a, b), FormulaLogicOperator.Implies,
                Logic(DefinitionDsl.Call("R", b, a), FormulaLogicOperator.Implies, Equal(a, b))));
        Formula extends = Binder(Forall, Seq(first, Sp, second), p,
            Logic(DefinitionDsl.Call("RootCompare", first, second), FormulaLogicOperator.Implies,
                DefinitionDsl.Call("R", ClassOf(first), ClassOf(second))));
        return Binder(Exists, F.Id("R"), Seq(q, Sp, To, Sp, q, Sp, To, Sp, F.Id("Prop")),
            Logic(antisymmetric, FormulaLogicOperator.And, extends));
    }

    private static Formula PolynomialFormula()
    {
        Formula x = F.Id("x"), y = F.Id("y");
        return Seq(D(1), Plus, Parenthesized(Seq(D(5), Plus, y)), x, Plus,
            Parenthesized(Seq(D(4), Plus, D(2), y)), x, Caret, Grp(D(2)));
    }

    private static Formula Discriminant() =>
        Seq(F.Id("y"), Caret, Grp(D(2)), Plus, D(2), F.Id("y"), Plus, D(9));
}
