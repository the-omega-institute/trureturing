using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Domination;

internal sealed class LeeLiuFourRowIntegerDominationDocument : IScribeDocumentDefinition
{
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/GraphInvariants/leeliu2025integerdomination");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The integer {2}-domination number of the four-row Cartesian grid has an exact formula for every width at least 49.",
        H("Integer {2}-domination of four-row grids"),
        Blocks(Describe.Lean(
            DescribeId.Create("ll-four-row-result"),
            DeclarationHandle.Create(
                "D5/S3/Combinatorics/Graph/Domination/LeeLiuFourRowIntegerDomination.result"),
            H("Lee–Liu Conjecture 3.7"),
            StatementSource.FromAuthor(Disp(ClaimBody())),
            AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(
                "For a width n at least 49, the padded-column equivalence converts a dominating "
                + "function on the Cartesian product of paths with row count four into a legal "
                + "column word of the same weight. The reverse conversion gives a dominating "
                + "function from any such word. The path lower bound applies to every word, "
                + "and the ten-column construction attains it in each residue class. Thus "
                + "the minimum weight is the displayed natural-number expression. This is "
                + "Conjecture 3.7 on page 18 of arXiv:2502.00134v1."))),
            DescribeRole.Theorem,
            new OpenProblemResolutionClaim(
                ProblemSlugRef.Create("lee-liu-2025-integer-two-domination-four-row"),
                ResolutionKind.Proved))),
        []));

    private static Formula ClaimBody()
    {
        Formula n = X("n");
        Formula twoN = new Formula.Binary(D(2), FormulaBinaryOperator.Multiply, n);
        Formula difference = new Formula.Binary(n, FormulaBinaryOperator.Subtract, D(9));
        Formula quotient = new Formula.Apply(Q("Nat", "div"), [difference, D(1, 0)]);
        Formula rhs = new Formula.Binary(twoN, FormulaBinaryOperator.Subtract, quotient);
        return All("n", Nat, Implies(Le(D(4, 9), n), Eq(Call("gamma2", D(4), n), rhs)));
    }

    private static Formula X(string name) => F.Id(name);
    private static Formula Parenthesized(Formula value) => Seq(Open, value, Close);
    private static Formula Call(string name, params Formula[] arguments) =>
        new Formula.Apply(Seq(Operatorname, Grp(X(name))), [.. arguments]);
    private static Formula Q(string owner, string name) =>
        Seq(Operatorname, Grp(X(owner)), Dot, Operatorname, Grp(X(name)));
    private static Formula Le(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThanOrEqual, right);
    private static Formula Eq(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.Equal, right);
    private static Formula Implies(Formula left, Formula right) =>
        new Formula.Logic(Parenthesized(left), FormulaLogicOperator.Implies, Parenthesized(right));
    private static Formula All(string name, Formula type, Formula body) =>
        Seq(Forall, Sp, Parenthesized(Seq(X(name), Sp, Colon, Sp, type)), Comma, Sp, body);
    private static Formula Nat => Seq(Mathbb, Grp(X("N")));
}
