using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Geometry.Ehrhart;

internal sealed class SnakeSuffixSwapRefutationDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Geometry/Ehrhart/SnakeSuffixSwapRefutation.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Convexity/lee2026snakeehrhart");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A suffix swap can increase the top Ehrhart coefficient of a generalized snake.",
        H("The unrestricted Ehrhart suffix-swap conjecture"),
        Blocks(
            Describe.Lean(DescribeId.Create("suffix-swap-claim"),
                DeclarationHandle.Create(Owner + "claim"),
                H("Conjecture 5.3 in arXiv v2"),
                StatementSource.FromAuthor(Disp(ClaimBody())),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text(
                    "For every generalized snake word w with n letters after epsilon, every "
                    + "suffix index i from 1 through n+1, and every positive degree k, the "
                    + "coefficient of t to the kth power after applying phi_i is asserted to "
                    + "be at most the corresponding coefficient before the swap. SnakeWord is the type of finite L/R lists with an implicit leading epsilon. Epsilon has "
                    + "index 1 and stays fixed. Each polynomial counts lattice points in dilates of the order polytope "
                    + "(§2.2, p. 5) of the generalized snake poset (Definition 2.2, p. 3)."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("suffix-swap-result"),
                DeclarationHandle.Create(Owner + "result"),
                H("The degree-eight coefficient increases"),
                StatementSource.FromAuthor(Disp(new Formula.Not(Parenthesized(ClaimBody())))),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "Use w = epsilon RL and i = 3, so phi_3(w) = epsilon RR. Both posets "
                        + "have eight elements. Their common cover relations are 1 < 0, 2 < 0, "
                        + "3 < 1, 3 < 2, 5 < 3, 5 < 4, 4 < 2, 7 < 5 and 7 < 6. The remaining "
                        + "cover is 6 < 3 for epsilon RL and 6 < 4 for epsilon RR.")),
                    Paragraph(Text(
                        "The integer points at dilation t are the weakly order-preserving "
                        + "assignments into the integers from 0 through t. Group them by the set "
                        + "of values used. For k distinct values, each surjective assignment into "
                        + "k ranks contributes a binomial polynomial of degree k with leading "
                        + "coefficient 1/k!. At k = 8 the assignments are linear extensions. "
                        + "The exact counts are 12 and 14, so the coefficient rises from "
                        + "12/8! = 1/3360 to 14/8! = 1/2880.")),
                    Paragraph(Text(
                        "These values agree with Example 2.10, which uses epsilon LR for the "
                        + "regular snake. Exchanging labels 1 and 2 identifies epsilon LR with "
                        + "epsilon RL. The cut at index 3 in epsilon RL has different adjacent "
                        + "letters. The equal-adjacent-letter hypothesis of Theorem 4.19 and "
                        + "of von Bell et al.'s volume swap lemma applies to a different range "
                        + "of cuts. The ladder and regular-snake volumes also agree with the "
                        + "extremal volume bounds of von Bell et al.'s Theorem 3.10."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("lee-vindas-melendez-wang-2026-ehrhart-suffix-swap"),
                    ResolutionKind.Refuted)))));

    private static Formula ClaimBody()
    {
        var w = F.Id("w");
        var i = F.Id("i");
        var k = F.Id("k");
        var natural = Seq(Mathbb, Grp(F.Id("N")));
        var words = Seq(Operatorname, Grp(F.Id("SnakeWord")));
        var upper = new Formula.Binary(Call("length", w), FormulaBinaryOperator.Add, new Formula.Number(1));
        var before = Call("coeff", Call("L", w), k);
        var after = Call("coeff", Call("L", Call("swap", w, i)), k);
        return All("w", words, All("i", natural, All("k", natural,
            Imp(Le(new Formula.Number(1), i), Imp(Le(i, upper),
                Imp(new Formula.Relation(new Formula.Number(0), FormulaRelationOperator.LessThan, k),
                    Le(after, before)))))));
    }

    private static Formula Call(string name, params Formula[] args) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. args]);

    private static Formula Parenthesized(Formula value) => Seq(Open, value, Close);

    private static Formula All(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), type, body);

    private static Formula Le(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThanOrEqual, right);

    private static Formula Imp(Formula left, Formula right) =>
        new Formula.Logic(left, FormulaLogicOperator.Implies, right);
}
