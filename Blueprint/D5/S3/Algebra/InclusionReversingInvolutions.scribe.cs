using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Algebra;

internal sealed class InclusionReversingInvolutionsDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Algebra/InclusionReversingInvolutions";

    public DocumentDefinition Create()
    {
        Formula set = F.Id("X"), k = F.Id("k"), s = F.Id("s"), t = F.Id("t"), x = F.Id("x"), subset = F.Id("S"), h = F.Id("h"), f = F.Id("f"), n = F.Id("n"), two = D(2);
        Formula operatorLaws = And(C("antitone", k), C("involutive", k)), free = C("noSingletonToCompl", k);
        Formula shape = Some(s, And(All(x, Eq(C("s", C("s", x)), x)), C("shape", k, s), All(t, If(C("shape", k, t), Eq(t, s)))));
        Formula fixes = Some(subset, Eq(C("k", subset), subset)), fixedNumber = C("numberOfFixedSubsets", k);
        return DocumentDefinition.Create(ScribeNode.Create(
            "Operators on subsets that reverse inclusion and undo themselves: each is the complement of the preimage under an involution of the points, and the number of subsets it fixes.",
            H("Inclusion-reversing involutions of a power set"),
            Blocks(
                Paragraph(Text("The letters S and T stand for subsets of X, given by Boolean membership functions, and k for an operator that sends subsets to subsets. Two subsets are equal when they have the same members, and compl(S) is the complement of S. The operator is antitone when S ⊆ T implies k(T) ⊆ k(S), and involutive when k(k(S)) = S for all S.")),
                Paragraph(Text("For a map s from X to X the statement shape(k, s) says that k(S) consists of the points x with s(x) not in S, for every S. The statement noSingletonToCompl(k) says that k sends no subset with exactly one point to its complement. The statement finite(X) includes a Boolean equality test for the points, and size(X) is their number.")),
                Paragraph(Text("Subsets are Boolean for a reason. If the predicates on a type with a point have an antitone and involutive operator, then every proposition is true or false; the library proves this in Omega.DeMorgan.excluded_middle_of_antitone_involutive.")),
                Paragraph(Text("The mathematics belongs to OmegaMath, and the theorems below apply its proofs.")),
                Law("shape-iff", "shape_iff", "The operator is the complement of a preimage",
                    If(C("finite", set), All(k, Same(operatorLaws, shape))),
                    "The right side says that there is exactly one map s with the shape, and that this map is an involution.",
                    "This is Omega.DeMorgan.antitone_involutive_iff."),
                Law("fixed-iff", "fixed_iff", "When the operator fixes a subset",
                    If(C("finite", set), All(k, If(operatorLaws, Same(fixes, free)))),
                    "Under an involution s of the points, the right side says that s moves every point.",
                    "This is Omega.DeMorgan.exists_fixed_iff."),
                Law("shape-fixed-selection", "shape_and_fixed_iff_of_selection", "The same for types that may be infinite",
                    If(And(C("equalityTest", set), C("tournament", set), C("selection", set)),
                        And(All(k, Same(operatorLaws, shape)), All(k, If(operatorLaws, Same(fixes, free))))),
                    "The three hypotheses are a Boolean equality test, a Boolean function that puts any two different points in exactly one order, and functions that pick a true entry in every row of a Boolean table without an empty row. With excluded middle and the axiom of choice every type has all three.",
                    "The clauses are Omega.DeMorgan.antitone_involutive_iff_of_selects and exists_fixed_iff_of_selects."),
                Law("fixed-count", "fixed_count", "The number of fixed subsets",
                    If(Eq(C("size", set), n), All(k, If(operatorLaws, Or(
                        And(free, Some(h, And(Eq(n, Plus(h, h)), Eq(fixedNumber, Pow(two, h))))),
                        And(No(free), Eq(fixedNumber, D(0))))))),
                    "If the operator fixes a subset, the number of points is therefore even. On six points the number of fixed subsets is 8 or 0. On the empty type there is one operator, and it fixes the one subset.",
                    "This is Omega.DeMorgan.card_fixed."),
                Law("fixed-count-square", "fixed_count_sq_iff", "The number of fixed subsets is the square root of the number of subsets",
                    If(Eq(C("size", set), n), All(Vars(k, f), If(And(operatorLaws, Eq(fixedNumber, f)),
                        Same(Eq(Pow(f, two), Pow(two, n)), free)))),
                    "The number f is given as a hypothesis. It exists by the preceding theorem.",
                    "This is Omega.DeMorgan.card_fixed_sq_iff."))));
    }

    private static Formula C(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);
    private static Formula Rel(Formula left, FormulaRelationOperator relation, Formula right) =>
        new Formula.Relation(left, relation, right);
    private static Formula Eq(Formula left, Formula right) => Rel(left, FormulaRelationOperator.Equal, right);
    private static Formula And(Formula first, params Formula[] rest) =>
        rest.Aggregate(first, (left, right) => new Formula.Logic(left, FormulaLogicOperator.And, right));
    private static Formula Or(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Or, right);
    private static Formula If(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Implies, right);
    private static Formula Same(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Iff, right);
    private static Formula No(Formula body) => new Formula.Not(body);
    private static Formula Plus(Formula first, params Formula[] rest) =>
        rest.Aggregate(first, (left, right) => new Formula.Binary(left, FormulaBinaryOperator.Add, right));
    private static Formula Pow(Formula body, Formula exponent) => new Formula.Power(body, exponent);
    private static Formula All(Formula variables, Formula body) => Grp(Seq(Open, Forall, Sp, variables, Comma, Sp, body, Close));
    private static Formula Some(Formula variables, Formula body) => Grp(Seq(Open, Exists, Sp, variables, Comma, Sp, body, Close));
    private static Formula Vars(Formula first, params Formula[] rest) =>
        Seq([first, .. rest.SelectMany(next => new Formula[] { Comma, Sp, next })]);

    private static DocumentBlock.Describe Law(string id, string selector, string title, Formula statement,
        params string[] commentary) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create($"{Module}.{selector}"), H(title),
            StatementSource.FromAuthor(Disp(statement)), AssessedProvenance.FromRepo(),
            Blocks([.. commentary.Select(line => Paragraph(Text(line)))]), DescribeRole.Theorem);
}
