using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.FiniteGroups.HeapDiscrepancy;

internal sealed class BinaryWordAgreementDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/FiniteGroups/HeapDiscrepancy/BinaryWordAgreement";

    public DocumentDefinition Create()
    {
        Formula i = F.Id("i");
        Formula m = F.Id("m");
        Formula Q = F.Id("Q");
        Formula q = F.Id("q");
        Formula R = F.Id("R");
        return DocumentDefinition.Create(ScribeNode.Create(
            "How many triples of binary words a labeling carries from x - y + z modulo a power of two to bitwise exclusive or, with bounds along towers of compatible labelings.",
            H("Binary words, the sum x - y + z and exclusive or"),
            Blocks(
                Paragraph(Text("A word of width m writes a number below 2 ^ m. A labeling q gives every word of width m a word of width m. count(q) is the number of ordered triples (x, y, z) of words for which the label of x - y + z modulo 2 ^ m is the bitwise exclusive or of the labels of x, y and z.")),
                Paragraph(Text("A labeling Q of the words with one more bit lifts q when dropping the highest bit commutes with labeling. It separates fibers when two words that differ only in the highest bit always have different labels. The letters i and m stand for natural numbers.")),
                Law("identity-labeling-count", "identity_labeling_count", "The count of the identity labeling",
                    All(m, Eq(C("count", C("identity", Plus(m, D(1)))), Times(D(8), Pow(D(6), m)))),
                    "identity(m + 1) labels every word of width m + 1 by itself.",
                    "This is Omega.HeapAgreement.agreementCount_digits."),
                Law("two-lift-bounds", "two_lift_bounds", "Bounds along two lifts",
                    All(
                        Vars(m, q, Q, R),
                        If(
                            And(C("lifts", Q, q), C("lifts", R, Q), C("separates", Q), C("separates", R)),
                            And(
                                Le(
                                    Plus(
                                        Times(D(2), C("count", Q)),
                                        Times(
                                            D(3, 2), Minus(Times(D(2), Pow(Pow(D(2), m), D(2))), Pow(D(2), m)))),
                                    C("count", R)), Le(C("count", R), Times(D(6), C("count", Q)))))),
                    "q labels words of width m, so Q labels words of width m + 1 and R labels words of width m + 2. The difference in the lower bound is not truncated, because 2 ^ m is at least 1.",
                    "This is Omega.HeapAgreement.agreementCount_succ_bounds."),
                Law("four-label-count", "four_label_count", "The count of a labeling of four words",
                    All(
                        q,
                        Eq(
                            C("count", q),
                            Plus(
                                Plus(
                                    Plus(D(3, 2), Times(D(8), C("same", C("q", D(0)), C("q", D(2))))),
                                    Times(D(8), C("same", C("q", D(1)), C("q", D(3))))),
                                Times(
                                    D(1, 6),
                                    C("same", C("q", D(3)), C("xor", C("q", D(0)), C("q", D(1)), C("q", D(2)))))))),
                    "q labels the four words of width two, written as the numbers 0, 1, 2 and 3. The number same(u, w) is 1 when the words u and w are equal and 0 otherwise.",
                    "This is Omega.HeapAgreement.agreementCount_width_two and Omega.HeapAgreement.fourScore_eq."),
                Law("lift-to-width-three-count", "lift_to_width_three_count", "A lift to width three has a determined count",
                    All(
                        Vars(q, Q),
                        If(
                            And(Eq(C("width", q), D(2)), C("lifts", Q, q), C("separates", Q)),
                            Eq(C("count", Q), Plus(Times(D(4), C("count", q)), D(9, 6))))),
                    "The labeling q is arbitrary. All lifts of q that separate fibers have the same count.",
                    "This is Omega.HeapAgreement.agreementCount_width_three."),
                Law("tower-bound", "tower_bound", "Towers of lifts have at most the count of the identity",
                    All(
                        Vars(m, q),
                        If(
                            And(
                                If(
                                    Le(D(2), Plus(m, D(1))),
                                    Or(
                                        Ne(C("q", D(2), D(0)), C("q", D(2), D(2))),
                                        Ne(C("q", D(2), D(1)), C("q", D(2), D(3))))),
                                All(
                                    i,
                                    If(
                                        And(Le(D(2), i), Le(i, m)),
                                        And(
                                            C("lifts", C("q", Plus(i, D(1))), C("q", i)),
                                            C("separates", C("q", Plus(i, D(1)))))))),
                            Le(C("count", C("q", Plus(m, D(1)))), Times(D(8), Pow(D(6), m))))),
                    "q gives a labeling q(i) at every width i up to m + 1, and q(2, x) is the label of the word x of width two. The first condition says that the words 0 and 2 or the words 1 and 3 have different labels. The labelings of width 0 and 1 are arbitrary. By the first theorem the identity labelings attain the bound.",
                    "This is Omega.HeapAgreement.agreementCount_prefix_le."))));
    }

    private static Formula C(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);
    private static Formula Eq(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.Equal, right);
    private static Formula Ne(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.NotEqual, right);
    private static Formula Le(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThanOrEqual, right);
    private static Formula And(Formula first, params Formula[] rest) =>
        rest.Aggregate(first, (left, right) => new Formula.Logic(left, FormulaLogicOperator.And, right));
    private static Formula Or(Formula left, Formula right) =>
        new Formula.Logic(left, FormulaLogicOperator.Or, right);
    private static Formula If(Formula left, Formula right) =>
        new Formula.Logic(left, FormulaLogicOperator.Implies, right);
    private static Formula Plus(Formula left, Formula right) =>
        new Formula.Binary(left, FormulaBinaryOperator.Add, right);
    private static Formula Minus(Formula left, Formula right) =>
        new Formula.Binary(left, FormulaBinaryOperator.Subtract, right);
    private static Formula Times(Formula left, Formula right) =>
        new Formula.Binary(left, FormulaBinaryOperator.Multiply, right);
    private static Formula Pow(Formula body, Formula exponent) => new Formula.Power(body, exponent);
    private static Formula All(Formula variables, Formula body) =>
        Grp(Seq(Open, Forall, Sp, variables, Comma, Sp, body, Close));
    private static Formula Vars(Formula first, params Formula[] rest) =>
        Seq([first, .. rest.SelectMany(next => new Formula[] { Comma, Sp, next })]);

    private static DocumentBlock.Describe Law(string id, string selector, string title, Formula statement,
        params string[] commentary) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create($"{Module}.{selector}"), H(title),
            StatementSource.FromAuthor(Disp(statement)), AssessedProvenance.FromRepo(),
            Blocks([.. commentary.Select(line => Paragraph(Text(line)))]), DescribeRole.Theorem);
}
