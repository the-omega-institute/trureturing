using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Algebra;

internal sealed class SignedBitComplementDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Algebra/SignedBitComplement";

    public DocumentDefinition Create()
    {
        Formula x = F.Id("x");
        Formula y = F.Id("y");
        Formula i = F.Id("i");
        Formula k = C("compl", x);
        Formula hi = C("high", x, i);
        Formula lo = C("low", x, i);
        return DocumentDefinition.Create(ScribeNode.Create(
            "The signed complement of six-bit words exchanges bitwise \"and\" with \"or\". The eight words it fixes and the eight words whose join with their complement is full are listed.",
            H("The signed complement of six-bit words"),
            Blocks(
                Paragraph(Text("A word x has two bits on each of three axes, high(x, i) and low(x, i) on the axis i. Its code is x₁ + 4 x₂ + 16 x₃, where xᵢ is twice the high bit plus the low bit on the axis i. The signed complement compl(x) has the high bit 1 - low(x, i) and the low bit 1 - high(x, i) on the axis i. The operations meet and join are bitwise \"and\" and \"or\".")),
                Paragraph(Text("The mathematics belongs to OmegaMath, and the theorems below apply its proofs. The module on order-reversing involutions of a power set treats the general case over Mathlib.")),
                Law("signed-complement-de-morgan", "involution_exchanges_and_or", "The De Morgan laws",
                    And(All(x, Eq(C("compl", C("compl", x)), x)), All(Vars(x, y), Eq(C("compl", C("meet", x, y)), C("join", C("compl", x), C("compl", y)))), All(Vars(x, y), Eq(C("compl", C("join", x, y)), C("meet", C("compl", x), C("compl", y))))),
                    "This combines complement_complement, complement_meet and complement_join of Omega.ClosedWord.Point."),
                Law("signed-complement-fixed-words", "fixed_iff", "The eight fixed words",
                    All(x, And(Same(Eq(k, x), All(i, Not(Eq(hi, lo)))), Same(Eq(k, x), OneOf(C("code", x), D(2, 1), D(2, 2), D(2, 5), D(2, 6), D(3, 7), D(3, 8), D(4, 1), D(4, 2))))),
                    "On each axis the two bits of a fixed word are 0 and 1 or 1 and 0, which are the codes 1 and 2.",
                    "This combines Omega.ClosedWord.Point.complement_eq_self_iff and Omega.ClosedWord.Point.complement_eq_self_iff_code."),
                Law("signed-complement-full-join", "join_full_iff", "The eight words that satisfy the law of excluded middle",
                    All(x, And(Same(Eq(C("join", x, k), D(6, 3)), All(i, Eq(hi, lo))), Same(Eq(C("code", C("join", x, k)), D(6, 3)), OneOf(C("code", x), D(0), D(3), D(1, 2), D(1, 5), D(4, 8), D(5, 1), D(6, 0), D(6, 3))))),
                    "In the first part 63 stands for the word with all six bits set, and in the second part it is the number of this word.",
                    "This combines Omega.ClosedWord.Point.join_complement_eq_top_iff and Omega.ClosedWord.Point.join_complement_eq_top_iff_code."))));
    }

    private static Formula C(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);
    private static Formula Eq(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.Equal, right);
    private static Formula And(Formula first, params Formula[] rest) =>
        rest.Aggregate(first, (left, right) => new Formula.Logic(left, FormulaLogicOperator.And, right));
    private static Formula Or(Formula first, params Formula[] rest) =>
        rest.Aggregate(first, (left, right) => new Formula.Logic(left, FormulaLogicOperator.Or, right));
    private static Formula Same(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Iff, right);
    private static Formula Not(Formula body) => new Formula.Not(Paren(body));
    private static Formula All(Formula variables, Formula body) => Grp(Seq(Open, Forall, Sp, variables, Comma, Sp, body, Close));
    private static Formula Vars(Formula first, params Formula[] rest) =>
        Seq([first, .. rest.SelectMany(next => new Formula[] { Comma, Sp, next })]);
    private static Formula Paren(Formula inner) => Grp(Seq(Open, inner, Close));
    private static Formula OneOf(Formula term, Formula first, params Formula[] rest) =>
        Or(Eq(term, first), [.. rest.Select(value => Eq(term, value))]);

    private static DocumentBlock.Describe Law(string id, string selector, string title, Formula statement,
        params string[] commentary) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create($"{Module}.{selector}"), H(title),
            StatementSource.FromAuthor(Disp(statement)), AssessedProvenance.FromRepo(),
            Blocks([.. commentary.Select(line => Paragraph(Text(line)))]), DescribeRole.Theorem);
}
