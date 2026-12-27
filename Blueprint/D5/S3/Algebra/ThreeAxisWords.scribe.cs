using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Algebra;

internal sealed class ThreeAxisWordsDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Algebra/ThreeAxisWords";

    public DocumentDefinition Create()
    {
        Formula P = F.Id("P");
        Formula Q = F.Id("Q");
        Formula R = F.Id("R");
        Formula x = F.Id("x");
        Formula n = F.Id("n");
        Formula i = F.Id("i");
        Formula unit = F.Id("unit");
        Formula zero = D(0);
        Formula one = F.Id("one");
        return DocumentDefinition.Create(ScribeNode.Create(
            "The monoid of axiswise affine maps on three axes over the field with four elements, its codes, and absorption of idempotent words.",
            H("Words of axiswise affine maps over the field with four elements"),
            Blocks(
                Paragraph(Text("A vector has three coordinates in the field with four elements, and sums and products of vectors are computed on each axis separately. A word P is a pair (a, b) of vectors, the multiplier and the shift, and acts by act(P, x) = a x + b. The product of (a, b) and (c, d) is the word (a c, a d + b). The word unit has the multiplier one, with the coordinates 1, 1 and 1, and the shift 0.")),
                Paragraph(Text("The code of a vector is x₁ + 4 x₂ + 16 x₃ in the codes 0, 1, 2 and 3 of its coordinates, and the code of the word (a, b) is 64 code(a) + code(b).")),
                Paragraph(Text("The mathematics belongs to OmegaMath, and the theorems below apply its proofs. The module on axiswise affine idempotents treats an arbitrary ring and an arbitrary set of axes over Mathlib.")),
                Law("three-axis-words-monoid", "monoid_of_actions", "The product of words is the composition of their actions",
                    And(All(Vars(P, Q, x), Eq(C("act", Times(P, Q), x), C("act", P, C("act", Q, x)))), All(x, Eq(C("act", unit, x), x)), All(Vars(P, Q, R), Eq(Times(Paren(Times(P, Q)), R), Times(P, Paren(Times(Q, R))))), All(P, Eq(Times(unit, P), P)), All(P, Eq(Times(P, unit), P))),
                    "The product applies the right word first.",
                    "This combines act_comp, act_unit, comp_assoc, unit_comp and comp_unit of Omega.ClosedWord.Word."),
                Law("three-axis-words-faithful", "word_determined_by_two_values", "Two values determine a word",
                    And(All(P, And(Eq(C("act", P, zero), C("shift", P)), Eq(Add(C("act", P, one), C("act", P, zero)), C("multiplier", P)))), All(Vars(P, Q), Same(Eq(P, Q), And(Eq(C("act", P, zero), C("act", Q, zero)), Eq(C("act", P, one), C("act", Q, one)))))),
                    "In particular, two words with the same action are equal.",
                    "This combines act_zero, act_one_add_act_zero and eq_iff_act_zero_one of Omega.ClosedWord.Word."),
                Law("three-axis-words-codes", "codes_below_4096", "Words are the numbers below 4096",
                    And(All(Vars(P, Q), Same(Eq(C("code", P), C("code", Q)), Eq(P, Q))), All(n, Same(Some(P, Eq(C("code", P), n)), Less(n, D(4, 0, 9, 6)))), Eq(C("code", unit), D(1, 3, 4, 4))),
                    "The number 1344 is 64 · 21, and 21 is the code of the vector one.",
                    "This combines code_eq_iff, exists_code_iff and code_unit of Omega.ClosedWord.Word."),
                Law("three-axis-words-absorption", "idempotent_absorption_iff", "Absorption of idempotent words",
                    All(Vars(P, Q), If(And(Eq(Times(P, P), P), Eq(Times(Q, Q), Q)), Same(Eq(Times(P, Q), P), All(i, If(C("keeps", P, i), C("keeps", Q, i)))))),
                    "The statement keeps(P, i) says that the multiplier of P is 1 on the axis i. An idempotent word keeps every value on such an axis, and on every other axis it sends all values to one constant.",
                    "This is Omega.ClosedWord.Word.comp_eq_left_iff_keeps."))));
    }

    private static Formula C(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);
    private static Formula Eq(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.Equal, right);
    private static Formula Less(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThan, right);
    private static Formula And(Formula first, params Formula[] rest) =>
        rest.Aggregate(first, (left, right) => new Formula.Logic(left, FormulaLogicOperator.And, right));
    private static Formula If(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Implies, right);
    private static Formula Same(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Iff, right);
    private static Formula All(Formula variables, Formula body) => Grp(Seq(Open, Forall, Sp, variables, Comma, Sp, body, Close));
    private static Formula Some(Formula variables, Formula body) => Grp(Seq(Open, Exists, Sp, variables, Comma, Sp, body, Close));
    private static Formula Vars(Formula first, params Formula[] rest) =>
        Seq([first, .. rest.SelectMany(next => new Formula[] { Comma, Sp, next })]);
    private static Formula Paren(Formula inner) => Grp(Seq(Open, inner, Close));
    private static Formula Add(Formula left, Formula right) => new Formula.Binary(left, FormulaBinaryOperator.Add, right);
    private static Formula Times(Formula left, Formula right) => new Formula.Binary(left, FormulaBinaryOperator.Multiply, right);

    private static DocumentBlock.Describe Law(string id, string selector, string title, Formula statement,
        params string[] commentary) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create($"{Module}.{selector}"), H(title),
            StatementSource.FromAuthor(Disp(statement)), AssessedProvenance.FromRepo(),
            Blocks([.. commentary.Select(line => Paragraph(Text(line)))]), DescribeRole.Theorem);
}
