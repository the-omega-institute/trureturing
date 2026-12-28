using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.Hurwitz;

internal sealed class ReducedWordPopDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/AURICOmega/Hurwitz/ReducedWordPop";

    public DocumentDefinition Create()
    {
        Formula g = F.Id("g");
        Formula h = F.Id("h");
        Formula q = F.Id("q");
        Formula v = F.Id("v");
        Formula w = F.Id("w");
        Formula opens = Eq(Times(C("value", w), C("conj", g)), Times(D(5), q));
        return DocumentDefinition.Create(ScribeNode.Create(
            "On the product of a reduced word in the six norm-five quaternions, a pop gate fires exactly for the last letter and removes it.",
            H("Popping the last letter of a reduced quaternion word"),
            Blocks(
                Paragraph(Text("The six letters are the integer quaternions 1 + 2i, 1 - 2i, 1 + 2j, 1 - 2j, 1 + 2k and 1 - 2k of squared norm 5, and conj(g) is the conjugate of the letter g. A word is a finite list of letters. It is reduced when no letter is followed by its conjugate. The product of the letters of w from left to right is value(w), and the word w followed by the letter g is wg.")),
                Paragraph(Text("The pop gate of a letter g takes a quaternion p to the integer quaternion q when p · conj(g) = 5q, and it is blocked when a coordinate of p · conj(g) is not divisible by 5.")),
                Paragraph(Text("The mathematics belongs to OmegaMath, and the theorems below apply its proofs.")),
                Law("quaternion-pop-last-letter", "pop_iff_last_letter", "A pop gate reads the last letter",
                    All(Vars(w, g, q), If(C("reduced", w), Same(opens, Some(v, And(Eq(w, C("append", v, g)), Eq(q, C("value", v))))))),
                    "The word append(v, g) is vg. Thus the gate of g fires on the product of a reduced word exactly when the word is nonempty and ends in g, and its output is then the product of the word without that letter. On the empty word no pop gate fires.",
                    "If w = vg, then value(w) · conj(g) = 5 value(v). Otherwise w followed by conj(g) is again a reduced word, and the four coordinates of its product are not all divisible by 5. The hypothesis that w is reduced cannot be dropped, by the module on words that are not reduced.",
                    "This is Omega.Computability.QuaternionStack.pop_step_iff."),
                Law("quaternion-pop-unique", "exactly_one_pop_enabled", "Exactly one pop gate is enabled",
                    All(w, If(And(C("reduced", w), Not(C("empty", w))), Some(g, And(C("enabled", w, g), All(h, If(C("enabled", w, h), Eq(h, g))))))),
                    "The statement enabled(w, g) says that the pop gate of g fires on value(w).",
                    "This is Omega.Computability.QuaternionStack.unique_pop."))));
    }

    private static Formula C(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);
    private static Formula Eq(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.Equal, right);
    private static Formula And(Formula first, params Formula[] rest) =>
        rest.Aggregate(first, (left, right) => new Formula.Logic(left, FormulaLogicOperator.And, right));
    private static Formula If(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Implies, right);
    private static Formula Same(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Iff, right);
    private static Formula Not(Formula body) => new Formula.Not(Paren(body));
    private static Formula All(Formula variables, Formula body) => Grp(Seq(Open, Forall, Sp, variables, Comma, Sp, body, Close));
    private static Formula Some(Formula variables, Formula body) => Grp(Seq(Open, Exists, Sp, variables, Comma, Sp, body, Close));
    private static Formula Vars(Formula first, params Formula[] rest) =>
        Seq([first, .. rest.SelectMany(next => new Formula[] { Comma, Sp, next })]);
    private static Formula Paren(Formula inner) => Grp(Seq(Open, inner, Close));
    private static Formula Times(Formula left, Formula right) => new Formula.Binary(left, FormulaBinaryOperator.Multiply, right);

    private static DocumentBlock.Describe Law(string id, string selector, string title, Formula statement,
        params string[] commentary) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create($"{Module}.{selector}"), H(title),
            StatementSource.FromAuthor(Disp(statement)), AssessedProvenance.FromRepo(),
            Blocks([.. commentary.Select(line => Paragraph(Text(line)))]), DescribeRole.Theorem);
}
