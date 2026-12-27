using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.Hurwitz;

internal sealed class UnreducedWordPopRefutationDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/AURICOmega/Hurwitz/UnreducedWordPopRefutation";

    public DocumentDefinition Create()
    {
        Formula g = F.Id("g");
        Formula v = F.Id("v");
        Formula w = F.Id("w");
        Formula claim = F.Id("claim");
        return DocumentDefinition.Create(ScribeNode.Create(
            "Without the reducedness hypothesis, a pop gate can fire for a letter that is not the last one.",
            H("The pop criterion fails for words that are not reduced"),
            Blocks(
                Paragraph(Text("The six letters are the integer quaternions 1 + 2i, 1 - 2i, 1 + 2j, 1 - 2j, 1 + 2k and 1 - 2k of squared norm 5, and conj(g) is the conjugate of the letter g. A word is a finite list of letters. It is reduced when no letter is followed by its conjugate. The product of the letters of w from left to right is value(w), and the word w followed by the letter g is wg.")),
                Paragraph(Text("The statement enabled(w, g) says that the four coordinates of value(w) · conj(g) are divisible by 5, so that the pop gate of g fires on value(w). The word append(v, g) is vg.")),
                Paragraph(Text("The mathematics belongs to OmegaMath, and the refutation applies its proof.")),
                Law("quaternion-pop-unreduced-claim", "EveryPopReadsLastLetter", "The claim without reducedness", DescribeRole.Definition,
                    Same(claim, All(Vars(w, g), If(C("enabled", w, g), Some(v, Eq(w, C("append", v, g)))))),
                    "The module on popping reduced words proves this implication for reduced words."),
                Law("quaternion-pop-unreduced-refutation", "reducedness_is_necessary", "The claim is false", DescribeRole.Theorem,
                    Not(claim),
                    "The words (1 + 2i)(1 - 2i) and (1 + 2j)(1 - 2j) are different, and both have the product 5. The gate of the letter 1 - 2i fires on this product, but the second word ends in 1 - 2j.",
                    "This applies Omega.Computability.QuaternionStack.unreduced_pop_fails."))));
    }

    private static Formula C(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);
    private static Formula Eq(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.Equal, right);
    private static Formula If(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Implies, right);
    private static Formula Same(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Iff, right);
    private static Formula Not(Formula body) => new Formula.Not(Paren(body));
    private static Formula All(Formula variables, Formula body) => Grp(Seq(Open, Forall, Sp, variables, Comma, Sp, body, Close));
    private static Formula Some(Formula variables, Formula body) => Grp(Seq(Open, Exists, Sp, variables, Comma, Sp, body, Close));
    private static Formula Vars(Formula first, params Formula[] rest) =>
        Seq([first, .. rest.SelectMany(next => new Formula[] { Comma, Sp, next })]);
    private static Formula Paren(Formula inner) => Grp(Seq(Open, inner, Close));

    private static DocumentBlock.Describe Law(string id, string selector, string title, DescribeRole role, Formula statement,
        params string[] commentary) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create($"{Module}.{selector}"), H(title),
            StatementSource.FromAuthor(Disp(statement)), AssessedProvenance.FromRepo(),
            Blocks([.. commentary.Select(line => Paragraph(Text(line)))]), role);
}
