using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.Hurwitz;

internal sealed class WordRotationDenominatorDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/AURICOmega/Hurwitz/WordRotationDenominator";

    public DocumentDefinition Create()
    {
        Formula d = F.Id("d");
        Formula g = F.Id("g");
        Formula w = F.Id("w");
        Formula l = F.Id("l");
        Formula rotation = C("R", w);
        Formula power = Pow(D(5), C("length", w));
        return DocumentDefinition.Create(ScribeNode.Create(
            "A word in the six norm-five quaternions is reduced exactly when five to its length is the exact denominator of its rotation matrix.",
            H("The exact denominator of the rotation of a quaternion word"),
            Blocks(
                Paragraph(Text("The six letters are the integer quaternions 1 + 2i, 1 - 2i, 1 + 2j, 1 - 2j, 1 + 2k and 1 - 2k of squared norm 5, and conj(g) is the conjugate of the letter g. A word is a finite list of letters. It is reduced when no letter is followed by its conjugate. The product of the letters of w from left to right is value(w).")),
                Paragraph(Text("The rotation R(w) is the matrix of v ↦ p v p⁻¹ on space for p = value(w). The matrix M(w) is the integer matrix of v ↦ p v conj(p), so that R(w) = M(w)/norm(p), and norm(p) is five to the length of w.")),
                Paragraph(Text("Modulo 5, the matrix M(g) of a letter is a column u(g) times a row v(g). For consecutive letters g and h of a word, the junction scalar is the product of the row v(g) with the column u(h), and junction(w) is the product of all junction scalars of w modulo 5.")),
                Paragraph(Text("The mathematics belongs to OmegaMath, and the theorems below apply its proofs.")),
                Law("quaternion-word-rotation-rank-one", "scaled_rotation_rank_one", "The scaled rotation has rank at most one modulo five",
                    All(w, If(Not(C("empty", w)), And(C("congruent", C("M", w), Times(C("junction", w), Times(C("u", C("first", w)), C("v", C("last", w))))), Same(Not(Eq(C("junction", w), D(0))), C("reduced", w))))),
                    "The statement congruent(A, B) says that the matrices A and B agree modulo 5. The letters first(w) and last(w) are the first and the last letter of the nonempty word w. A junction scalar vanishes exactly when the second letter is the conjugate of the first.",
                    "This combines Omega.Hurwitz.FreeGroup.word_rotation_rank_one and Omega.Hurwitz.FreeGroup.junctionProduct_ne_zero_iff."),
                Law("quaternion-word-exact-denominator", "reduced_iff_exact_denominator", "A word is reduced exactly when its denominator is exact",
                    All(w, And(Eq(C("denominator", w), power), Same(C("reduced", w), All(d, Same(C("integral", Times(d, rotation)), Divides(power, d)))))),
                    "The number denominator(w) is the denominator over which the library writes R(w), namely the squared norm of value(w). The statement integral(A) says that every entry of A is an integer, and d runs over the natural numbers. For a reduced word the numbers that clear all entries of R(w) are therefore exactly the multiples of five to its length. For a word that is not reduced some smaller power of five already clears them.",
                    "This combines Omega.Hurwitz.FreeGroup.word_rotation_den, reduced_word_rotation_clears_iff and reduced_iff_exact_denominator."))));
    }

    private static Formula C(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);
    private static Formula Eq(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.Equal, right);
    private static Formula Divides(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.Divides, right);
    private static Formula And(Formula first, params Formula[] rest) =>
        rest.Aggregate(first, (left, right) => new Formula.Logic(left, FormulaLogicOperator.And, right));
    private static Formula If(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Implies, right);
    private static Formula Same(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Iff, right);
    private static Formula Not(Formula body) => new Formula.Not(Paren(body));
    private static Formula All(Formula variables, Formula body) => Grp(Seq(Open, Forall, Sp, variables, Comma, Sp, body, Close));
    private static Formula Paren(Formula inner) => Grp(Seq(Open, inner, Close));
    private static Formula Times(Formula left, Formula right) => new Formula.Binary(left, FormulaBinaryOperator.Multiply, right);
    private static Formula Pow(Formula term, Formula exponent) => new Formula.Power(term, exponent);

    private static DocumentBlock.Describe Law(string id, string selector, string title, Formula statement,
        params string[] commentary) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create($"{Module}.{selector}"), H(title),
            StatementSource.FromAuthor(Disp(statement)), AssessedProvenance.FromRepo(),
            Blocks([.. commentary.Select(line => Paragraph(Text(line)))]), DescribeRole.Theorem);
}
