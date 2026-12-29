using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Algebra;

internal sealed class ThreeAxisWordImagesDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Algebra/ThreeAxisWordImages";

    public DocumentDefinition Create()
    {
        Formula P = F.Id("P"), Q = F.Id("Q"), E = F.Id("E"), J = F.Id("J"), c = F.Id("c"), x = F.Id("x");
        return DocumentDefinition.Create(ScribeNode.Create(
            "On three axes over the field with four elements the idempotent words correspond to the sets with prescribed values on some axes, every word has the image of an idempotent word, and idempotent words commute exactly when they fix a common vector.",
            H("Images of words on three axes over the field with four elements"),
            Blocks(
                Paragraph(Text("A vector has three coordinates in the field with four elements. A word P is a pair (a, b) of vectors and acts by act(P, x) = ax + b, computed on each axis. The product of (a, b) and (c, d) is (ac, ad + b), and a word is idempotent when P · P = P. The image im(P) is the set of all values of P.")),
                Paragraph(Text("For a function J from the three axes to the Booleans and a vector c, flat(J, c) is the set of all vectors x with xᵢ = cᵢ on every axis i for which J(i) is true.")),
                Paragraph(Text("The mathematics belongs to OmegaMath, and the theorems below apply its proofs.")),
                Law("three-axis-images-flats", "idempotent_images_are_flats", "Idempotent words correspond to flats",
                    And(All(Vars(P), If(Eq(Times(P, P), P), Some(Vars(J, c), Eq(C("im", P), C("flat", J, c))))), All(Vars(P, Q), If(And(Eq(Times(P, P), P), Eq(Times(Q, Q), Q), Eq(C("im", P), C("im", Q))), Eq(P, Q))), All(Vars(J, c), Some(Vars(P), And(Eq(Times(P, P), P), Eq(C("im", P), C("flat", J, c)))))),
                    "Every flat is the image of exactly one idempotent word.",
                    "The clauses are Omega.ClosedWord.Word.image_eq_flat, eq_of_image_eq and exists_unique_image_eq_flat."),
                Law("three-axis-images-every-word", "every_image_is_idempotent_image", "Every image is the image of an idempotent word",
                    All(Vars(P), Some(Vars(E), And(Eq(Times(E, E), E), Eq(C("im", E), C("im", P))))),
                    "The word P need not be idempotent.",
                    "This is Omega.ClosedWord.Word.exists_idempotent_image."),
                Law("three-axis-images-commute", "idempotent_words_commute_iff", "When idempotent words commute",
                    All(Vars(P, Q), If(And(Eq(Times(P, P), P), Eq(Times(Q, Q), Q)), And(Same(Eq(Times(P, Q), Times(Q, P)), Some(Vars(x), And(Eq(C("act", P, x), x), Eq(C("act", Q, x), x)))), Same(Eq(Times(P, Q), Times(Q, P)), Eq(C("im", Times(P, Q)), C("intersection", C("im", P), C("im", Q))))))),
                    "Two idempotent words that prescribe different values on one axis do not commute.",
                    "The clauses are Omega.ClosedWord.Word.comp_comm_iff and comp_comm_iff_image."))));
    }

    private static Formula C(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);
    private static Formula Eq(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.Equal, right);
    private static Formula And(Formula first, params Formula[] rest) =>
        rest.Aggregate(first, (left, right) => new Formula.Logic(left, FormulaLogicOperator.And, right));
    private static Formula If(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Implies, right);
    private static Formula Same(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Iff, right);
    private static Formula Times(Formula left, Formula right) => new Formula.Binary(left, FormulaBinaryOperator.Multiply, right);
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
