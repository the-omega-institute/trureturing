using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.LinearAlgebra.Matrix;

internal sealed class DifferenceArraysDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/LinearAlgebra/Matrix/DifferenceArrays";

    public DocumentDefinition Create()
    {
        Formula va = F.Id("a");
        Formula vb = F.Id("b");
        Formula vc = F.Id("c");
        Formula vh = F.Id("h");
        Formula vj = F.Id("j");
        Formula vk = F.Id("k");
        Formula vl = F.Id("l");
        Formula vs = F.Id("s");
        Formula vt = F.Id("t");
        Formula vv = F.Id("v");
        return DocumentDefinition.Create(ScribeNode.Create(
            "A square array over a commutative ring consists of the differences of a family exactly when it adds along three indices, and the family is unique up to a shift.",
            H("Arrays of differences of one family"),
            Blocks(
                Paragraph(Text("Let R be a commutative ring and I an index set with one chosen element. Families and arrays with entries in R are indexed by I and by pairs from I. A complex array W is given by its real part a and its imaginary part b.")),
                Paragraph(Text("The mathematics belongs to OmegaMath, and the theorems below apply its proofs.")),
                Law("array-of-differences-iff", "array_of_differences_iff", "Which arrays consist of differences",
                    And(All(vv, Same(All(Vars(vj, vk, vl), Eq(Plus(C("v", vj, vk), C("v", vk, vl)),
                        C("v", vj, vl))), Some(vs, All(Vars(vj, vk), Eq(C("v", vj, vk), Minus(C("s",
                        vj), C("s", vk))))))), All(Vars(vs, vt), If(All(Vars(vj, vk), Eq(Minus(C("s",
                        vj), C("s", vk)), Minus(C("t", vj), C("t", vk)))), Some(vc, All(vj, Eq(C("s",
                        vj), Plus(C("t", vj), vc))))))),
                    "The index set may be infinite.",
                    "These are Omega.DifferenceArray.exists_differences_iff and differences_unique."),
                Law("reciprocal-array-iff", "reciprocal_array_iff", "Arrays of reciprocals",
                    All(Vars(va, vb, vc, vh), If(Eq(Times(vc, vh), D(1)), Same(And(All(Vars(vj,
                        vk), Eq(C("a", vj, vk), D(1))), All(Vars(vj, vk, vl), And(Eq(Minus(Plus(C("a",
                        vj, vk), C("a", vk, vl)), C("a", vj, vl)), D(1)), Eq(Minus(Plus(C("b", vj, vk),
                        C("b", vk, vl)), C("b", vj, vl)), D(0))))), Some(vs, All(Vars(vj, vk),
                        And(Eq(C("a", vj, vk), D(1)), Eq(C("b", vj, vk), Neg(Times(vc, Minus(C("s",
                        vj), C("s", vk))))))))))),
                    "For real numbers and c = 1/r with r > 0 these are the entrywise reciprocals of the matrices with the entries r/(r - i(s(j) - s(k))).",
                    "This is Omega.DifferenceArray.exists_family_iff_of_parts."))));
    }

    private static Formula C(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);
    private static Formula Eq(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.Equal, right);
    private static Formula And(Formula first, params Formula[] rest) =>
        rest.Aggregate(first, (left, right) => new Formula.Logic(left, FormulaLogicOperator.And, right));
    private static Formula If(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Implies, right);
    private static Formula Same(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Iff, right);
    private static Formula Plus(Formula left, Formula right) =>
        new Formula.Binary(left, FormulaBinaryOperator.Add, right);
    private static Formula Minus(Formula left, Formula right) =>
        new Formula.Binary(left, FormulaBinaryOperator.Subtract, right);
    private static Formula Times(Formula left, Formula right) =>
        new Formula.Binary(left, FormulaBinaryOperator.Multiply, right);
    private static Formula Neg(Formula body) => new Formula.Negate(body);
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
