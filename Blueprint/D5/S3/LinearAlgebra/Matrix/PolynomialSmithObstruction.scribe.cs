using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.LinearAlgebra.Matrix;

internal sealed class PolynomialSmithObstructionDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/LinearAlgebra/Matrix/PolynomialSmithObstruction.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A sufficiently early change in specialization rank excludes an ordered Smith diagonal.",
        H("Specialization ranks and polynomial Smith form"),
        Blocks(
            Describe.Lean(DescribeId.Create("has-smith-normal-form"),
                DeclarationHandle.Create(Prefix + "HasSmithNormalForm"),
                H("Polynomial Smith form"), StatementSource.FromAuthor(Disp(Formula1())),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The diagonal is reached by row and column changes with unit determinants. Its entries are ordered by divisibility."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("specialization-rank-obstruction"),
                DeclarationHandle.Create(Prefix + "not_hasSmithNormalForm_of_evalTwo_rank_drop"),
                H("Specialization rank obstruction"), StatementSource.FromAuthor(Disp(Formula2())),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The specialization map applies the same coefficient homomorphism and evaluates at a or b. If a Smith diagonal exists, the index given by the lower rank is the first factor that vanishes at a but survives at b. This factor has positive degree and divides every later factor. Their number exceeds the determinant degree, which is the sum of all factor degrees."))),
                DescribeRole.Theorem))));

    private static Formula Round(Formula value) => Seq(Open, value, Close);
    private static Formula Call(string name, params Formula[] arguments) =>
        new Formula.Apply(F.Id(name), [.. arguments]);
    private static Formula Bind(FormulaQuantifier quantifier, string name, Formula type, Formula body) =>
        new Formula.Bind(quantifier, FormulaIdentifier.Create(name), type, body);

    private static Formula Formula1() =>
        Bind(FormulaQuantifier.ForAll, "R", F.Id("Type"), Seq(OpenBracket, Call("CommRing", F.Id("R")), CloseBracket, Sp, Bind(FormulaQuantifier.ForAll, "n", Seq(Mathbb, Grp(F.Id("N"))), Bind(FormulaQuantifier.ForAll, "M", Call("Matrix", Call("Fin", F.Id("n")), Call("Fin", F.Id("n")), F.Id("R")), new Formula.Logic(Round(Call("HasSmithNormalForm", F.Id("M"))), FormulaLogicOperator.Iff, Round(Bind(FormulaQuantifier.Exists, "U", Call("Matrix", Call("Fin", F.Id("n")), Call("Fin", F.Id("n")), F.Id("R")), Bind(FormulaQuantifier.Exists, "V", Call("Matrix", Call("Fin", F.Id("n")), Call("Fin", F.Id("n")), F.Id("R")), Bind(FormulaQuantifier.Exists, "d", Call("Function", Call("Fin", F.Id("n")), F.Id("R")), new Formula.Logic(Round(Call("IsUnit", Call("det", F.Id("U")))), FormulaLogicOperator.And, Round(new Formula.Logic(Round(Call("IsUnit", Call("det", F.Id("V")))), FormulaLogicOperator.And, Round(new Formula.Logic(Round(new Formula.Relation(Seq(Seq(F.Id("U"), Sp, Cdot, Sp, F.Id("M")), Sp, Cdot, Sp, F.Id("V")), FormulaRelationOperator.Equal, Call("diagonal", F.Id("d")))), FormulaLogicOperator.And, Round(Bind(FormulaQuantifier.ForAll, "i", Call("Fin", F.Id("n")), Bind(FormulaQuantifier.ForAll, "j", Call("Fin", F.Id("n")), new Formula.Logic(Round(Call("le", F.Id("i"), F.Id("j"))), FormulaLogicOperator.Implies, Round(Call("Dvd", Call("d", F.Id("i")), Call("d", F.Id("j"))))))))))))))))))))));

    private static Formula Formula2() =>
        Bind(FormulaQuantifier.ForAll, "R", F.Id("Type"), Bind(FormulaQuantifier.ForAll, "K", F.Id("Type"), Seq(OpenBracket, Call("CommRing", F.Id("R")), CloseBracket, Sp, Seq(OpenBracket, Call("IsDomain", F.Id("R")), CloseBracket, Sp, Seq(OpenBracket, Call("Field", F.Id("K")), CloseBracket, Sp, Bind(FormulaQuantifier.ForAll, "n", Seq(Mathbb, Grp(F.Id("N"))), Bind(FormulaQuantifier.ForAll, "M", Call("Matrix", Call("Fin", F.Id("n")), Call("Fin", F.Id("n")), Call("Polynomial", F.Id("R"))), Bind(FormulaQuantifier.ForAll, "rho", Call("RingHom", F.Id("R"), F.Id("K")), Bind(FormulaQuantifier.ForAll, "a", F.Id("K"), Bind(FormulaQuantifier.ForAll, "b", F.Id("K"), new Formula.Logic(Round(new Formula.Relation(Call("det", F.Id("M")), FormulaRelationOperator.NotEqual, D(0))), FormulaLogicOperator.Implies, Round(new Formula.Logic(Round(new Formula.Relation(Call("rank", Call("specialize", F.Id("M"), F.Id("rho"), F.Id("a"))), FormulaRelationOperator.LessThan, Seq(F.Id("n"), Sp, Minus, Sp, Call("deg", Call("det", F.Id("M")))))), FormulaLogicOperator.Implies, Round(new Formula.Logic(Round(new Formula.Relation(Call("rank", Call("specialize", F.Id("M"), F.Id("rho"), F.Id("a"))), FormulaRelationOperator.LessThan, Call("rank", Call("specialize", F.Id("M"), F.Id("rho"), F.Id("b"))))), FormulaLogicOperator.Implies, Round(new Formula.Not(Round(Call("HasSmithNormalForm", F.Id("M"))))))))))))))))))));
}
