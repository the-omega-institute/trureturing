using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Geometry.Ehrhart;

internal sealed class TsuchiyaQuestion46Document : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Geometry/Ehrhart/TsuchiyaQuestion46.";
    private static readonly LibraryNoteRef Tsuchiya = LibraryNoteRef.Create("D5/L/Convexity/tsuchiya2026scott");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Tsuchiya Question 4.6",
        H("Tsuchiya Question 4.6"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("tsuchiya-question-4-6"),
                DeclarationHandle.Create(Owner + "tsuchiya_question_4_6"),
                H("tsuchiya_question_4_6"),
                StatementSource.FromAuthor(Disp(Bound())),
                AssessedProvenance.FromRepo(Tsuchiya),
                Blocks(Paragraph(Text("In every dimension d, let P be any lattice polytope in its affine-lattice coordinates. For natural coefficients a and b and a natural exponent k with b at least two and either k at least two or a equal to zero, assume its Ehrhart numerator equals one plus a times the kth power of the variable plus b times its (2k)th power. Then the normalized volume of P is at most fourteen times b plus fourteen. This includes k equal to one when a is zero. Taking a at least one and k at least two answers the published question with the positive absolute constant fourteen. The displayed t is the formal power-series indeterminate. The coefficients are cast into the integers in the numerator and b is cast into the reals in the bound.")),
                    Paragraph(Text("The coefficient of t vanishes because either k is at least two or the middle term is zero. Thus the polytope is a simplex whose integral points are exactly its vertices. The height fibers of the torus kernel give its Ehrhart coefficients. The height-zero fiber contains only the identity, so the constant coefficient is one. At k equal to zero the proposed numerator has constant coefficient one plus a plus b, which is larger than one. Hence k is positive, each nonidentity element has height k or 2k, and exactly b have height 2k. Opposite heights count the nonzero coordinates. Since b is at least two, the finite-group order bound applies, and the order equals the normalized volume by the two determinant identities."))),
                DescribeRole.Theorem))));

    private static Formula Bound()
    {
        var d = F.Id("d");
        var polytope = F.Id("P");
        var a = F.Id("a");
        var b = F.Id("b");
        var k = F.Id("k");
        var x = F.Id("t");
        var naturals = Seq(Mathbb, Grp(F.Id("N")));
        var carrier = Call("carrier", polytope);
        var numerator = Call("hStar", d, Call("ehrhart", carrier));
        var trinomial = Add(Add(Number(1), Mul(a, new Formula.Power(x, k))),
            Mul(b, new Formula.Power(x, Mul(Number(2), k))));
        var estimate = Le(Call("normalizedVolume", carrier),
            Mul(Number(14), Seq(Left, Open, Add(b, Number(1)), Right, Close)));
        var exponentCondition = new Formula.Logic(Le(Number(2), k), FormulaLogicOperator.Or,
            new Formula.Relation(a, FormulaRelationOperator.Equal, Number(0)));
        var statement = Implies(Le(Number(2), b), Implies(exponentCondition,
            Implies(new Formula.Relation(numerator, FormulaRelationOperator.Equal, trinomial), estimate)));
        return All("d", naturals, All("P", Call("LatticePolytope", d),
            All("a", naturals, All("b", naturals, All("k", naturals, statement)))));
    }

    private static Formula Call(string name, params Formula[] args) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. args]);

    private static Formula Number(int n) => new Formula.Number(n);

    private static Formula Add(Formula lhs, Formula rhs) =>
        new Formula.Binary(lhs, FormulaBinaryOperator.Add, rhs);

    private static Formula Mul(Formula lhs, Formula rhs) =>
        new Formula.Binary(lhs, FormulaBinaryOperator.Multiply, rhs);

    private static Formula Le(Formula lhs, Formula rhs) =>
        new Formula.Relation(lhs, FormulaRelationOperator.LessThanOrEqual, rhs);

    private static Formula Implies(Formula antecedent, Formula consequent) =>
        new Formula.Logic(antecedent, FormulaLogicOperator.Implies, consequent);

    private static Formula All(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), type, body);

}
