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
                StatementSource.FromAuthor(Disp(VolumeAndBound())),
                AssessedProvenance.FromRepo(Tsuchiya),
                Blocks(
                    Paragraph(Text("Let P be a lattice polytope in affine-lattice coordinates. For natural a, b and k with either k at least two or a equal to zero, suppose its Ehrhart numerator is one plus a times the kth power of the variable plus b times its (2k)th power. The normalized volume equals one plus a plus b for every b. The bound fourteen times the quantity b plus one applies when b is at least two or a is zero. When a is zero the exact volume is b plus one. The displayed t is the formal power-series indeterminate. The numerator uses integer coefficients and the volume uses real casts. Taking a at least one, b at least two and k at least two gives the published question with the single positive real constant fourteen.")),
                    Paragraph(Text("The exponent condition makes the linear coefficient vanish, so P is a simplex whose lattice points are its vertices. Its height-zero fiber is the identity. For k equal to zero the constant coefficient forces a and b to vanish, and every element has height zero. For positive k the disjoint fibers at zero, k and 2k have sizes one, a and b. The lattice index and simplex volume formulas identify their total with normalized volume. Opposite heights count the nonzero coordinates. The finite-group order estimate then applies when b is at least two.")),
                    Paragraph(Text("The exponent condition is needed for this simplex proof. The rectangle with sides two and three has k equal to one, a equal to nine and b equal to two. Its Ehrhart polynomial is (2j+1)(3j+1) and its normalized volume is twelve. Equality for arbitrary polytopes in the positive linear coefficient case needs a general volume argument. Tsuchiya's Theorem 1.2 gives an estimate linear in b for a quadratic numerator when k equals one and b is at least two.")),
                    Paragraph(Text("At b equal to one and positive a, Proposition 1.3 and Remark 1.4 give examples of volume 9k for powers of three. At k equal to nine the volume is eighty-one with a equal to seventy-nine, exceeding twenty-eight. The same family gives unbounded volume along nonsquarefree exponents. At b equal to zero, take the Reeve tetrahedron with fourth vertex (1,1,m) and the other vertices zero and the first two unit vectors. Its nonidentity representatives all have height two, so k is two, a is m minus one and its volume is m. Thus there is no bound depending only on b across all the inputs to the volume equality. Example 4.5 gives volume four times the quantity b plus one in the question's range."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(ProblemSlugRef.Create("tsuchiya-2026-question-4-6"), ResolutionKind.Proved)))));

    private static Formula VolumeAndBound()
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
        var volume = Call("normalizedVolume", carrier);
        var exactVolume = new Formula.Relation(volume, FormulaRelationOperator.Equal,
            Add(Add(Number(1), a), b));
        var estimate = Le(volume,
            Mul(Number(14), Seq(Left, Open, Add(b, Number(1)), Right, Close)));
        var exponentCondition = new Formula.Logic(Le(Number(2), k), FormulaLogicOperator.Or,
            new Formula.Relation(a, FormulaRelationOperator.Equal, Number(0)));
        var boundCondition = new Formula.Logic(Le(Number(2), b), FormulaLogicOperator.Or,
            new Formula.Relation(a, FormulaRelationOperator.Equal, Number(0)));
        var conditionalBound = Implies(boundCondition, estimate);
        var statement = Implies(exponentCondition,
            Implies(new Formula.Relation(numerator, FormulaRelationOperator.Equal, trinomial),
                new Formula.Logic(exactVolume, FormulaLogicOperator.And, conditionalBound)));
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
