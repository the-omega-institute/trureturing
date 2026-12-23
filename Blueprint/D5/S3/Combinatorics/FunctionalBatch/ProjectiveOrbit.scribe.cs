using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.FunctionalBatch;

internal sealed class FunctionalBatchProjectiveOrbitDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/FunctionalBatch/ProjectiveOrbit.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/LinearAlgebra/essayagzabokritskiy2026functionalbatch");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Projective orbit determinant", H("Projective Orbit Determinant"), Blocks(
            Describe.Lean(DescribeId.Create("orbit-determinant"),
                DeclarationHandle.Create(Prefix + "projectiveOrbitMatrix_det"),
                H("Determinant of the orbit translation matrix"), StatementSource.FromAuthor(Disp(Determinant())),
                AssessedProvenance.FromLiterature(Source), Blocks(
                    Paragraph(Text("Essayag and Zabokritskiy, Lemma 3.3. The determinant uses the field order as an integer and the projective point count as a natural exponent. Each dual projective point indexes the finite set of projective points of its kernel. The row and column labels are the scalar orbits of a finite-dimensional space over a finite field. The zero orbit has its own label. The coefficient of x_p in the i,j entry counts nonzero vectors on p that take the chosen row representative into orbit j by translation.")),
                    Paragraph(Text("The constant column has eigenvalue (q − 1)X. A dual projective point h supplies the column q times the indicator of its kernel minus one, with eigenvalue qX_h − X. The weight of the zero orbit is one and the weight of each projective point is q − 1. The weighted Gram matrix is diagonal with nonzero entries. The columns form an invertible square change of basis over the rationals, and cancellation over the integer polynomial ring gives the determinant."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("orbit-coefficient"),
                DeclarationHandle.Create(Prefix + "projectiveOrbitMatrix_det_coeff_ne_zero"),
                H("Every demand occurs in the determinant expansion"), StatementSource.FromAuthor(Disp(Nonvanishing())),
                AssessedProvenance.FromRepo(Source), Blocks(
                    Paragraph(Text("For a field of order 2^ℓ with ℓ at least two and a space of positive dimension, every monomial of degree one more than the projective point count has a nonzero determinant coefficient. The polynomial lies over the integers. The projective points in each dual kernel supply the indexed subsets in the direct coefficient argument."))),
                DescribeRole.Theorem))));

    private static Formula X(string name) => F.Id(name);
    private static Formula N(int value) => new Formula.Number(value);
    private static Formula App(string name, params Formula[] args) => Call(name, args);
    private static Formula Eq(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.Equal, b);
    private static Formula Le(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.LessThanOrEqual, b);
    private static Formula Ne(Formula a, Formula b) => new Formula.Not(Eq(a, b));
    private static Formula Imp(Formula a, Formula b) => new Formula.Logic(a, FormulaLogicOperator.Implies, b);
    private static Formula All(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), type, body);
    private static Formula Add(Formula a, Formula b) => Seq(a, Plus, b);
    private static Formula Times(Formula a, Formula b) => Seq(a, Cdot, b);
    private static Formula Diff(Formula a, Formula b) => Seq(a, Minus, b);
    private static Formula Pow(Formula a, Formula b) => new Formula.Power(a, b);
    private static Formula Nat => X("Nat");
    private static Formula Finsupp(Formula index) => App("Finsupp", index, Nat);
    private static Formula P(Formula a) => Seq(Open, a, Close);

    private static Formula Points => App("Projectivization", X("K"), X("V"));
    private static Formula DualPoints => App("Projectivization", X("K"), App("Dual", X("K"), X("V")));
    private static Formula Order => App("NatCard", X("K"));
    private static Formula Dimension => App("finrank", X("K"), X("V"));
    private static Formula PointCount => App("projectiveCount", Order, Dimension);
    private static Formula OrbitDeterminant => App("det", App("projectiveOrbitMatrix", X("K"), X("V")));

    private static Formula Determinant()
    {
        var incident = P(Seq(P(Seq(X("h"), Colon, DualPoints)), Sp, Mapsto, Sp,
            App("projectivePointsIn", App("projectiveKernel", X("h")))));
        var sign = Pow(P(Diff(N(0), N(1))), PointCount);
        return Geometry(Eq(OrbitDeterminant,
            Times(App("C", Times(sign, P(Diff(Order, N(1))))),
                App("directCoefficientPolynomial", incident, Order))));
    }

    private static Formula Nonvanishing()
    {
        var ell = X("ell");
        var c = X("c");
        var nonzero = Ne(App("coeff", OrbitDeterminant, c), N(0));
        var demand = All("c", Finsupp(Points), Imp(Eq(App("weight", c), Add(PointCount, N(1))), nonzero));
        return Geometry(All("ell", Nat, Imp(Le(N(2), ell),
            Imp(Eq(Order, Pow(N(2), ell)), Imp(Le(N(1), Dimension), demand)))));
    }

    private static Formula Instance(Formula carrier) =>
        Seq(OpenBracket, App("Fintype", carrier), CloseBracket);

    private static Formula Geometry(Formula body) => All("K", X("FiniteField"),
        All("V", App("FiniteDimensionalSpace", X("K")),
            Seq(Instance(Points), Sp, Instance(DualPoints), Sp, body)));
}
