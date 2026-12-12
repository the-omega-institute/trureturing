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
                    Paragraph(Text("Essayag and Zabokritskiy, Lemma 3.3. Write q for the field cardinality, P for its projective point type in V, and N for the cardinality of P. B is the orbit translation matrix. The indexed family incident consists of the projective points of each dual kernel, one subset for each dual projective point. The row and column labels are the scalar orbits of a finite-dimensional space over a finite field. The zero orbit has its own label. The coefficient of x_p in the i,j entry counts nonzero vectors on p that take the chosen row representative into orbit j by translation.")),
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

    private static Formula Determinant()
    {
        var q = X("q");
        var size = X("N");
        return Geometry(Eq(App("det", X("B")),
            Times(App("C", Times(Pow(P(Diff(N(0), N(1))), size), P(Diff(q, N(1))))),
                App("directCoefficientPolynomial", X("incident"), q))));
    }

    private static Formula Nonvanishing()
    {
        var ell = X("ell");
        var c = X("c");
        return Geometry(All("ell", Nat, Imp(Le(N(2), ell),
            Imp(Eq(X("q"), Pow(N(2), ell)),
                Imp(Le(N(1), App("finrank", X("K"), X("V"))),
                    All("c", Finsupp(X("P")), Imp(Eq(App("weight", c), Add(X("N"), N(1))),
                        Ne(App("coeff", App("det", X("B")), c), N(0)))))))));
    }

    private static Formula Geometry(Formula body) =>
        All("K", X("FiniteField"), All("V", App("FiniteDimensionalSpace", X("K")), body));

}
