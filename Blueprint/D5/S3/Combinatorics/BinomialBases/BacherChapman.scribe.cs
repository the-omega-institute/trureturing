using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.BinomialBases;

internal sealed class BacherChapmanDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/BinomialBases/BacherChapman.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/QuadraticForms/bacherchapman2004pascal");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Characteristic polynomials of symmetric Pascal matrices at and above a prime power.",
        H("Bacher–Chapman Conjecture 1.6"),
        Blocks(
            DescribeDefinition("pascal", "The symmetric Pascal matrix", PascalEntry(),
                "For a commutative coefficient ring, chi(p,n) denotes the characteristic polynomial of P(n) over ZMod p, with indeterminate t. Reduce maps the integral coefficients to ZMod p. The indices run from zero to n minus one. Entry (i,j) is the binomial coefficient of i+j choose i."),
            DescribeDefinition("correction", "The integral determinant", Correction(),
                "The determinant combines the size-k identity matrix with the size-k Pascal matrix. The scalar polynomials are t^4−2t and 1−2t^3."),
            DescribeDefinition("epsilon", "The representative modulo three", Epsilon(),
                "The residues 0, 1 and 2 have respective integer representatives 0, 1 and −1."),
            DescribeTheorem("cleared_characteristic_polynomial", "The cleared polynomial identity",
                All("k", Nat, PrimePowers(Cleared(C("c", K)))),
                "Frobenius identifies the blocks at size q+k. The size-q matrix cubes to the identity, and the first k by k corner of its square vanishes under 2k≤q. Multiplication by a block triangular matrix of determinant (t^3−1)^k gives the identity over the polynomial ring.",
                AssessedProvenance.FromRepo(Source)),
            DescribeTheorem("correction_specification", "Monicity, degree and reciprocity",
                All("k", Nat, Integral(C("c", K))),
                "The degree-four matrix coefficient is the identity. Degree-four reflection exchanges the scalar polynomials. The Pascal factorization into a triangular shift and its transpose, and the alternating-sign conjugation of the inverse shift, show that exchanging the polynomials preserves the determinant.",
                AssessedProvenance.FromRepo(Source)),
            DescribeTheorem("prime_power_characteristic_polynomial", "The characteristic polynomial at size q",
                All("p", Nat, Imp(C("Prime", P), All("e", Nat, SizeQ()))),
                "Proposition 1.2 gives this factorization. The signed homogeneous action on polynomials of bounded degree is triangular in a translated basis over the complex numbers. Its diagonal repeats the three cube roots of unity. The integral polynomial identity reduces in every characteristic, including characteristic three.",
                AssessedProvenance.FromLiterature(Source)),
            DescribeTheorem("result", "The universal reciprocal polynomial",
                Result(),
                "One integral polynomial works for each k before the prime and its exponent are chosen. Reflection in degree 4k expresses the inversion symmetry. The cleared equality lies in the polynomial ring, and the signed exponents are taken in its fraction field. In characteristic three the quadratic factor equals the square of the linear factor, and cancellation uses their nonzero product. The case q=1 has k=0.",
                AssessedProvenance.FromRepo(Source),
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("bacher-chapman-pascal-characteristic-polynomial"),
                    ResolutionKind.Proved)))));

    private static DocumentBlock DescribeDefinition(string declaration, string title, Formula statement, string explanation) =>
        Describe.Lean(DescribeId.Create("bacher-chapman-" + declaration.Replace('_', '-')),
            DeclarationHandle.Create(Prefix + declaration), H(title), StatementSource.FromAuthor(Disp(statement)),
            AssessedProvenance.FromRepo(Source), Blocks(Paragraph(Text(explanation))), DescribeRole.Definition);

    private static DocumentBlock DescribeTheorem(string declaration, string title, Formula statement,
        string explanation, AssessedProvenance provenance, OpenProblemResolutionClaim? resolution = null) =>
        Describe.Lean(DescribeId.Create("bacher-chapman-" + declaration.Replace('_', '-')),
            DeclarationHandle.Create(Prefix + declaration), H(title), StatementSource.FromAuthor(Disp(statement)),
            provenance, Blocks(Paragraph(Text(explanation))), DescribeRole.Theorem,
            openProblemResolutionClaim: resolution);

    private static Formula Nat => V("Nat");
    private static Formula K => V("k");
    private static Formula P => V("p");
    private static Formula Q => Power(P, V("e"));
    private static Formula T => V("t");
    private static Formula A => Add(Add(Power(T, N(2)), T), N(1));
    private static Formula B => Sub(T, N(1));
    private static Formula E => C("epsilon", Q);
    private static Formula QuadExponent => new Formula.Fraction(Sub(Q, E), N(3));
    private static Formula LinExponent => new Formula.Fraction(Add(Q, Mul(N(2), E)), N(3));

    private static Formula PascalEntry()
    {
        var i = V("i");
        var j = V("j");
        var n = V("n");
        return All("n", Nat, All("i", C("Fin", n), All("j", C("Fin", n),
            Equal(C("P", n, i, j), C("choose", Add(i, j), i)))));
    }

    private static Formula Correction() => All("k", Nat, Equal(C("c", K),
        C("det", Add(Mul(Sub(Power(T, N(4)), Mul(N(2), T)), C("I", K)),
            Mul(Sub(N(1), Mul(N(2), Power(T, N(3)))), C("P", K))))));

    private static Formula Epsilon()
    {
        var q = V("q");
        var residue = new Formula.Modulo(q, N(3));
        var e = C("epsilon", q);
        return All("q", Nat, And(Imp(Equal(residue, N(0)), Equal(e, N(0))),
            And(Imp(Equal(residue, N(1)), Equal(e, N(1))),
                Imp(Equal(residue, N(2)), Equal(e, new Formula.Negate(N(1)))))));
    }

    private static Formula PrimePowers(Formula body) =>
        All("p", Nat, Imp(C("Prime", P), All("e", Nat, Imp(Le(Mul(N(2), K), Q), body))));

    private static Formula Cleared(Formula c) =>
        Equal(Mul(Power(Sub(Power(T, N(3)), N(1)), K), C("chi", P, Add(Q, K))),
            Mul(C("chi", P, Q), C("reduce", P, c)));

    private static Formula SizeQ() =>
        Equal(C("chi", P, Q), Mul(Power(A, QuadExponent), Power(B, LinExponent)));

    private static Formula Integral(Formula c) =>
        And(C("Monic", c), And(Equal(C("natDegree", c), Mul(N(4), K)),
            Equal(C("reflect", Mul(N(4), K), c), c)));

    private static Formula Result()
    {
        var c = V("w");
        var signed = Equal(C("chi", P, Add(Q, K)),
            Mul(Mul(Power(A, Sub(QuadExponent, K)), Power(B, Sub(LinExponent, K))), C("reduce", P, c)));
        return All("k", Nat, new Formula.Bind(FormulaQuantifier.Exists, FormulaIdentifier.Create("w"),
            C("Polynomial", new Formula.Integers()), And(Equal(c, C("c", K)),
                And(Integral(c), PrimePowers(And(Cleared(c), signed))))));
    }

    private static Formula V(string name) => F.Id(name);
    private static Formula N(long value) => new Formula.Number(value);
    private static Formula C(string name, params Formula[] arguments) => new Formula.Apply(V(name), [.. arguments]);
    private static Formula All(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), type, body);
    private static Formula Add(Formula a, Formula b) => new Formula.Binary(a, FormulaBinaryOperator.Add, b);
    private static Formula Sub(Formula a, Formula b) => new Formula.Binary(a, FormulaBinaryOperator.Subtract, b);
    private static Formula Mul(Formula a, Formula b) => new Formula.Binary(a, FormulaBinaryOperator.Multiply, b);
    private static Formula Power(Formula a, Formula b) => new Formula.Power(a, b);
    private static Formula Equal(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.Equal, b);
    private static Formula Le(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.LessThanOrEqual, b);
    private static Formula And(Formula a, Formula b) => new Formula.Logic(a, FormulaLogicOperator.And, b);
    private static Formula Imp(Formula a, Formula b) => new Formula.Logic(a, FormulaLogicOperator.Implies, b);
}
