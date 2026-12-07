using static StrataLint.Scribe.DefinitionDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.DDVV;

internal sealed class GaussianDDVVDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Geometry/DDVV/GaussianDDVV.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/LinearAlgebra/gelitangzhou2024ddvv");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Ge–Li–Tang–Zhou Question 4.1", H("Ge–Li–Tang–Zhou Question 4.1"), Blocks(
            Paragraph(Text("Question 4.1 displays a normalized scalar DDVV quotient. These theorems evaluate its expectation under independent samples with a common positive Gaussian scale. The matrix-valued commutator and the unnormalized squared commutator sum are separate observables.")),
            Describe.Lean(
                DescribeId.Create("ddvv-gaussian-ddvv-gaussiancoordinates"), DeclarationHandle.Create(Owner + "gaussianCoordinates"),
                H("Gaussian coordinate law"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source), Blocks(Paragraph(Text("For any finite index type I, gaussianCoordinates I is Mathlib stdGaussian on EuclideanSpace real I with its canonical real inner product. The standard orthonormal coordinate basis gives the pushforward of a product of independent centered real Gaussians with variance one."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("ddvv-gaussian-ddvv-ddvv"), DeclarationHandle.Create(Owner + "ddvv"),
                H("The DDVV quotient"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source), Blocks(Paragraph(Text("For a finite sample family B of square matrices, ddvv B is the sum over ordered pairs r,s of the squared raw Frobenius norm of B(r)B(s) − B(s)B(r), divided by the square of the sum over r of squared raw Frobenius norms of B(r). Lean’s total real division assigns zero to the all-zero sample."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("ddvv-gaussian-ddvv-sample"), DeclarationHandle.Create(Owner + "sample"),
                H("Actual Hermitian Gaussian coordinate assembly"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source), Blocks(Paragraph(Text("For finite matrix index A, scalar index K and sample index R, sample q z r is the sum of z(r,a) times matrixUnit q a over the full UnitIndex A K. Standard Gaussian z on R × UnitIndex gives jointly independent real coordinates. With the full orthonormal basis of the self-adjoint space, replacing z with sigma times z gives independent Frobenius-isotropic Gaussian matrices with variance sigma squared per orthonormal coordinate."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("ddvv-gaussian-ddvv-realbasis"), DeclarationHandle.Create(Owner + "realBasis"),
                H("Real scalar basis"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source), Blocks(Paragraph(Text("The real orthonormal coordinate basis indexed by Fin 1 maps its unique index to one."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("ddvv-gaussian-ddvv-complexbasis"), DeclarationHandle.Create(Owner + "complexBasis"),
                H("Complex scalar basis"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source), Blocks(Paragraph(Text("The complex scalar basis indexed by Fin 2 uses Mathlib’s ordered orthonormal basis (1,i)."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("ddvv-gaussian-ddvv-quaternionbasis"), DeclarationHandle.Create(Owner + "quaternionBasis"),
                H("Quaternion scalar basis"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source), Blocks(Paragraph(Text("The quaternion scalar basis indexed by Fin 4 is induced by the Mathlib real isometry taking a quaternion to its four components in order (1,i,j,k)."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("ddvv-gaussian-ddvv-goe-expectation"), DeclarationHandle.Create(Owner + "goe_expectation"),
                H("GOE expectation"), StatementSource.FromAuthor(ExpectationFormula(1, "realBasis")),
                AssessedProvenance.FromRepo(Source), Blocks(Paragraph(Text("For positive matrix order n and sample count m and real sigma > 0, the expected ddvv quotient of sample realBasis (sigma times z) under gaussianCoordinates is n(m−1)(d−1)/[d(md+2)] with d=n+choose(n,2)."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("ddvv-gaussian-ddvv-gue-expectation"), DeclarationHandle.Create(Owner + "gue_expectation"),
                H("GUE expectation"), StatementSource.FromAuthor(ExpectationFormula(2, "complexBasis")),
                AssessedProvenance.FromRepo(Source), Blocks(Paragraph(Text("For positive n and m and real sigma > 0, the expected ddvv quotient of sample complexBasis (sigma times z) under gaussianCoordinates is 2n(m−1)(d−1)/[d(md+2)] with d=n+2 choose(n,2)."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("ddvv-gaussian-ddvv-gse-expectation"), DeclarationHandle.Create(Owner + "gse_expectation"),
                H("Raw quaternionic GSE expectation"), StatementSource.FromAuthor(ExpectationFormula(4, "quaternionBasis")),
                AssessedProvenance.FromRepo(Source), Blocks(Paragraph(Text("For positive n and m and real sigma > 0, the expected ddvv quotient of sample quaternionBasis (sigma times z) under gaussianCoordinates is 4n(m−1)(d−1)/[d(md+2)] with d=n+4 choose(n,2). The raw integer-coordinate quaternion multiplication table supplies the same-edge identity for distinct scalar basis units. All three results include n=1 and m=1, which give zero."))),
                DescribeRole.Theorem))));

    private static Formula Call(string name, params Formula[] args) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. args]);
    private static Formula All(string name, Formula domain, Formula body) =>
        new Formula.BindMany(FormulaQuantifier.ForAll,
            [new Formula.BoundVariable(FormulaIdentifier.Create(name), domain)], body);
    private static Formula Add(Formula a, Formula b) => new Formula.Binary(a, FormulaBinaryOperator.Add, b);
    private static Formula Sub(Formula a, Formula b) => new Formula.Binary(a, FormulaBinaryOperator.Subtract, b);
    private static Formula Mul(Formula a, Formula b) => new Formula.Binary(a, FormulaBinaryOperator.Multiply, b);
    private static Formula Positive(Formula a) => new Formula.Relation(F.D(0), FormulaRelationOperator.LessThan, a);
    private static Formula Imp(Formula a, Formula b) => new Formula.Logic(a, FormulaLogicOperator.Implies, b);
    private static Formula Parenthesized(Formula value) => F.Seq(F.Open, value, F.Close);
    private static Formula RealCast(Formula value, Formula reals) =>
        Parenthesized(F.Seq(Call("cast", value), F.Colon, F.Sp, reals));

    private static Formula ExpectationFormula(byte beta, string basis)
    {
        Formula n = F.Id("n"), m = F.Id("m"), scale = F.Id("sigma"), z = F.Id("z");
        Formula r = F.Seq(F.Mathbb, F.Grp(F.Id("R")));
        Formula nat = new Formula.NamedConstant(FormulaIdentifier.Create("Nat"));
        Formula index = Call("Prod", Call("Fin", m), Call("UnitIndex", Call("Fin", n), Call("Fin", F.D(beta))));
        Formula domain = Call("EuclideanSpace", r, index);
        Formula integrand = Parenthesized(F.Seq(z, F.Colon, F.Sp, domain, F.Sp, F.Mapsto, F.Sp,
            Call("ddvv", Call("sample", F.Id(basis), Call("smul", scale, z)))));
        Formula nReal = RealCast(n, r), mReal = RealCast(m, r);
        Formula d = Add(nReal, Mul(RealCast(F.D(beta), r), RealCast(Call("choose", n, F.D(2)), r)));
        Formula answer = new Formula.Fraction(
            Mul(Mul(Mul(RealCast(F.D(beta), r), nReal), Sub(mReal, F.D(1))), Sub(d, F.D(1))),
            Mul(d, Add(Mul(mReal, d), F.D(2))));
        Formula equality = new Formula.Relation(Call("integral", Call("gaussianCoordinates", index), integrand),
            FormulaRelationOperator.Equal, answer);
        return F.Disp(All("n", nat, All("m", nat, Imp(
            new Formula.Logic(Positive(n), FormulaLogicOperator.And, Positive(m)),
            All("sigma", r, Imp(Positive(scale), equality))))));
    }
}
