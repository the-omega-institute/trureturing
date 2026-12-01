using static StrataLint.Scribe.DefinitionDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.DDVV;

internal sealed class GaussianDDVVComplexRepresentationDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Geometry/DDVV/GaussianDDVVComplexRepresentation.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/LinearAlgebra/gelitangzhou2024ddvv");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "GSE in ordinary complex Frobenius norm", H("GSE in ordinary complex Frobenius norm"), Blocks(
            Describe.Lean(
                DescribeId.Create("ddvv-gaussian-ddvv-complex-representation-scalarblock"), DeclarationHandle.Create(Owner + "scalarBlock"),
                H("Scalar quaternion representation"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source), Blocks(Paragraph(Text("For a quaternion q=a+bi+cj+dk, scalarBlock q is the two by two complex matrix with entries a+bi, c+di in the first row and −c+di, a−bi in the second. This is the paper’s representation of z+w j."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("ddvv-gaussian-ddvv-complex-representation-complexrepresentation"), DeclarationHandle.Create(Owner + "complexRepresentation"),
                H("Matrix complex representation"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source), Blocks(Paragraph(Text("For any finite index type A and a quaternionic matrix X on A, complexRepresentation X on Fin 2 × A assigns at ((a,i),(b,j)) the entry (a,b) of scalarBlock(X i j)."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("ddvv-gaussian-ddvv-complex-representation-representation-mul"), DeclarationHandle.Create(Owner + "representation_mul"),
                H("Preserved multiplication"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source), Blocks(Paragraph(Text("For all square quaternionic matrices X and Y on the finite index, complexRepresentation (XY) equals complexRepresentation X multiplied by complexRepresentation Y."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("ddvv-gaussian-ddvv-complex-representation-representation-norm"), DeclarationHandle.Create(Owner + "representation_norm"),
                H("Doubled norm square"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source), Blocks(Paragraph(Text("For every square quaternionic matrix X, the squared ordinary complex Frobenius norm of complexRepresentation X is twice the raw quaternionic squared Frobenius norm of X. This is obtained by summing the scalar block norm identity over all matrix entries."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("ddvv-gaussian-ddvv-complex-representation-quotient-half"), DeclarationHandle.Create(Owner + "quotient_half"),
                H("Pointwise half factor"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source), Blocks(Paragraph(Text("For every finite family B of square quaternionic matrices, the DDVV quotient of the standard complex representations is half the raw quaternionic quotient, including the all-zero family. The numerator doubles and the denominator quadruples."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("ddvv-gaussian-ddvv-complex-representation-gse-complex-expectation"), DeclarationHandle.Create(Owner + "gse_complex_expectation"),
                H("Complex representation GSE expectation"), StatementSource.FromAuthor(ExpectationFormula()),
                AssessedProvenance.FromRepo(Source), Blocks(Paragraph(Text("The quaternionic coordinate law gives independent samples with common positive scale sigma and variance sigma squared per orthonormal coordinate. The standard complex representation acts on each sampled matrix and gives complex matrices of order 2n."))),
                DescribeRole.Theorem,
                openProblemResolutionClaim: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("ge-li-tang-zhou-ddvv-gaussian-quotient"),
                    ResolutionKind.Proved,
                    additionalMembers: [
                        DeclarationHandle.Create("D5/S3/Geometry/DDVV/GaussianDDVV.goe_expectation"),
                        DeclarationHandle.Create("D5/S3/Geometry/DDVV/GaussianDDVV.gue_expectation"),
                        DeclarationHandle.Create("D5/S3/Geometry/DDVV/GaussianDDVV.gse_expectation")
                    ])))));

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

    private static Formula ExpectationFormula()
    {
        Formula n = F.Id("n"), m = F.Id("m"), scale = F.Id("sigma"), z = F.Id("z"), r = F.Id("r");
        Formula reals = F.Seq(F.Mathbb, F.Grp(F.Id("R")));
        Formula nat = new Formula.NamedConstant(FormulaIdentifier.Create("Nat"));
        Formula sampleIndex = Call("Fin", m);
        Formula index = Call("Prod", sampleIndex, Call("UnitIndex", Call("Fin", n), Call("Fin", F.D(4))));
        Formula domain = Call("EuclideanSpace", reals, index);
        Formula matrix = Call("sample", F.Id("quaternionBasis"), Call("smul", scale, z), r);
        Formula representedSample = Parenthesized(F.Seq(r, F.Colon, F.Sp, sampleIndex, F.Sp,
            F.Mapsto, F.Sp, Call("complexRepresentation", matrix)));
        Formula integrand = Parenthesized(F.Seq(z, F.Colon, F.Sp, domain, F.Sp,
            F.Mapsto, F.Sp, Call("ddvv", representedSample)));
        Formula RealCast(Formula value) => Parenthesized(F.Seq(Call("cast", value), F.Colon, F.Sp, reals));
        Formula nReal = RealCast(n), mReal = RealCast(m);
        Formula d = Add(nReal, Mul(RealCast(F.D(4)), RealCast(Call("choose", n, F.D(2)))));
        Formula answer = new Formula.Fraction(
            Mul(Mul(Mul(RealCast(F.D(2)), nReal), Sub(mReal, F.D(1))), Sub(d, F.D(1))),
            Mul(d, Add(Mul(mReal, d), F.D(2))));
        Formula equality = new Formula.Relation(Call("integral", Call("gaussianCoordinates", index), integrand),
            FormulaRelationOperator.Equal, answer);
        return F.Disp(All("n", nat, All("m", nat, Imp(
            new Formula.Logic(Positive(n), FormulaLogicOperator.And, Positive(m)),
            All("sigma", reals, Imp(Positive(scale), equality))))));
    }
}
