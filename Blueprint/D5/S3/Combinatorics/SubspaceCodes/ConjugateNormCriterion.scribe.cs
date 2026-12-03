using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.SubspaceCodes;

internal sealed class ConjugateNormCriterionDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/Combinatorics/SubspaceCodes/ConjugateNormCriterion";
    private const string Digest = "Trace and norm characterize fixed conjugate Ore coefficients.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader(Gid, Digest, "evidence-not-specified-by-formal-manifest"),
        H("A conjugate coefficient in trace and norm coordinates"), Blocks(
            Describe.Lean(DescribeId.Create("conjugate-norm-criterion"),
                DeclarationHandle.Create(Gid + ".conjugate_norm_criterion"),
                H("Fixedness and reconstruction"),
                StatementSource.FromAuthor(Disp(Statement())), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Let K be any field of characteristic two, rho an involutive ring automorphism, and a an element not fixed by rho. Set s = a + rho(a), r = a/s, w = r rho(r), and beta = a^5 + rho(a)^2. Then beta is fixed exactly when s^3(w^2 + w + 1) = 1, and in that case beta = s^5(w^3 + w + 1). No finiteness or prescribed fixed-field hypothesis is needed.")),
                    Paragraph(Text(
                    "The trace s is nonzero and fixed, rho(r) = r + 1, and w is fixed. The norm relation gives r^2 = r + w, hence r^4 = r + w + w^2 and r^5 = r(w^2 + w + 1) + w. Thus beta = s^5[r(w^2 + w + 1) + w] + s^2(r + w + 1). Adding its conjugate gives s^2[s^3(w^2 + w + 1) + 1]; cancelling the nonzero s^2 proves the equivalence. Under this condition s^5(w^2 + w + 1) = s^2, so the coefficient of r cancels. The identity (w^2 + w + 1)(w + 1) = w^3 + 1 gives the reconstruction.")),
                    Paragraph(Text(
                    "This is a trace and norm reduction for the binary-subfield coefficient slice in the quaternary cyclic subspace-code search associated with Castello et al., arXiv:2501.03802v1, Section 9(2), https://arxiv.org/html/2501.03802v1#S9. It does not establish existence of the requested codes."))),
                DescribeRole.Theorem))));

    private static Formula Statement()
    {
        var k = X("K");
        var a = X("a");
        var s = X("s");
        var r = X("r");
        var w = X("w");
        var beta = X("beta");
        var fixedness = Eq(Rho(beta), beta);
        var criterion = Eq(Mul(Pow(s, 3), Add(Add(Pow(w, 2), w), D(1))), D(1));
        var reconstruction = Eq(beta, Mul(Pow(s, 5), Add(Add(Pow(w, 3), w), D(1))));
        var conclusion = Logic(Logic(fixedness, FormulaLogicOperator.Iff, criterion),
            FormulaLogicOperator.And, Logic(fixedness, FormulaLogicOperator.Implies, reconstruction));
        var body = Let("s", Add(a, Rho(a)),
            Let("r", new Formula.Fraction(a, s), Let("w", Mul(r, Rho(r)),
                Let("beta", Add(Pow(a, 5), Pow(Rho(a), 2)), conclusion))));
        return All("K", X("Type"), Seq(OpenBracket, Call("Field", k), CloseBracket, Sp,
            OpenBracket, Call("CharP", k, D(2)), CloseBracket, Sp,
            All("rho", Call("RingEquiv", k, k), Logic(Call("Involutive", X("rho")),
                FormulaLogicOperator.Implies, All("a", k,
                    Logic(new Formula.Relation(a, FormulaRelationOperator.NotEqual, Rho(a)),
                        FormulaLogicOperator.Implies, body))))));
    }

    private static Formula X(string name) => F.Id(name);
    private static Formula Call(string name, params Formula[] args) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. args]);
    private static Formula Rho(Formula x) => new Formula.Apply(X("rho"), [x]);
    private static Formula All(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), type, body);
    private static Formula Let(string name, Formula value, Formula body) =>
        Seq(Open, X("let"), Sp, X(name), Sp, Colon, F.Eq, Sp, value, Semi, Sp, body, Close);
    private static Formula Pow(Formula x, byte n) => new Formula.Power(x, D(n));
    private static Formula Eq(Formula x, Formula y) => new Formula.Relation(x, FormulaRelationOperator.Equal, y);
    private static Formula Add(Formula x, Formula y) => new Formula.Binary(x, FormulaBinaryOperator.Add, y);
    private static Formula Mul(Formula x, Formula y) => new Formula.Binary(x, FormulaBinaryOperator.Multiply, y);
    private static Formula Logic(Formula x, FormulaLogicOperator op, Formula y) => new Formula.Logic(x, op, y);
}
