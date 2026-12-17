using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Analysis.TraceClass;

internal sealed class LocalizedPowerDifferenceDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Trace-class membership and a trace-norm bound for right-localized differences of contraction powers.",
        H("Right-localized contraction powers"),
        Blocks(Describe.Lean(
            DescribeId.Create("localized-contraction-power-difference"),
            DeclarationHandle.Create("D5/S3/Quantum/Analysis/TraceClass/LocalizedPowerDifference.traceNorm_localized_power_difference_le"),
            H("Trace norm of the localized difference"),
            StatementSource.FromAuthor(Statement()),
            AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text("Let S and T be contractions on a complete complex Hilbert space and let W be any bounded endomorphism. Write A = (S − T)W, C_k = T^k W − W T^k and D_k = (S^k − T^k)W. If A and C_1 are trace class, every D_n is trace class. The estimate uses the operator norm for S − T and the trace norm for A, C_1 and D_n. Each trace norm in the statement uses the trace-class proof for its own operator.")),
                Paragraph(Text("The recurrences are C_{k+1} = T C_k + C_1 T^k and D_{k+1} = S D_k + A T^k + (S − T) C_k. Start with C_0 = D_0 = 0. The two-sided ideal estimate and the trace-norm triangle inequality give trace-class membership at each step. The commutator estimate grows by at most the trace norm of C_1 at each step. The difference estimate then grows by at most the trace norm of A plus k times the operator norm of S − T times the trace norm of C_1. Pascal's identity gives the binomial coefficient in the bound.")),
                Paragraph(Text("This repository derivation generalizes the finite-power step of the spatial pinching argument. In that step take T = S_0 and W = psi. The book's identity P psi = psi and left multiplication by the projection P give its compressed left-hand side. The source identities identify A with −C psi and supply the two trace-class premises. Using the operator-norm bound of two for S − S_0 turns twice the binomial coefficient into n(n − 1). The subsequent trace-norm series convergence and the full threshold proof use additional analytic arguments. See [the spatial pinching proof, equation (19)](https://github.com/the-omega-institute/trureturing-books/issues/9828#issuecomment-7607729896).")),
                Paragraph(Text("At n = 0 both sides vanish. At n = 1 the estimate is equality because D_1 = A and the binomial coefficient is zero. The following are hand calculations. On the complex plane let S swap the two coordinates, T = E_21 and W = E_11, where E_ij is the matrix unit from coordinate j to coordinate i. Then A = 0, C_1 = E_21, D_2 = E_11 and all of the trace norms of C_1 and D_2 and the operator norm of S − T are one. Thus the commutator term can be attained even when A vanishes. On the complex line take S = W = 1 and T = 1 − epsilon with 0 < epsilon < 1. For fixed n ≥ 1 the ratio of the trace norms of D_n and A is the sum of the first n powers of 1 − epsilon, starting at power zero. It tends to n as epsilon tends to zero."))),
            DescribeRole.Theorem))));

    private static Formula Statement()
    {
        Formula h = F.Id("H"), s = F.Id("S"), t = F.Id("T"), w = F.Id("W"), n = F.Id("n");
        Formula a = Mul(Sub(s, t), w);
        Formula c = Sub(Mul(t, w), Mul(w, t));
        Formula d = Mul(Sub(new Formula.Power(s, n), new Formula.Power(t, n)), w);
        Formula bound = new Formula.Binary(
            Mul(n, Call("traceNorm", a, F.Id("hA"))),
            FormulaBinaryOperator.Add,
            Mul(Mul(Call("choose", n, D(2)), new Formula.Norm(Sub(s, t))), Call("traceNorm", c, F.Id("hC"))));
        Formula dEstimate = new Formula.Bind(FormulaQuantifier.Exists, FormulaIdentifier.Create("hD"),
            Call("IsTraceClass", d), Le(Call("traceNorm", d, F.Id("hD")), bound));
        return new Formula.BindMany(FormulaQuantifier.ForAll,
            [
                new(FormulaIdentifier.Create("H"), F.Id("CompleteComplexHilbertSpace")),
                new(FormulaIdentifier.Create("S"), Call("BoundedComplexOperator", h)),
                new(FormulaIdentifier.Create("T"), Call("BoundedComplexOperator", h)),
                new(FormulaIdentifier.Create("W"), Call("BoundedComplexOperator", h)),
                new(FormulaIdentifier.Create("hS"), Le(new Formula.Norm(s), D(1))),
                new(FormulaIdentifier.Create("hT"), Le(new Formula.Norm(t), D(1))),
                new(FormulaIdentifier.Create("hA"), Call("IsTraceClass", a)),
                new(FormulaIdentifier.Create("hC"), Call("IsTraceClass", c)),
                new(FormulaIdentifier.Create("n"), F.Id("Nat"))
            ], dEstimate);
    }

    private static Formula Sub(Formula lhs, Formula rhs) => new Formula.Binary(lhs, FormulaBinaryOperator.Subtract, rhs);
    private static Formula Mul(Formula lhs, Formula rhs) => new Formula.Binary(lhs, FormulaBinaryOperator.Multiply, rhs);
    private static Formula Le(Formula lhs, Formula rhs) => new Formula.Relation(lhs, FormulaRelationOperator.LessThanOrEqual, rhs);
}
