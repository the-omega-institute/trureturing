using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates;

// Source candidate only. Emit, rendered fidelity and compiler checks have not run.
internal sealed class ConsumerDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A finite exact Pauli certificate feeds a fourth-moment bound and a strict nuclear norm gap for every complex four-qubit operator of degree at most two.",
        H("A fourth-moment bound for complex degree-two Pauli operators"),
        Blocks(
            Paragraph(Text("Use the actual I, X, Y, Z tensor matrices on four qubits, with Y[0,1]=-i and Y[1,0]=i. RegisterMatrix 4 is the full complex 16 by 16 matrix space. HasDegree 2 allows every complex coefficient on the 67 Pauli words of weight at most two, including identity. There is no Hermitian, positive, normal or trace-zero premise. Write S(B)=Re Tr(B†B) and T(B)=Re Tr((B†B)^2). The norm in the second matrix theorem is the Euclidean operator norm; traceNorm is the sum of singular values.")),
            Describe.Lean(DescribeId.Create("pauli-degree-two-literal-kernel-obligations"),
                DeclarationHandle.Create(Prefix + "literal_kernel_obligations"),
                H("The actual block and residual checks"),
                StatementSource.FromAuthor(Disp(new Formula.NamedConstant(
                    FormulaIdentifier.Create("LiteralKernelObligations")))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("LiteralKernelObligations is the conjunction checkBlockMaps directData=true and checkRepresentatives directData literalH literalK=true. The first conjunct retains every holomorphic and mixed map, sign, location, row and coverage condition. The second retains the exact scaling, entries, symmetry and row domination for all ten actual residual representatives. The consumer assembles these two exact predicates from their certificate declarations."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("pauli-degree-two-finite-certificate"),
                DeclarationHandle.Create(Prefix + "finite_certificate"),
                H("The complete finite certificate"),
                StatementSource.FromAuthor(Disp(new Formula.NamedConstant(
                    FormulaIdentifier.Create("FiniteCertificate")))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("FiniteCertificate is the existing DegreeTwoMomentConclusion structure on actualData=directData and integerData=integerGrams. Its four fields are integer/rational Gram compatibility, all supported integer rows, all exact pair coverage, and LiteralKernelObligations. The row and coverage folds retain all 67 first coordinates and all 2278 sorted pairs. These fields are finite acceptance inputs, not assumptions of the matrix conclusions below."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("pauli-degree-two-quantitative"),
                DeclarationHandle.Create(Prefix + "degree_two_quantitative"),
                H("The complex matrix moment bound"),
                StatementSource.FromAuthor(Disp(Quantitative())),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The proof path uses supported_coefficients_checked on the actual 67-coordinate coefficient carrier and the Gram lower bound supplied by the complete block and residual checks. NativeDegreeTwoEnumeration covers every actual Pauli word of degree at most two and transfers the complex coefficient inequality to an arbitrary RegisterMatrix 4. The conclusion retains the exact constants 3200 and 1599; no numerical approximation or Hermitian specialization occurs."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("pauli-degree-two-nuclear-gap"),
                DeclarationHandle.Create(Prefix + "degree_two_nuclear_gap"),
                H("The strict nuclear and operator norm gap"),
                StatementSource.FromAuthor(Disp(NuclearGap())),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The same finite certificate feeds DegreeTwoMomentConclusion.nuclear_gap_of_finite_certificate. The singular-value concentration argument converts the fourth-moment inequality into 2 times the operator norm being strictly below the trace norm. Nonzeroness is required only for this strict conclusion. This declaration has no extra spectral-vector or finite-check premise."))),
                DescribeRole.Theorem),
            Paragraph(Text("These are the four-qubit degree-two matrix conclusions. The original universal assertion that every globally UDP raw-Pauli set is UDA remains unresolved here. A tomography measurement application requires its own exact measurement/kernel identification; it is not a further theorem of this consumer.")))));

    private static Formula V(string s) => F.Id(s);
    private static Formula Call(string s, params Formula[] xs) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(s), [..xs]);
    private static Formula Register() => Call("RegisterMatrix", D(4));
    private static Formula Degree() => Call("HasDegree", D(2), V("B"));
    private static Formula Quantitative() => All("B", Register(),
        Imp(Degree(), Le(Mul(D(3,2,0,0), Call("T", V("B"))),
            Mul(D(1,5,9,9), new Formula.Power(Call("S", V("B")), D(2))))));
    private static Formula NuclearGap() => All("B", Register(),
        Imp(Degree(), Imp(new Formula.Not(Eq(V("B"), D(0))),
            Lt(Mul(D(2), Call("operatorNorm", V("B"))), Call("traceNorm", V("B"))))));
    private static Formula P(Formula x) => Seq(Open, x, Close);
    private static Formula All(string s, Formula t, Formula x) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(s), t, x);
    private static Formula Imp(Formula x, Formula y) =>
        new Formula.Logic(P(x), FormulaLogicOperator.Implies, P(y));
    private static Formula Eq(Formula x, Formula y) =>
        new Formula.Relation(x, FormulaRelationOperator.Equal, y);
    private static Formula Le(Formula x, Formula y) =>
        new Formula.Relation(x, FormulaRelationOperator.LessThanOrEqual, y);
    private static Formula Lt(Formula x, Formula y) =>
        new Formula.Relation(x, FormulaRelationOperator.LessThan, y);
    private static Formula Mul(Formula x, Formula y) =>
        new Formula.Binary(x, FormulaBinaryOperator.Multiply, y);
}
