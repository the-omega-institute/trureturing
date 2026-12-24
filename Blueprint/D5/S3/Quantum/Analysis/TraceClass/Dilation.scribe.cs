using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Analysis.TraceClass;

internal sealed class DilationDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The trace norm of the self-adjoint dilation counts both absolute-value blocks.",
        H("Trace norm of the self-adjoint dilation"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("trace-class-adjoint-norm"),
                DeclarationHandle.Create("D5/S3/Quantum/Analysis/TraceClass/Dilation.traceClassAdjoint_norm"),
                H("Taking the trace-class adjoint preserves the norm"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The trace-class adjoint is a continuous real-linear map. "
                    + "Its norm formula applies the trace-norm equality for bounded operators. "
                    + "The Cauchy phase-field proof applies this map inside the alias series and the "
                    + "cell-symbol phase pair uses its pointwise action."))),
                DescribeRole.Theorem),
            Describe.Lean(
            DescribeId.Create("trace-class-dilation"),
            DeclarationHandle.Create("D5/S3/Quantum/Analysis/TraceClass/Dilation.traceClass_dilation"),
            H("Trace-class membership and exact doubling"),
            StatementSource.FromAuthor(Statement()),
            AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text(
                    "The space H is any complete complex Hilbert space, including the zero space. "
                    + "The existing dilation acts on the Hilbert sum of two copies of H. "
                    + "It sends (x, y) to (Y* y, Y x) for every trace-class bounded operator Y.")),
                Paragraph(Text(
                    "The polar factorization writes the adjoint as the absolute value of Y "
                    + "times the adjoint of a contraction. The trace-ideal bound gives one "
                    + "inequality for the adjoint norm. Applying it to the adjoint gives equality. "
                    + "The absolute value of the dilation has the absolute values of Y and Y* "
                    + "on its diagonal. The two copies of a Hilbert basis give a summable family "
                    + "whose sum is the sum of the two equal trace norms.")),
                Paragraph(Text(
                    "In the half-cell coordinates of the large-spacing Cauchy-window proof, "
                    + "take Y to be the Hankel compression H_R multiplied by the unit scalar "
                    + "exp(iθ). Its adjoint is the upper-right corner. The existing traceNorm_smul "
                    + "identity removes the unit phase from the norm, and this theorem counts "
                    + "both blocks to give twice the trace norm of H_R. "
                    + "[Books #9889, Section 3](https://github.com/the-omega-institute/"
                    + "trureturing-books/issues/9889#issuecomment-7615546344). "
                    + "Source SHA-256: 28acd5e23084e5dbf0c19c8d515e5e2cdcb88d7bc64a10f0674073d0f7673c7f.")),
                Paragraph(Text(
                    "Bandeira, Boedihardjo, and van Handel derive the spectral set symmetry "
                    + "for the same dilation with the corners interchanged. The trace-norm "
                    + "calculation here uses the summable diagonals to count multiplicities. "
                    + "[Matrix concentration inequalities and free probability, Lemma 4.9 "
                    + "and Eq. (4.3)](https://web.math.princeton.edu/~rvan/mconcfree-230228.pdf#page=28)."))),
            DescribeRole.Theorem))));

    private static Formula Call(string name, Formula x) =>
        Seq(Operatorname, Grp(F.Id(name)), Open, x, Close);

    private static Formula TraceNorm(Formula x) => Seq(new Formula.Norm(x), Underscore, Grp(D(1)));

    private static Formula Statement()
    {
        Formula h = F.Id("H"), y = F.Id("Y");
        Formula dilation = Call("dilation", y);
        Formula membershipAndNorm = new Formula.Bind(FormulaQuantifier.Exists,
            FormulaIdentifier.Create("hD"), Call("IsTraceClass", dilation),
            Seq(TraceNorm(dilation), Sp, Eq, Sp, D(2), Sp, TraceNorm(y)));
        return Disp(Seq(
            Forall, Sp, h, Colon, Sp, Operatorname, Grp(F.Id("CompleteComplexHilbertSpace")), Comma, Sp,
            Forall, Sp, y, Colon, Sp, Call("BoundedComplexOperator", h), Comma, Sp,
            Call("IsTraceClass", y), Sp, Rightarrow, Sp,
            membershipAndNorm, Dot));
    }
}
