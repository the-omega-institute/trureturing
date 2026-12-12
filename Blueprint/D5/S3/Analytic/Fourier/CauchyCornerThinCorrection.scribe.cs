using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.Fourier;

internal sealed class CauchyCornerThinCorrectionDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact full trace norm for the two output rows of the thin Cauchy approximation.",
        H("Trace norm of the two-row approximation"),
        Blocks(Describe.Lean(
            DescribeId.Create("cauchy-corner-two-row-trace-norm"),
            DeclarationHandle.Create(
                "D5/S3/Analytic/Fourier/CauchyCornerThinCorrection.traceNorm_sq_two_rows"),
            H("Squared full trace norm"),
            StatementSource.FromAuthor(Statement()),
            AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text(
                    "Let H be a complete complex Hilbert space. The two output vectors u are "
                    + "orthonormal and the two input vectors v are arbitrary. Write F for the sum "
                    + "of the rank-one maps x ↦ uⱼ⟨vⱼ,x⟩, and G for their input Gram matrix "
                    + "with entries ⟨vᵢ,vⱼ⟩.")),
                Paragraph(Text(
                    "The output isometry transports the positive square root of G to the "
                    + "absolute value of the adjoint of F. The full trace norm of F is the "
                    + "trace of that square root. The positive semidefinite matrix identity "
                    + "holds when the determinant is zero, including for zero input vectors. "
                    + "[Thin-side expansion](https://github.com/the-omega-institute/"
                    + "trureturing-books/issues/10057#issuecomment-7642171826)."))),
            DescribeRole.Theorem))));

    private static Formula Statement()
    {
        var op = F.Id("F");
        var gram = F.Id("G");
        var fullNorm = Seq(new Formula.Norm(op), Underscore, Grp(D(1)));
        var trace = Seq(Operatorname, Grp(F.Id("tr")), Open, gram, Close);
        var determinant = Seq(Operatorname, Grp(F.Id("det")), Open, gram, Close);
        return Disp(Seq(new Formula.Power(fullNorm, D(2)), Eq, RealPart(trace),
            Plus, D(2), Seq(Sqrt, Grp(RealPart(determinant)))));
    }

    private static Formula RealPart(Formula value) =>
        Seq(Operatorname, Grp(F.Id("Re")), Open, value, Close);
}
