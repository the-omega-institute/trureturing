using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Measurement.Instruments;

internal sealed class JointSectorFloorDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The supported inverse-root norm gives the largest ambient operator floor of a positive probe.",
        H("Sharp ambient floor of a supported probe"),
        Blocks(Describe.Lean(
            DescribeId.Create("greatest-supported-floor"),
            DeclarationHandle.Create(
                "D5/S3/Quantum/Measurement/Instruments/JointSectorFloor.greatest_supported_floor"),
            H("Largest supported floor"),
            StatementSource.FromAuthor(Statement()),
            AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text(
                    "Let X and P be positive semidefinite matrices on the same finite complex " +
                    "matrix space, with P nonzero. Let S project onto the support of X and assume " +
                    "SP = PS = P. Write W for the spectral inverse square root of X, extended " +
                    "by zero on its kernel. The norm is the operator norm and the inequality " +
                    "uses Loewner order.")),
                Paragraph(Text(
                    "Congruence by W sends X to S. Conversely, congruence by the positive " +
                    "square root of X recovers P from WPW and sends the identity to X. " +
                    "For a nonnegative candidate floor, the resulting inequality against the " +
                    "identity is equivalent to a bound on the norm of the positive matrix WPW. " +
                    "The support assumption and P nonzero ensure that this norm is positive.")),
                Paragraph(Text(
                    "In detector calibration, X is the full unnormalized accepted input and P " +
                    "can be a sector projection. This gives an ambient floor even when X couples " +
                    "the sector to its complement."))),
            DescribeRole.Theorem))));

    private static Formula Statement()
    {
        var x = F.Id("X");
        var p = F.Id("P");
        var w = F.Id("W");
        var lambda = LambdaLower;
        var floors = Seq(OpenBrace, lambda, Sp, InMacro, Sp, Mathbb, Grp(F.Id("R")),
            Sp, Bar, Sp, D(0), Sp, Leq, Sp, lambda, Sp, Land, Sp, lambda, Sp, p, Sp, Leq, Sp, x, CloseBrace);
        var norm = Seq(Vert, Sp, w, Sp, p, Sp, w, Vert);
        return Disp(Seq(Operatorname, Grp(F.Id("max")), Sp, floors, Sp, Eq, Sp,
            Frac, Grp(D(1)), Grp(norm)));
    }
}
