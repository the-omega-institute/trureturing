using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.Divisors;

internal sealed class HymanDivisorSumAnalyticContinuationDocument : IScribeDocumentDefinition
{
    private const string Owner =
        "D5/S3/Arith/Divisors/HymanDivisorSumAnalyticContinuation.fixed_mode_analytic_continuation";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Factorization/hyman2026leadingdigits");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Analytic continuation of the fixed-mode divisor-sum formula.",
        H("Divisor-sum Fourier coefficients at complex exponents"),
        Blocks(Describe.Lean(
            DescribeId.Create("hyman-divisor-sum-analytic-continuation"),
            DeclarationHandle.Create(Owner),
            H("Continuation to the open right half-plane"),
            StatementSource.FromAuthor(TheoremFormula()),
            AssessedProvenance.FromRepo(Source),
            Blocks(
                Paragraph(Text("The domain H is the open right half-plane in the complex exponent k. The real-axis coefficient R is the prime Euler product of Equation (9) for the normalized divisor sum, at frequency tau, divided by the factor in Equation (7). The continued coefficient A replaces the logarithm of each prime-power geometric sum by the difference of the two logarithms in its quotient form.")),
                Paragraph(Text("The normalized local factors differ from one by a summable sequence uniformly on each smaller right half-plane. The product defines the coefficient on H, and multiplication by the exponential phase gives the finite-N main term M."))),
            DescribeRole.Theorem,
            new OpenProblemResolutionClaim(
                ProblemSlugRef.Create("hyman-2026-divisor-sum-analytic-continuation"),
                ResolutionKind.Proved)))));

    private static Formula TheoremFormula()
    {
        var frequency = Tau;
        var size = F.Id("N");
        var exponent = F.Id("k");
        var domain = F.Id("H");
        var coefficient = new Formula.Subscript(F.Id("A"), frequency);
        var mainTerm = new Formula.Subscript(F.Id("M"), Seq(frequency, Comma, size));
        var realCoefficient = new Formula.Subscript(F.Id("R"), frequency);
        var real = Seq(Mathbb, Grp(F.Id("R")));
        var natural = Seq(Mathbb, Grp(F.Id("N")));
        var phase = Apply(Exp, Seq(F.Id("i"), Sp, frequency, Sp, exponent, Sp, Log, Sp, size));
        var coefficientAgreement = Equal(Apply(coefficient, exponent), Apply(realCoefficient, exponent));
        var mainTermAgreement = Equal(Apply(mainTerm, exponent),
            Multiply(phase, Apply(realCoefficient, exponent)));
        var realAgreement = Seq(Forall, Sp, exponent, Sp, InMacro, Sp, real, Comma, Sp,
            exponent, Sp, Gt, Sp, D(0), Sp, Rightarrow, Sp,
            Open, coefficientAgreement, Sp, Land, Sp, mainTermAgreement, Close);
        return Disp(Seq(Forall, Sp, frequency, Sp, InMacro, Sp, real, Comma, Sp,
            Forall, Sp, size, Sp, InMacro, Sp, natural, Comma, Sp,
            size, Sp, Gt, Sp, D(0), Sp, Rightarrow, Sp,
            Holomorphic(coefficient, domain), Sp, Land, Sp, Holomorphic(mainTerm, domain),
            Sp, Land, Sp, Open, realAgreement, Close));
    }

    private static Formula Apply(Formula function, Formula argument) =>
        new Formula.Apply(function, [argument]);

    private static Formula Holomorphic(Formula function, Formula domain) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id("HolomorphicOn"))), [function, domain]);
}
