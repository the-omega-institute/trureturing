using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Dynamics.PathUniformMixing;

internal sealed class PowerTwoPhaseLawDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/Dynamics/PathUniformMixing/PowerTwoPhaseLaw.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Cyclic Fourier orthogonality realizes the stretched path difference moments with positive weights.",
        H("Finite cyclic phase laws for power-of-two paths"),
        Blocks(
            Describe.Lean(DescribeId.Create("phase-sample-angle"),
                DeclarationHandle.Create(Prefix + "sampleAngle"),
                H("Sample angle"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("For a residue x modulo m, use the angle 2π times its canonical natural representative divided by m."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("phase-ramp-coefficient"),
                DeclarationHandle.Create(Prefix + "coefficient"),
                H("Phase ramp coefficient"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("For a zero-based mode index r, the integer slope is floor(q/2) − (r+1)."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("phase-ramp-sample"),
                DeclarationHandle.Create(Prefix + "phase"),
                H("Sampled phase ramp"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Multiply the integer ramp coefficient by the cyclic sample angle."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("phase-sample-weight"),
                DeclarationHandle.Create(Prefix + "weight"),
                H("Cyclic Fourier weights"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("With m positive, assign each residue x the weight [1 − 2c times the sum of cos(2jξ) over 1 ≤ j ≤ g] divided by m, where ξ is the angle of x."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("power-two-phase-law"),
                DeclarationHandle.Create(Prefix + "power_two_phase_law"),
                H("Stretched cosine moments at cyclic samples"),
                StatementSource.FromAuthor(Disp(PhaseLaw())),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Take q = 2^a with a ≥ 2, N = q−1, g = (N−1)/2 and cyclic sample size m > 2(N−1). The stretch λ lies strictly between one and N/(N−1). The weight is the cyclic Fourier weight with c = λ/N. The symbol θₓ(r) denotes phase(q, x, r) and the bar on a complex exponential denotes complex conjugation. The indices r and s are zero-based. A mode with index r has one-based label r+1, and its reflection has index N−1−r. The target T_N is one on the diagonal, minus 1/N for distinct indices of the same parity, and zero for opposite parities.")),
                    Paragraph(Text("The density is Kang’s equation (S10). The bound cos ≤ 1 makes the density at least 1 − 2gλ/N > 0, with equality at the zero sample. Uniform averaging on the cyclic roots kills every nontrivial character. The required frequencies are the integer mode difference d and the shifts d ± 2j for 1 ≤ j ≤ g. Each has absolute value at most 2(N−1) < m, so its residue modulo m is zero exactly when the integer frequency is zero. The unshifted frequency contributes at d = 0. A nonzero even d gives exactly one zero shifted frequency, and an odd d gives none. The zero gap has moment one, a nonzero even gap has moment −λ/N, and an odd gap has moment zero. [Kang, Arithmetic of Bohr Frequencies Governs Uniform Mixing, arXiv:2609.14463v1](https://arxiv.org/html/2609.14463v1#Thmtheorem22)")),
                    Paragraph(Text("Kang’s ramp gives phase differences with slope s−r. The identities for phase sums and differences give the cosine and sine product moments in S23. The difference readout here is their sum, by the cosine subtraction identity. In S24, Kang mixes the stretched moments with Haar means, uses density and relative interior to attain the target on the time orbit, and bounds the finite support by Carathéodory’s theorem. [Kang, Proposition S23](https://arxiv.org/html/2609.14463v1#Thmtheorem23) · [Kang, Theorem S24](https://arxiv.org/html/2609.14463v1#Thmtheorem24)"))),
                DescribeRole.Theorem))));

    private static Formula PhaseLaw()
    {
        Formula a = F.Id("a"), m = F.Id("m"), q = F.Id("q"), n = F.Id("N");
        Formula x = F.Id("x"), r = F.Id("r"), s = F.Id("s"), w = F.Id("w");
        Formula naturals = Seq(Mathbb, Grp(F.Id("N"))), reals = Seq(Mathbb, Grp(F.Id("R")));
        Formula residues = Call("ZMod", m), modes = Call("Fin", n);
        Formula nMinusOne = Subtract(n, D(1));
        Formula atR = PhaseAt(x, r), atS = PhaseAt(x, s), atReflected = PhaseAt(x, Call("rev", r));
        Formula weight = Call("w", x);
        Formula sum = new Formula.Subscript(Sum, Seq(x, Sp, InMacro, Sp, residues));
        Formula sampleWeight = Call("weight", new Formula.Floor(new Formula.Fraction(nMinusOne, D(2))),
            new Formula.Fraction(LambdaLower, n), x);
        Formula target = new Formula.Apply(new Formula.Subscript(F.Id("T"), n), [r, s]);
        Formula moment = Call("cos", Subtract(atR, atS));
        Formula expected = Seq(Begin, Grp(F.Id("cases")),
            D(1), Amp, r, Sp, Eq, Sp, s, RowBreak,
            LambdaLower, Sp, target, Amp, r, Sp, Neq, Sp, s,
            End, Grp(F.Id("cases")));

        return new Formula.Aligned([
            Seq(a, Comma, Sp, m, Sp, InMacro, Sp, naturals, Comma, Quad, Sp,
                LambdaLower, Sp, InMacro, Sp, reals, Comma, Quad, Sp,
                q, Sp, Eq, Sp, new Formula.Power(D(2), a), Comma, Quad, Sp, n, Sp, Eq, Sp, Subtract(q, D(1))),
            Seq(D(2), Sp, Leq, Sp, a, Sp, Land, Sp, D(0), Sp, Lt, Sp, m, Sp, Land, Sp,
                D(2), Open, nMinusOne, Close, Sp, Lt, Sp, m, Sp, Land, Sp,
                D(1), Sp, Lt, Sp, LambdaLower, Sp, Lt, Sp, new Formula.Fraction(n, nMinusOne)),
            Seq(weight, Sp, Eq, Sp, sampleWeight, Quad, Sp,
                Open, x, Sp, InMacro, Sp, residues, Close),
            Seq(Longrightarrow, Sp, Open, Forall, Sp, x, Sp, InMacro, Sp, residues, Comma, Sp,
                weight, Sp, Gt, Sp, D(0), Close, Sp, Land, Sp, sum, Sp, weight, Sp, Eq, Sp, D(1)),
            Seq(Quad, Sp, Land, Sp, Open, Forall, Sp, x, Sp, InMacro, Sp, residues, Comma, Sp,
                r, Sp, InMacro, Sp, modes, Comma, Sp,
                Call("val", r), Sp, Plus, Sp, D(1), Sp, Eq, Sp, new Formula.Fraction(q, D(2)),
                Sp, Implies, Sp, atR, Sp, Eq, Sp, D(0), Close),
            Seq(Quad, Sp, Land, Sp, Open, Forall, Sp, x, Sp, InMacro, Sp, residues, Comma, Sp,
                r, Sp, InMacro, Sp, modes, Comma, Sp,
                atReflected, Sp, Eq, Sp, Minus, atR, Close),
            Seq(Quad, Sp, Land, Sp, Open, Forall, Sp, x, Sp, InMacro, Sp, residues, Comma, Sp,
                r, Sp, InMacro, Sp, modes, Comma, Sp,
                PhaseExp(atReflected), Sp, Eq, Sp, Overline, Grp(PhaseExp(atR)), Close),
            Seq(Quad, Sp, Land, Sp, Open, Forall, Sp, r, Comma, Sp, s, Sp, InMacro, Sp, modes, Comma, Sp,
                sum, Sp, weight, Sp, moment, Sp, Eq, Sp, expected, Close)]);
    }

    private static Formula PhaseAt(Formula residue, Formula mode) =>
        new Formula.Apply(new Formula.Subscript(Theta, residue), [mode]);

    private static Formula PhaseExp(Formula phase) => Seq(Exp, Open, F.Id("i"), Sp, phase, Close);
}
