using static StrataLint.Scribe.DefinitionDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Recovery.DefectMoments;

internal sealed class PetzPhysicalHelstromDensityDocument : IScribeDocumentDefinition
{
    private const string Prefix =
        "D5/S3/Quantum/Recovery/DefectMoments/PetzPhysicalHelstromDensity.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The physical testing gap gives a density for entropy loss with a sharp dimension-free lower-tail coefficient.",
        H("Physical Helstrom density of entropy loss"),
        Blocks(
            Paragraph(Text("Let T act complex-linearly between finite complex matrix algebras. Let ρ and σ be the input pair, with Q = T(ρ) and P = T(σ). Write Pos(T) for positivity, TP(T) for trace preservation, and Herm(X) for Hermiticity. Inequalities on matrices use the positive semidefinite order, with strict positivity denoting positive definiteness.")),
            Entry("petz-physical-gap", "helstromGap", "The physical testing gap",
                F.Disp(F.Seq(Gap, F.Eq, new Formula.Fraction(
                    F.Seq(TraceNorm(Input), F.Minus, TraceNorm(Output)), F.D(2)))),
                "The norm is the full trace norm. For trace-one positive semidefinite states and a positive trace-preserving map, take a prior 0 < p < 1 on the source. The threshold is (1 − p)/p, and the increase in optimal binary error probability is p times this gap.",
                DescribeRole.Definition),
            Entry("petz-physical-density", "helstromGapDensity", "Density in the threshold variable",
                F.Disp(F.Seq(Density, F.Eq, new Formula.Fraction(Gap, Threshold))),
                "At positive thresholds the density is the gap divided by the threshold.",
                DescribeRole.Definition),
            Entry("petz-physical-profile-cancellation", "helstromGap_eq_forwardProfile_sub", "Equal trace corrections",
                Rows(
                    F.Seq(Predicate("TP"), F.Land, F.Sp, Herm(F.Rho), F.Land, F.Sp,
                        Herm(F.SigmaLower), F.Land, F.Sp, Herm(Q), F.Land, F.Sp, Herm(P),
                        F.Rightarrow, F.Sp),
                    F.Seq(Gap, F.Eq, Trace(Part(Input)), F.Minus, Trace(Part(Output)))),
                "For any real threshold the two Hermitian pencils have the same trace. Half the trace norm plus half the trace is the positive-part trace, so the trace terms cancel."),
            Entry("petz-physical-pointwise-bound", "helstromGapDensity_bounds", "Pointwise trace-mass bounds",
                Rows(
                    F.Seq(PositiveTracePreserving, F.Land, F.Sp, PositivePair, F.Land, F.Sp,
                        Zero, F.Lt, Threshold, F.Rightarrow, F.Sp),
                    F.Seq(Zero, F.Le, F.Sp, Density, F.Land, F.Sp, Density, F.Le, F.Sp,
                        F.Min, F.Sp, Par(new Formula.Fraction(Trace(F.Rho), Threshold),
                            F.Comma, Trace(F.SigmaLower)))),
                "Positive trace-preserving maps contract the trace norm on Hermitian matrices. The triangle inequality bounds the input norm by the sum of the source mass and the threshold times the reference mass. Both signs of the output trace lower-bound its norm. Dividing gives the minimum of the two bounds. For trace-one states the density is at most one."),
            Entry("petz-physical-entropy-loss", "relativeEntropyLoss_eq_integral_helstromGapDensity", "Entropy loss is the total mass",
                Rows(
                    F.Seq(FaithfulReferences, F.Rightarrow, F.Sp),
                    F.Seq(DensityFunction, F.InMacro, F.Sp, new Formula.Power(F.Id("L"), One),
                        Par(PositiveHalfLine), F.Land, F.Sp),
                    F.Seq(Entropy(F.Rho, F.SigmaLower), F.Minus, Entropy(Q, P), F.Eq, Integral(PositiveHalfLine))),
                "D denotes the real trace of A(log A − log B), with the zero eigenvalues of A contributing zero. The two references are positive definite. The source and its image may be singular, and their traces need not be one. In Frenkel's forward-profile formula, subtract the input and output integrals on each side of u = 1. Equal pencil traces cancel the correction on (0,1) and the boundary trace term. The two integrable differences join on the positive half-line."),
            Entry("petz-physical-lower-tail", "integral_helstromGapDensity_Ioc_le", "Dimension-free lower-tail mass",
                Rows(
                    F.Seq(PositiveTracePreserving, F.Land, F.Sp, PositivePair, F.Land, F.Sp,
                        Zero, F.Le, F.Sp, F.DeltaLower, F.Rightarrow, F.Sp),
                    F.Seq(DensityFunction, F.InMacro, F.Sp, new Formula.Power(F.Id("L"), One),
                        Par(LowerInterval), F.Land, F.Sp),
                    F.Seq(Integral(LowerInterval), F.Le, F.Sp, F.DeltaLower, Trace(F.SigmaLower))),
                "The two trace norms are continuous along the pencils. The density is measurable and bounded by the reference mass on the cutoff interval, which gives integrability and the bound. For a trace-one reference the bound is δ, including for singular references."),
            Entry("petz-physical-sharp-example", "helstromGap_sharp_example", "A two-state family approaches the coefficient one",
                Rows(
                    F.Seq(Zero, F.Lt, F.Varepsilon, F.Lt, One, F.Rightarrow, F.Sp,
                        F.Exists, F.Sp, Channel, F.Colon, Mat(F.D(2)), F.To, F.Sp, Mat(One),
                        F.Comma, F.Rho, F.Comma, F.SigmaLower, F.InMacro, F.Sp, Mat(F.D(2)), F.Comma),
                    F.Seq(FaithfulReferences, F.Land, F.Sp, TraceOne, F.Land, F.Sp),
                    F.Seq(IntervalForall(Threshold), Gap, F.Eq, Par(One, F.Minus, F.Varepsilon),
                        Threshold, F.Close, F.Land, F.Sp),
                    F.Seq(IntervalForall(F.DeltaLower), Integral(LowerInterval), F.Eq,
                        Par(One, F.Minus, F.Varepsilon), F.DeltaLower, F.Close)),
                "Take ρ = diag(0,1), σ = diag(1 − ε, ε), and let T send a two-by-two matrix to its trace as a one-by-one matrix. The input pencil has orthogonal positive and negative diagonal parts, while the output pencil is nonnegative on [0,1]. The gap is (1 − ε)u there. For each fixed 0 < δ ≤ 1 its lower-tail mass tends to δ as ε decreases to zero."),
            Paragraph(Text("For partial trace, this density supplies the physical side of the cutoff comparison with the inverse spectral moment in "),
                Ref("D5/S3/Quantum/Recovery/DefectMoments/PetzDefectMomentCertificate.cutoff_tail_le_of_forward_skew"),
                Text(". Transferring bounds between the two requires identifying the physical measure with the inverse-weighted spectral measure of the conditional pencil. That identification and compression to singular reference supports remain open here.")))));

    private static DocumentBlock Entry(string id, string name, string title, Formula formula, string prose,
        DescribeRole role = DescribeRole.Theorem) => Describe.Lean(
        DescribeId.Create(id),
        DeclarationHandle.Create(Prefix + name), H(title), StatementSource.FromAuthor(formula),
        AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(prose))), role);

    private static readonly Formula Zero = F.D(0), One = F.D(1), Channel = F.Id("T"),
        Threshold = F.Id("u"), Q = F.Id("Q"), P = F.Id("P"), DensityFunction = F.Id("g");
    private static Formula Par(params Formula[] parts) => F.Seq(F.Open, F.Seq(parts), F.Close);
    private static Formula Op(string name) => F.Seq(F.Operatorname, F.Grp(F.Id(name)));
    private static Formula Predicate(string name) => F.Seq(Op(name), Par(Channel));
    private static Formula Herm(Formula x) => F.Seq(Op("Herm"), Par(x));
    private static Formula Trace(Formula x) => F.Seq(Op("Tr"), Par(x));
    private static Formula TraceNorm(Formula x) =>
        F.Seq(F.Vert, F.Sp, x, new Formula.Subscript(F.Vert, One));
    private static Formula Part(Formula x) => new Formula.Subscript(Par(x), F.Plus);
    private static Formula Mat(Formula dimension) => F.Seq(
        new Formula.Subscript(F.Id("M"), dimension), Par(F.Mathbb, F.Grp(F.Id("C"))));
    private static Formula Entropy(Formula x, Formula y) => F.Seq(F.Id("D"), Par(x, F.Comma, y));
    private static Formula Gap => F.Seq(F.Id("H"), Par(Threshold));
    private static Formula Density => F.Seq(DensityFunction, Par(Threshold));
    private static Formula Input => F.Seq(F.Rho, F.Minus, Threshold, F.SigmaLower);
    private static Formula Output => F.Seq(Q, F.Minus, Threshold, P);
    private static Formula PositiveHalfLine => Par(Zero, F.Comma, F.Infty);
    private static Formula LowerInterval => F.Seq(F.Open, Zero, F.Comma, F.DeltaLower, F.CloseBracket);
    private static Formula PositiveTracePreserving =>
        F.Seq(Predicate("Pos"), F.Land, F.Sp, Predicate("TP"));
    private static Formula TraceOne =>
        F.Seq(Trace(F.Rho), F.Eq, One, F.Land, F.Sp, Trace(F.SigmaLower), F.Eq, One);
    private static Formula PositivePair =>
        F.Seq(F.Rho, F.Ge, F.Sp, Zero, F.Land, F.Sp, F.SigmaLower, F.Ge, F.Sp, Zero);
    private static Formula FaithfulReferences =>
        F.Seq(PositiveTracePreserving, F.Land, F.Sp, F.Rho, F.Ge, F.Sp, Zero, F.Land, F.Sp,
            F.SigmaLower, F.Gt, Zero, F.Land, F.Sp, P, F.Gt, Zero);

    private static Formula Integral(Formula domain) => F.Seq(new Formula.Subscript(F.Int, domain),
        F.Sp, Density, F.Thin, F.Mathrm, F.Grp(F.Id("d")), Threshold);

    private static Formula IntervalForall(Formula variable) =>
        F.Seq(F.Open, F.Forall, F.Sp, variable, F.InMacro, F.Sp, F.OpenBracket, Zero,
            F.Comma, One, F.CloseBracket, F.Comma, F.Sp);

    private static Formula Rows(params Formula[] rows)
    {
        var parts = new System.Collections.Generic.List<Formula> { F.Begin, F.Grp(F.Id("aligned")) };
        for (int i = 0; i < rows.Length; i++)
        {
            if (i > 0) parts.Add(F.RowBreak);
            parts.Add(F.Amp);
            parts.Add(rows[i]);
        }
        parts.Add(F.End);
        parts.Add(F.Grp(F.Id("aligned")));
        return F.Disp(F.Seq(parts.ToArray()));
    }
}
