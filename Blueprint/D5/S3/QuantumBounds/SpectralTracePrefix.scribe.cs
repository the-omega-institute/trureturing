using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.QuantumBounds;

internal sealed class SpectralTracePrefixDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/QuantumBounds/SpectralTracePrefix";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A sharp spectral trace inequality bounds the product along a finite feedback prefix.",
        H("Spectral Trace Deficit and Feedback Prefix"),
        Blocks(
            Paragraph(Text(
                "For a normalized spectrum, a sum of squares bounds the ratio of the trace "
                    + "to the trace of the square. Along a finite sequence of matrices, this ratio "
                    + "controls each interior factor in the product of inverse losses.")),
            Describe.Lean(
                DescribeId.Create("matrix-deficit"),
                DeclarationHandle.Create(Module + ".matrix_deficit"),
                H("The trace deficit is a sum of squares"),
                StatementSource.FromAuthor(DeficitFormula()),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let A be a real Hermitian matrix on a finite index set of size d, and "
                            + "choose an eigenvalue index r with λᵣ = 1. The trace and the trace of "
                            + "the matrix square are the sums of the eigenvalues and their squares, "
                            + "respectively, with multiplicity.")),
                    Paragraph(Text(
                        "For each eigenvalue other than the selected entry, completing the square "
                            + "in Mλᵢ² − λᵢ fixes q = 1/(2M) and adds 1/(4M) to that summand. "
                            + "The selected entry contributes M − 1 to the deficit. Matching it "
                            + "to the d − 1 added constants gives 4M(M − 1) = d − 1, whose positive "
                            + "root is M = (1 + √d)/2. This gives the exact identity.")),
                    Paragraph(Text(
                        "Since M is positive, the deficit is nonnegative and vanishes exactly "
                            + "when every eigenvalue at an index other than r equals q. The spectrum "
                            + "with the selected entry 1 and all other entries q attains the ratio "
                            + "M, so the constant is sharp even for spectra in [0, 1]."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("matrix-prefix"),
                DeclarationHandle.Create(Module + ".matrix_prefix"),
                H("The finite prefix product telescopes"),
                StatementSource.FromAuthor(PrefixFormula()),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Fix a prefix of n = k + 1 real Hermitian d × d matrices, written "
                            + "A₁ through Aₙ. Each spectrum lies in [0, 1] and has a chosen "
                            + "eigenvalue equal to 1. Set tᵢ = tr(Aᵢ) for 1 ≤ i ≤ n and "
                            + "sᵢ = tr(Aᵢ²) for 1 ≤ i < n. The theorem takes an arbitrary "
                            + "positive initial scalar s₀. The matrix Aᵢ here is the matrix "
                            + "at index i − 1 in the Lean family.")),
                    Paragraph(Text(
                        "Index the loss factors from zero and assume ℓᵢ tᵢ₊₁ = sᵢ for "
                            + "0 ≤ i < n. The interior traces of the squares are positive "
                            + "because they include the square of the unit eigenvalue. Thus "
                            + "ℓᵢ⁻¹ = tᵢ₊₁/sᵢ. Cancelling s₀ and pairing the interior "
                            + "numerators and denominators leaves the terminal trace tₙ. "
                            + "Each interior ratio lies in [0, M] by spectral nonnegativity "
                            + "and the trace inequality. The d terminal eigenvalues are each "
                            + "at most one, giving tₙ ≤ d. The interior product is 1 when n = 1.")),
                    Paragraph(Text(
                        "In the feedback calculation, let B be the nonzero real input frame "
                            + "and take s₀ = tr(BBᵀ)/x₀², where x₀ is the operator norm of B. "
                            + "This equals x₀⁻² for a Frobenius-unit B. At positive steps "
                            + "write Aᵢ = Pᵢ/xᵢ, where Pᵢ is the nonzero positive semidefinite "
                            + "frame before normalization and xᵢ is its operator norm. The loss "
                            + "ℓᵢ = xᵢ₊₁/xᵢ² gives ℓᵢ tᵢ₊₁ = sᵢ because the retention map "
                            + "preserves the trace of the preceding Gram matrix. Symmetry "
                            + "identifies that Gram matrix with Pᵢ² for i ≥ 1.")),
                    Paragraph(Text(
                        "The product bound holds for each fixed prefix satisfying the trace "
                            + "relations. The stopped-protocol expected copy cost also requires "
                            + "the analytic perturbation estimate and an exact preparation and "
                            + "retry argument on the sampled histories."))),
                DescribeRole.Theorem))));

    private static Formula DeficitFormula()
    {
        Formula a = F.Id("A");
        Formula d = F.Id("d");
        Formula i = F.Id("i");
        Formula r = F.Id("r");
        Formula q = F.Id("q");
        Formula m = F.Id("M");
        Formula eigenvalue = At(LambdaLower, i);
        Formula scaledTrace = Seq(m, Sp, Trace(Seq(a, Caret, Grp(D(2)))));

        return Disp(new Formula.Aligned([
            Seq(m, Eq, Frac, Grp(D(1), Plus, Sqrt, Grp(d)), Grp(D(2)),
                Comma, Quad, Sp, q, Eq, Frac, Grp(D(1)), Grp(D(2), m)),
            Seq(scaledTrace, Minus, Trace(a), Eq, m, Sp,
                Sum, Underscore, Grp(i, Neq, Sp, r), Sp,
                Open, eigenvalue, Minus, q, Close, Caret, Grp(D(2))),
            Seq(Trace(a), Leq, Sp, scaledTrace),
            Seq(Trace(a), Eq, scaledTrace, Sp, Leftrightarrow, Sp,
                Forall, Sp, i, Neq, Sp, r, Comma, Sp, eigenvalue, Eq, q),
        ]));
    }

    private static Formula PrefixFormula()
    {
        Formula i = F.Id("i");
        Formula n = F.Id("n");
        Formula s = F.Id("s");
        Formula t = F.Id("t");
        Formula s0 = At(s, D(0));
        Formula tNext = At(t, Seq(i, Plus, D(1)));
        Formula loss = At(Ell, i);
        Formula initialProduct = Seq(s0, Sp,
            Prod, Underscore, Grp(D(0), Leq, Sp, i, Lt, n), Sp,
            loss, Caret, Grp(Minus, D(1)));
        Formula pairedProduct = Seq(At(t, n), Sp,
            Prod, Underscore, Grp(D(1), Leq, Sp, i, Lt, n), Sp,
            Frac, Grp(At(t, i)), Grp(At(s, i)));

        return Disp(new Formula.Aligned([
            Seq(s0, Gt, D(0), Comma, Quad, Sp,
                loss, Sp, tNext, Eq, At(s, i), Quad, Sp,
                Open, D(0), Leq, Sp, i, Lt, n, Close),
            Seq(initialProduct, Eq, pairedProduct, Leq, Sp,
                F.Id("d"), Sp, F.Id("M"), Caret, Grp(n, Minus, D(1))),
        ]));
    }

    private static Formula At(Formula value, Formula index) =>
        Seq(value, Underscore, Grp(index));

    private static Formula Trace(Formula matrix) =>
        Seq(Operatorname, Grp(F.Id("tr")), Open, matrix, Close);
}
