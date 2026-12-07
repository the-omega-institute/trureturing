using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Entanglement;

internal sealed class BellPairLocalGlobalResidualDocument : IScribeDocumentDefinition
{
    private const string DeclarationPrefix =
        "D5/S3/Quantum/Entanglement/BellPairLocalGlobalResidual.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Orthogonal Bell pure states have identical complete local marginals.",
        H("An Orthogonal Bell Pair in the Local-Global Residual"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("negative-bell-coefficients"),
                DeclarationHandle.Create(DeclarationPrefix + "bellMinusCoefficients"),
                H("Negative-phase Bell coefficients"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The named two-by-two coefficient matrix has entries one and minus one "
                        + "on the diagonal and zero off the diagonal."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("negative-bell-vector"),
                DeclarationHandle.Create(DeclarationPrefix + "bellMinusVector"),
                H("Negative-phase Bell vector"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Dividing the named coefficient matrix by the square root of two gives "
                        + "the vector represented by 00 minus 11."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("negative-bell-density"),
                DeclarationHandle.Create(DeclarationPrefix + "bellMinusDensity"),
                H("Negative-phase Bell density"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The outer product of the negative-phase Bell vector with its adjoint "
                        + "is its named rank-one density matrix."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("two-qubit-local-global-residual"),
                DeclarationHandle.Create(
                    DeclarationPrefix + "twoQubitLocalGlobalResidual"),
                H("Two-qubit local-global residual"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "This is the two-factor instance of the source definition. It consists "
                        + "of distinct positive trace-one matrices whose two canonical "
                        + "partial traces agree."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("orthogonal-bell-pair-residual-witness"),
                DeclarationHandle.Create(
                    DeclarationPrefix + "bell_pair_local_global_residual"),
                H("The orthogonal Bell pair is locally indistinguishable"),
                StatementSource.FromAuthor(BellPairFormula()),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "The imported positive-phase witness supplies positivity, trace one, "
                            + "rank one, and both local marginals for the first state.")),
                    Paragraph(Text(
                        "Direct finite calculations give the same data for the negative-phase "
                            + "state. Their off-diagonal density entries differ, while the "
                            + "inner product of the defining vectors is zero."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("two-qubit-residual-nonempty"),
                DeclarationHandle.Create(
                    DeclarationPrefix + "two_qubit_local_global_residual_nonempty"),
                H("Complete local data do not determine the global state"),
                StatementSource.FromAuthor(NonemptyFormula()),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The positive- and negative-phase Bell densities give an explicit member "
                        + "of the two-qubit local-global residual."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("diagonal-pairs-excluded"),
                DeclarationHandle.Create(
                    DeclarationPrefix
                        + "diagonal_pair_not_mem_two_qubit_local_global_residual"),
                H("Degenerate equal pairs are excluded"),
                StatementSource.FromAuthor(DegenerateFormula()),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Every self-pair is excluded by global distinctness. In particular, this "
                        + "covers the zero pair, identity pair, and every constant self-pair."))),
                DescribeRole.Theorem),
            new DocumentBlock.Section(H("Exact four-block entanglement loss and stability"), Blocks(
                Paragraph(Text(
                    "For a pure input with one measured qubit on each side, "
                    + "write the amplitude matrix V=U+Q as its even and odd "
                    + "outcome blocks. Put a=‖U‖²_F and b=‖Q‖²_F with a+b=1. "
                    + "Use entropies in bits and "
                    + "W(c)=h₂((1+√(1−c²))/2). Dong et al. bound the "
                    + "deficit J=S(VV*)−a S(UU*/a)−b S(QQ*/b)−W(|a−b|)+1 "
                    + "below by zero in Eq. (S7). Terms with zero weights "
                    + "are omitted. For unbiased measurements the two "
                    + "within-parity entropies are one bit on the positive "
                    + "groups. Then J=Δ−W(|a−b|), where Δ is pure input "
                    + "entanglement minus mean conditional entanglement.")),
                Paragraph(Text(
                    "Let A and B be Hermitian dilations of U and Q, with "
                    + "zero diagonal blocks and U,U* or Q,Q* off diagonal. "
                    + "Equality J=0 holds exactly when [A,B]=0 and "
                    + "b A²=a B². With M=‖A‖²_∞+‖B‖²_∞, the quantitative "
                    + "bound is J≥3(Tr[(b A²−a B²)²]+(ab/3)‖[A,B]‖²_F)"
                    + "/(10 M ln 2). In the zero-weight cases one matrix "
                    + "vanishes and both conditions and equality follow.")),
                Paragraph(Text(
                    "Apply Heinävaara's simultaneous joint spectral "
                    + "representation to the dilations. After rescaling "
                    + "the measure to ν=3μ, the undilated pencil satisfies "
                    + "Tr|sU+tQ|^p=p(p+1)∫|sx+ty|^p dν/6. In particular "
                    + "∫x² dν=a and ∫y² dν=b. Put r=x²+y² and use the "
                    + "probability dP=r dν with z=x²/r on its support. "
                    + "The mean of z is a. The coordinate moment formulas "
                    + "as p tends to infinity give |x|≤‖A‖_∞ and "
                    + "|y|≤‖B‖_∞ almost everywhere, so r≤M.")),
                Paragraph(Text(
                    "For h(u)=−u log₂u and C=sU+tQ, the pencil identity "
                    + "at exponent two gives Tr h(CC*)=∫h((sx+ty)²)dν "
                    + "−5‖C‖²_F/(3 ln 2). Differentiate the exponent "
                    + "identity at two, using integrable powers of order "
                    + "3/2 to dominate near zero. The matrices U+Q and "
                    + "U−Q have the same singular values by the two "
                    + "local parity conjugations. Pointwise, averaging "
                    + "h((x+y)²) and h((x−y)²) and subtracting "
                    + "h(x²)+h(y²) gives r[G(z)−1] with "
                    + "G(z)=W(|2z−1|)−h₂(z). The affine terms cancel "
                    + "and normalization of the two parity blocks gives "
                    + "J=E_P G(z)−G(a).")),
                Paragraph(Text(
                    "W is nondecreasing and convex. Its second derivative "
                    + "on the interior is (atanh u−u)/(u³ ln 2) for "
                    + "u=√(1−c²). The binary negative entropy is "
                    + "4/ln 2 strongly convex. Consequently J is at least "
                    + "2 Var_P(z)/ln 2, with zero deficit precisely for "
                    + "z=a almost surely. Comparing the six words of "
                    + "bidegree (2,2) in the fourth trace moment gives "
                    + "∫x²y² dν=(3/20)(Tr(A²B²)−‖[A,B]‖²_F/6). "
                    + "The pure fourth moments are 3/20 of Tr(A⁴) "
                    + "and Tr(B⁴). Therefore ∫(b x²−a y²)² dν equals "
                    + "3/20 of the sum of the two matrix terms in the "
                    + "bound. This integral detects exactly the zero "
                    + "variance case. Since it equals E_P[r(z−a)²], "
                    + "r≤M yields the quantitative result.")))),
            new DocumentBlock.Section(H("An exact loss interval with the same observed branches"), Blocks(
                Paragraph(Text(
                    "Use two qubits for the unmeasured remainder and "
                    + "take Vγ=(√a I⊗I+exp(iγ)√b X⊗Z)/2 for a,b>0. "
                    + "Here X and Z are Pauli matrices and the first "
                    + "factor indexes the measured qubits. The even "
                    + "conditional branches are Φ⁺ and the odd branches "
                    + "are Φ⁻, up to phases. The four outcome "
                    + "probabilities are a/2,b/2,b/2,a/2. The measured "
                    + "pair has fixed state a|Φ⁺⟩⟨Φ⁺|+b|Ψ⁺⟩⟨Ψ⁺| "
                    + "because the two remainder flags are orthogonal. "
                    + "This pair is entangled whenever a differs from b.")),
                Paragraph(Text(
                    "The input marginal eigenvalues are "
                    + "(1±2√(ab) cos γ)/4, each twice, by diagonalizing "
                    + "X⊗Z. Each branch contains one bit of entanglement, "
                    + "so Δ=h₂(1/2+√(ab) cos γ). Varying γ from zero to "
                    + "π/2 gives the full interval [W(|a−b|),1]. "
                    + "The lower endpoint holds for all states in this "
                    + "pure four-qubit observation fiber by Eq. (S11). "
                    + "The upper endpoint follows from the dimension-four "
                    + "input marginal and the fixed one-bit branches. "
                    + "The selected marginal together with all classical "
                    + "outcome probabilities and conditional remainder "
                    + "states therefore leaves an exact interval of "
                    + "compatible entanglement losses.")))))));

    private static Formula BellPairFormula()
    {
        Formula plusDensity = F.Id("rhoPlus");
        Formula minusDensity = F.Id("rhoMinus");
        Formula plusVector = F.Id("PhiPlus");
        Formula minusVector = F.Id("PhiMinus");
        Formula pair = Seq(Open, plusDensity, Comma, Sp, minusDensity, Close);

        return Disp(Seq(
            pair, Sp, InMacro, Sp, F.Id("QLGRes2"), Sp, Land, RowBreak, Grp(),
            Call("rank", plusDensity), Sp, Eq, Sp, D(1), Sp, Land, Sp,
            Call("rank", minusDensity), Sp, Eq, Sp, D(1), Sp, Land, RowBreak, Grp(),
            Call("inner", plusVector, minusVector), Sp, Eq, Sp, D(0), Dot));
    }

    private static Formula NonemptyFormula() =>
        Disp(Seq(F.Id("QLGRes2"), Sp, Neq, Sp, Emptyset, Dot));

    private static Formula DegenerateFormula()
    {
        Formula density = Rho;
        Formula pair = Seq(Open, density, Comma, Sp, density, Close);

        return Disp(Seq(
            Forall, Sp, density, Comma, Sp,
            Neg, Sp, Grp(Seq(pair, Sp, InMacro, Sp, F.Id("QLGRes2"))), Dot));
    }
}
