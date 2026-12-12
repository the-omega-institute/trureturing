using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.PureState;

internal sealed class TrineHeraldedCloningDocument : IScribeDocumentDefinition
{
    private const string ModulePath = "D5/S3/Quantum/PureState/TrineHeraldedCloning.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Sharp Gram feasibility thresholds and equality classification for exact heralded cloning of the trine.",
        H("Two-to-three heralded cloning of the trine"),
        Blocks(
            Paragraph(Text("Let S = {0, 1, 2} index the rows and columns of matrices in "),
                Math(Matrix), Text(" and the entries of column vectors in "), Math(Vector), Text(
                ". Write ∗ for conjugate transpose and use the inner "
                + "product ⟨a,b⟩ = a∗b, conjugate-linear in the first slot. The Gram matrix of a "
                + "family (aⱼ) has entries ⟨aᵢ,aⱼ⟩. The predicate PSD(M) means that M is Hermitian "
                + "and x∗Mx ≥ 0 for all x ∈ ℂ³.")),
            Paragraph(Text(
                "For a primitive cube root ω ∈ ℂ, so that ω³ = 1 and ω ≠ 1, let "
                + "ψⱼ = (1, ωʲ)/√2 for j ∈ S. Let A and B be the Gram matrices of the tensor "
                + "powers ψⱼ⊗² and ψⱼ⊗³, respectively. Write vⱼ = conj(ωʲ)/√3, P = vv∗, "
                + "and Q = I − P, where I is the identity and J is the all-ones matrix. "
                + "The dependence on ω is implicit throughout.")),
            Paragraph(Text("For p ∈ ℝ and C ∈ "), Math(Matrix), Text(
                " define R(p,C) = A − p(B ∘ C), with ∘ denoting "
                + "entrywise multiplication. When C is the Gram matrix of unit success flags, "
                + "B ∘ C is the Gram matrix of the flagged target kets and R(p,C) is the "
                + "required failure Gram for uniform success probability p.")),
            Theorem("trine-copy-grams", "trine_copy_grams", "Copy Gram matrices", CopyGrams(),
                "The overlap of single copies is (1 + t)/2 with t = conj(ωⁱ)ωʲ, and tensor "
                + "products raise that overlap to the copy count. Off the diagonal t is a "
                + "nontrivial cube root, so (1 + t)² = t and (1 + t)³ = −1. Both diagonals are 1."),
            Theorem("unrestricted-threshold", "unrestricted_threshold", "Unrestricted threshold",
                UnrestrictedThreshold(),
                "For unit-diagonal C, B ∘ C = (9I − C)/8 and "
                + "R(p,C) = (3/4 − 9p/8)I + (3/4)P + (p/8)C. Positivity of the compression "
                + "QR(p,C)Q gives 0 ≤ tr(QR(p,C)), and positivity of C gives tr(QC) ≤ tr(C) = 3. "
                + "Since Q has trace 2 and QP = 0, it follows that tr(QR(p,C)) ≤ 3/2 − (15/8)p. "
                + "The endpoint below and interpolation with A give feasibility for every "
                + "p between 0 and 4/5.",
                "The value 4/5 is the specialization to the two-copy and three-copy trine "
                + "of Dunjko and Andersson’s optimization for uniform transformations "
                + "between symmetric state families. The trace bound applies directly to "
                + "every success Gram, including noncirculant ones. "
                + "[Dunjko–Andersson, §3.1, normalized convolution, Eqs. (9)–(12), v1 p. 8]"
                + "(https://arxiv.org/pdf/1206.5093v1#page=8)"),
            Paragraph(Text("Write "), Math(Equal(EndpointGram,
                Multiply(Ratio(3, 2), Parenthesized(Subtract(F.Id("I"), F.Id("P")))))),
                Text(" for the endpoint success Gram.")),
            Theorem("unrestricted-attainment", "unrestricted_attainment", "Unrestricted endpoint",
                UnrestrictedAttainment(),
                "The flag kets (1, ω²ʲ)/√2 have Gram C₀ of rank two. The amplitudes ωʲ/√5 "
                + "in a separate failure line have Gram (3/5)P."),
            Paragraph(Text(
                "For label-dependent success probabilities, let H be the unnormalized success Gram "
                + "of the success flags scaled by the square roots of their respective probabilities. "
                + "Its diagonal entries are the individual success probabilities. Let F be the failure "
                + "Gram, so the Gram decomposition is A = B ∘ H + F. With equal priors, the "
                + "mean success probability is Re tr(H)/3.")),
            Theorem("mean-success-bound", "mean_success_bound", "Mean success bound",
                MeanSuccessBound(),
                "The copy Gram formulas give F = (3/4)(I + P) − (9/8)diag(H) + H/8, "
                + "where diag(H) retains only the diagonal of H. Using QP = 0, tr(Q) = 2 "
                + "and Qⱼⱼ = 2/3 gives 12 − 5 tr(H) = tr(PH) + 8 tr(QF). By cyclicity, "
                + "the two traces on the right are the traces of PHP and QFQ, respectively. "
                + "Both compressions are positive semidefinite, so taking real parts gives the bound.",
                "Under equal priors, uniformization gives a transformation with a common success "
                + "probability equal to the original mean. The cyclic phase shift acts on both copy "
                + "families, so Dunjko and Andersson's uniformization lemma and normalized "
                + "Fourier convolution apply to the optimum value. "
                + "[Dunjko–Andersson, §3, Lemma 2](https://arxiv.org/pdf/1206.5093v1#page=5) "
                + "[Dunjko–Andersson, §3.1, Eqs. (9)–(12)](https://arxiv.org/pdf/1206.5093v1#page=8)"),
            Theorem("mean-success-eq-iff", "mean_success_eq_iff", "Equality at mean success 4/5",
                MeanSuccessEqIff(),
                "At equality, the trace identity forces tr(QFQ) = 0. Every diagonal entry "
                + "of this positive semidefinite compression is nonnegative, so each is zero. "
                + "For each column q of Q, q∗Fq = 0 implies Fq = 0 by positivity. Thus FQ = 0 "
                + "and QF = 0 by conjugate transpose, giving F = PFP. The residual equality "
                + "and the unit diagonal of B give tr(F) = 3 − tr(H) = 3/5. Since P has rank one, "
                + "this fixes F = (3/5)P.",
                "Every entry of B is nonzero, with diagonal 1 and off-diagonal −1/8. "
                + "Recover H entrywise as Hᵢⱼ = (Aᵢⱼ − Fᵢⱼ)/Bᵢⱼ. Scaling the unrestricted "
                + "endpoint success Gram C₀ by 4/5 produces H = (6/5)Q and the same F. "
                + "These matrices are positive semidefinite, satisfy the residual equality "
                + "and give mean success 4/5. The classification applies to the original "
                + "feasible pair (H, F), before uniformization."),
            Theorem("one-dimensional-threshold", "one_dimensional_threshold",
                "Threshold for every one-dimensional flag", OneDimensionalThreshold(),
                "One-dimensional flag amplitudes conj(zⱼ) have Gram zz∗. There is a nonzero "
                + "vector x orthogonal to both v and z. Its quadratic form "
                + "x∗R(p,zz∗)x = (3/4 − 9p/8)‖x‖² gives the upper bound for every choice of phases. "
                + "The endpoint equality below gives positivity at 2/3, and interpolation "
                + "with A covers every smaller nonnegative p."),
            Theorem("one-dimensional-attainment", "one_dimensional_attainment",
                "One-dimensional endpoint", OneDimensionalAttainment(),
                "The endpoint residual is positive semidefinite as a sum of two positive "
                + "multiples of outer products. Failure vectors (ωʲ/2, conj(zⱼ)/√12) "
                + "realize it for every admissible z, including the common flag zⱼ = 1.",
                "For the signed choice z = (1, −conj(ω), conj(ω²)), the (0,1) entry of "
                + "R(2/3,zz∗) is ω/6. The vector x = (1, 0, −ω) is orthogonal to v and z "
                + "and gives x∗R(4/5,zz∗)x = −3/10."),
            Paragraph(Text(
                "For either endpoint q and its success Gram C, "
                + "R(p,C) = (1 − p/q)A + (p/q)R(q,C). For 0 ≤ p ≤ q these coefficients "
                + "are nonnegative, so positivity follows from that of the two Grams.")),
            Paragraph(Text(
                "For physical realization, Eq. (9) of Chefles, Jozsa and Winter gives the "
                + "positivity criterion with success contribution B ∘ (pC). Factor C into "
                + "unit flag vectors and R(p,C) into failure vectors of squared norm 1 − p. "
                + "Put the flagged targets scaled by √p in the success sector and the failure "
                + "vectors in an orthogonal sector. Their combined Gram equals A, so the "
                + "input-to-output map is an isometry on the input span by the construction "
                + "in Theorem 3. Conversely, the two sectors of a heralded isometry give these "
                + "Gram contributions. At p = 0 the success flags may be chosen arbitrarily. "
                + "[Chefles–Jozsa–Winter, Theorem 3](https://arxiv.org/pdf/quant-ph/0307227#page=6) "
                + "[Chefles–Jozsa–Winter, Eq. (9)](https://arxiv.org/pdf/quant-ph/0307227#page=7)")))));

    private static DocumentBlock Theorem(string id, string declaration, string title, Formula formula,
        params string[] paragraphs) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(ModulePath + declaration), H(title),
            StatementSource.FromAuthor(Disp(formula)), AssessedProvenance.FromRepo(),
            Blocks([.. paragraphs.Select(prose => Paragraph(Text(prose)))]), DescribeRole.Theorem);

    private static Formula CopyGrams() => WithRoot(And(
        Equal(F.Id("A"), Multiply(Ratio(3, 4), Parenthesized(Add(F.Id("I"), F.Id("P"))))),
        Equal(F.Id("B"), Subtract(Multiply(Ratio(9, 8), F.Id("I")), Multiply(Ratio(1, 8), F.Id("J"))))));

    private static Formula UnrestrictedThreshold()
    {
        Formula flagGram = F.Id("C");
        Formula feasible = Bind(Exists, flagGram, Matrix,
            And(Psd(flagGram), And(UnitDiagonal(flagGram), Psd(Residual(F.Id("p"), flagGram)))));
        return WithRoot(WithNonnegativeProbability(Iff(feasible, AtMost(F.Id("p"), Ratio(4, 5)))));
    }

    private static Formula UnrestrictedAttainment() => WithRoot(
        And(Psd(EndpointGram), And(UnitDiagonal(EndpointGram),
            Equal(Residual(Ratio(4, 5), EndpointGram), Multiply(Ratio(3, 5), F.Id("P"))))));

    private static Formula MeanSuccessBound()
    {
        Formula success = F.Id("H");
        return WithRoot(Bind(Forall, success, Matrix,
            Implies(And(Psd(success), Psd(UnnormalizedResidual(success))),
                AtMost(MeanSuccess(success), Ratio(4, 5)))));
    }

    private static Formula MeanSuccessEqIff()
    {
        Formula success = F.Id("H");
        Formula failure = F.Id("F");
        Formula feasible = And(Psd(success), And(Psd(failure),
            And(Equal(failure, UnnormalizedResidual(success)), Equal(MeanSuccess(success), Ratio(4, 5)))));
        Formula normalForm = And(
            Equal(success, Multiply(Ratio(6, 5), Parenthesized(Subtract(F.Id("I"), F.Id("P"))))),
            Equal(failure, Multiply(Ratio(3, 5), F.Id("P"))));
        return WithRoot(Bind(Forall, success, Matrix, Bind(Forall, failure, Matrix, Iff(feasible, normalForm))));
    }

    private static Formula MeanSuccess(Formula success) =>
        new Formula.Fraction(Seq(Operatorname, Grp(F.Id("Re")), Sp,
            Operatorname, Grp(F.Id("tr")), Parenthesized(success)), D(3));

    private static Formula UnnormalizedResidual(Formula success) =>
        Subtract(F.Id("A"), Seq(F.Id("B"), Sp, Circ, Sp, success));

    private static Formula OneDimensionalThreshold() => WithRoot(WithPhases(
        WithNonnegativeProbability(Iff(Psd(Residual(F.Id("p"), PhaseGram)),
            AtMost(F.Id("p"), Ratio(2, 3))))));

    private static Formula OneDimensionalAttainment() => WithRoot(WithPhases(
        Equal(Residual(Ratio(2, 3), PhaseGram),
            Add(Multiply(Ratio(3, 4), F.Id("P")), Multiply(Ratio(1, 12), PhaseGram)))));

    private static Formula Complex => Seq(Mathbb, Grp(F.Id("C")));
    private static Formula Real => Seq(Mathbb, Grp(F.Id("R")));
    private static Formula Matrix => new Formula.Power(Complex, Seq(D(3), Sp, Times, Sp, D(3)));
    private static Formula Vector => new Formula.Power(Complex, D(3));
    private static Formula EndpointGram => new Formula.Subscript(F.Id("C"), D(0));
    private static Formula PhaseGram => Seq(F.Id("z"), F.Id("z"), Caret, Grp(Star));

    private static Formula UnitDiagonal(Formula matrix) => Bind(Forall, F.Id("j"), F.Id("S"),
        Equal(new Formula.Subscript(matrix, Seq(F.Id("j"), F.Id("j"))), D(1)));

    private static Formula WithRoot(Formula body)
    {
        Formula primitive = And(Equal(new Formula.Power(Omega, D(3)), D(1)),
            new Formula.Relation(Omega, FormulaRelationOperator.NotEqual, D(1)));
        return Bind(Forall, Omega, Complex, Implies(primitive, body));
    }

    private static Formula WithNonnegativeProbability(Formula body) =>
        Bind(Forall, F.Id("p"), Real, Implies(AtMost(D(0), F.Id("p")), body));

    private static Formula WithPhases(Formula body)
    {
        Formula modulus = new Formula.Absolute(new Formula.Subscript(F.Id("z"), F.Id("j")));
        Formula unitModuli = Bind(Forall, F.Id("j"), F.Id("S"), Equal(modulus, D(1)));
        return Bind(Forall, F.Id("z"), Vector, Implies(unitModuli, body));
    }

    private static Formula Bind(Formula quantifier, Formula name, Formula type, Formula body) =>
        Seq(quantifier, Sp, Parenthesized(Seq(name, Colon, Sp, type)), Comma, Sp, body);

    private static Formula Residual(Formula probability, Formula gram) =>
        new Formula.Apply(F.Id("R"), [probability, gram]);

    private static Formula Psd(Formula matrix) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id("PSD"))), [matrix]);

    private static Formula Parenthesized(Formula body) => Seq(Open, body, Close);
    private static Formula Ratio(int numerator, int denominator) =>
        new Formula.Fraction(new Formula.Number(numerator), new Formula.Number(denominator));
    private static Formula Equal(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.Equal, b);
    private static Formula AtMost(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.LessThanOrEqual, b);
    private static Formula And(Formula a, Formula b) =>
        new Formula.Logic(Parenthesized(a), FormulaLogicOperator.And, Parenthesized(b));
    private static Formula Iff(Formula a, Formula b) =>
        new Formula.Logic(Parenthesized(a), FormulaLogicOperator.Iff, Parenthesized(b));
    private static Formula Implies(Formula a, Formula b) =>
        new Formula.Logic(Parenthesized(a), FormulaLogicOperator.Implies, Parenthesized(b));
    private static Formula Add(Formula a, Formula b) => new Formula.Binary(a, FormulaBinaryOperator.Add, b);
    private static Formula Subtract(Formula a, Formula b) => new Formula.Binary(a, FormulaBinaryOperator.Subtract, b);
    private static Formula Multiply(Formula a, Formula b) => new Formula.Binary(a, FormulaBinaryOperator.Multiply, b);
}
