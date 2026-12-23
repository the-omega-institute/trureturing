using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.PureState;

internal sealed class TrineSingleFlagMeanDocument : IScribeDocumentDefinition
{
    private const string ModulePath = "D5/S3/Quantum/PureState/TrineSingleFlagMean.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Sharp mean success and optimizer classification for one-dimensional trine cloning flags.",
        H("One-dimensional success flags for heralded trine cloning"),
        Blocks(
            Paragraph(Text(
                "Let S = {0, 1, 2} and let ω be a primitive cube root of unity. The matrices "
                + "A and B are the Grams of the two-copy and three-copy families built from "
                + "ψⱼ = (1, ωʲ)/√2. Write R(p,H) = A − p(B ∘ H), where ∘ is entrywise "
                + "multiplication. With the book's conjugate-linear-first convention, z is the "
                + "outer-Gram factor, the conjugate of the scaled success-flag coordinates in a "
                + "unit basis of the flag line. Thus H = zz∗ and Hⱼⱼ = |zⱼ|² is the success "
                + "probability for label j. Feasibility requires R(1,H) to be positive semidefinite.")),
            Paragraph(Text(
                "Put D = diag(ωʲ), x = √(3/2)Dz, aⱼ = |xⱼ|², L = Σⱼ aⱼ, "
                + "t₀ = 169/121 and L₀ = 2 + t₀. The copy Gram formulas give the unitarily "
                + "conjugated and scaled residual K = 12 D R(1,zz∗) D∗ = "
                + "9 diag(1 − aⱼ) + 3J + xx∗, where J is the all-ones matrix. The mean success "
                + "probability under equal priors is Re tr(H)/3 = 2L/9.")),
            Theorem("one-dimensional-mean-success-bound", "one_dimensional_mean_success_bound",
                "Sharp mean bound for a one-dimensional flag", OneDimensionalMeanSuccessBound(),
                "For distinct i, j and k let t = aᵢ and d = |xⱼ − xₖ|². Compress K to the "
                + "columns eᵢ and eⱼ − eₖ. Its diagonal entries are 12 − 8t and "
                + "9(2 − aⱼ − aₖ) + d, and the off-diagonal entry has squared modulus td. "
                + "The determinant is nonnegative, giving (12 − 9t)d ≥ 9(12 − 8t)(L − 2 − t). "
                + "Equivalently, (12 − 9t)[d − 8(L − 2 − t) − 4/3] ≥ 12(L − 10/3).",
                "If every aᵢ ≤ 4/3 and L ≥ L₀, all three brackets are positive. Their sum is "
                + "Σd − 16L + 44, where Σd = 3L − |Σⱼ xⱼ|². Thus L < 44/13 < L₀, a contradiction. "
                + "If every aᵢ < t₀ and some t > 4/3, then 12 − 8t is positive and the first "
                + "compression inequality gives L ≤ 2 + t < L₀.",
                "For any i with t = aᵢ ≥ t₀, test K on 5eⱼ − 11eᵢ for each j ≠ i. "
                + "The quadratic form is 135(1 − aⱼ) − (11979/13)(t − t₀) "
                + "− 65|xⱼ + (11/13)xᵢ|². Summing the two nonnegative forms gives "
                + "135(L₀ − L) ≥ (23958/13 − 135)(t − t₀) + 65 Σⱼ≠ᵢ |xⱼ + (11/13)xᵢ|². "
                + "The right side is nonnegative. The resulting bound 2L₀/9 = 274/363 lies "
                + "strictly between the uniform one-dimensional optimum 2/3 and the "
                + "unrestricted mean optimum 4/5."),
            Theorem("one-dimensional-mean-success-eq-iff", "one_dimensional_mean_success_eq_iff",
                "Equality at one-dimensional mean success 274/363", OneDimensionalMeanSuccessEqIff(),
                "Equality forces aᵢ = t₀ and both squared moduli to vanish. The other two "
                + "amplitudes are the common unit phase u = −(11/13)xᵢ, while xᵢ = −(13/11)u. "
                + "For x = (1, 1, −13/11), direct substitution gives K = ww∗ with "
                + "w = (2, 2, 10/11), and L = L₀. A permutation conjugates K by the same "
                + "permutation of coordinates, and a common unit phase leaves K invariant. "
                + "Conjugating back by D∗ and dividing by 12 gives a positive semidefinite "
                + "failure Gram for every listed vector. Taking zⱼ = √(2/3)ω⁻ʲxⱼ realizes each "
                + "choice of the exceptional index and unit phase, so 274/363 is attained."))));

    private static DocumentBlock Theorem(string id, string declaration, string title, Formula formula,
        params string[] paragraphs) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(ModulePath + declaration), H(title),
            StatementSource.FromAuthor(Disp(formula)), AssessedProvenance.FromRepo(),
            Blocks([.. paragraphs.Select(prose => Paragraph(Text(prose)))]), DescribeRole.Theorem);

    private static Formula OneDimensionalMeanSuccessBound() => WithRoot(
        Bind(Forall, F.Id("z"), Vector,
            Implies(Psd(Residual(D(1), OuterGram)), AtMost(MeanSuccess(OuterGram), Ratio(274, 363)))));

    private static Formula OneDimensionalMeanSuccessEqIff()
    {
        Formula i = F.Id("i");
        Formula j = F.Id("j");
        Formula u = F.Id("u");
        Formula ScaledAmplitude(Formula index) => Multiply(
            Multiply(Seq(Sqrt, Grp(Ratio(3, 2))), new Formula.Power(Omega, index)),
            new Formula.Subscript(F.Id("z"), index));
        Formula feasible = And(Psd(Residual(D(1), OuterGram)),
            Equal(MeanSuccess(OuterGram), Ratio(274, 363)));
        Formula others = Bind(Forall, j, F.Id("S"),
            Implies(new Formula.Relation(j, FormulaRelationOperator.NotEqual, i),
                Equal(ScaledAmplitude(j), u)));
        Formula normalForm = Bind(Exists, i, F.Id("S"), Bind(Exists, u, Complex,
            And(Equal(new Formula.Absolute(u), D(1)),
                And(Equal(ScaledAmplitude(i), Multiply(Seq(Minus, Ratio(13, 11)), u)), others))));
        return WithRoot(Bind(Forall, F.Id("z"), Vector, Iff(feasible, normalForm)));
    }

    private static Formula Complex => Seq(Mathbb, Grp(F.Id("C")));
    private static Formula Vector => new Formula.Power(Complex, D(3));
    private static Formula OuterGram => Seq(F.Id("z"), F.Id("z"), Caret, Grp(Star));

    private static Formula MeanSuccess(Formula success) =>
        new Formula.Fraction(Seq(Operatorname, Grp(F.Id("Re")), Sp,
            Operatorname, Grp(F.Id("tr")), Parenthesized(success)), D(3));

    private static Formula WithRoot(Formula body)
    {
        Formula primitive = And(Equal(new Formula.Power(Omega, D(3)), D(1)),
            new Formula.Relation(Omega, FormulaRelationOperator.NotEqual, D(1)));
        return Bind(Forall, Omega, Complex, Implies(primitive, body));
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
    private static Formula Multiply(Formula a, Formula b) => new Formula.Binary(a, FormulaBinaryOperator.Multiply, b);
}
