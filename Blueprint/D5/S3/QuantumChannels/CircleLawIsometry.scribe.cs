using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.QuantumChannels;

internal sealed class CircleLawIsometryDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/QuantumChannels/CircleLawIsometry.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A real-linear map of Hermitian matrices obeys the purity circle law exactly when twice the map minus the identity preserves the Hilbert-Schmidt norm.",
        H("Maps that obey the purity circle law"),
        Blocks(
            Paragraph(Text(
                "Mix a state with its image under a map E at strength t and watch the linear entropy 1 − Tr X². "
                + "For a projective measurement whose outcome is discarded, the entropy gained at strength t is t(2 − t) times "
                + "the gain at full strength. For an input with positive gain this places the pair formed by 1 − t and the square root of the "
                + "relative gain on the unit circle. The theorem determines all maps with this law. "
                + "Throughout, d is a natural number, H(d) is the real vector space of Hermitian complex d by d matrices, "
                + "and E : H(d) → H(d) is real-linear. Neither positivity nor trace preservation is assumed.")),
            Define("circle-law-hs-square", "hsSq", "The squared Hilbert-Schmidt norm",
                Disp(Seq(Call("hsSq", X), Eq, Call("Tr", Seq(X, Caret, Grp(D(2)))))),
                "For Hermitian X this trace is real and equals the sum of the squared moduli of the entries."),
            Define("circle-law-linear-entropy", "linearEntropy", "The linear entropy",
                Disp(Seq(S(X), Eq, D(1), Minus, Call("hsSq", X))),
                "S denotes linearEntropy. The definition is used for every Hermitian X, normalised or not."),
            Define("circle-law-mix", "mix", "The interpolation",
                Disp(Seq(Mix(Eta), Eq, Open, D(1), Minus, Eta, Close, Sp, Id, Plus, Eta, Sp, E)),
                "The strength t, called η in the Lean source, is any real number."),
            Define("circle-law-reflection", "reflection", "The reflection",
                Disp(Seq(Refl, Eq, D(2), E, Minus, Id)),
                "It sends X to its mirror image in the point E(X)."),
            Define("circle-law-law", "CircleLaw", "The circle law",
                Disp(Seq(Call("CircleLaw", E, Eta, X), Iff, Sp, Entropy(Eta), Minus, S(X), Eq,
                    Eta, Open, D(2), Minus, Eta, Close, Open, S(Seq(E, X)), Minus, S(X), Close)),
                "The law is a statement about one map, one strength and one input."),
            Describe.Lean(
                DescribeId.Create("circle-law-iff-isometry"),
                DeclarationHandle.Create(Prefix + "circle_law_iff_reflection_isometry"),
                H("The circle law holds exactly when the reflection is an isometry"),
                StatementSource.FromAuthor(Statement()),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Here IsDensity(ρ) means that ρ is positive semidefinite with trace one. "
                        + "The first clause computes the defect of the law. The second says that testing the law at one strength "
                        + "other than 0 and 1, on density matrices of rank at most two, already decides whether 2E − id preserves "
                        + "the Hilbert-Schmidt norm. The third says that the law then holds for every Hermitian matrix at every real strength.")),
                    Paragraph(Text(
                        "The first clause is a direct expansion. For the second, let Q(X) be the change of the squared norm under "
                        + "2E − id. The factor t(1 − t) is nonzero, so Q vanishes on density matrices of rank at most two, and by scaling "
                        + "on all positive semidefinite matrices of rank at most two. For vectors u and v this applies to the rank-one matrices uu* and "
                        + "vv* and to their sum. Hence the symmetric bilinear form of Q vanishes on every pair uu*, vv*. "
                        + "Every positive semidefinite matrix is a sum of matrices uu*, and density matrices span H(d) over the reals, "
                        + "so the bilinear form is zero.")),
                    Paragraph(Text(
                        "The strengths 0 and 1 must be excluded, because the law holds there for every E. Rank two cannot be lowered to rank one "
                        + "when d ≥ 2. A hand-checked example is the map sending X to half of X + Tr(X)τ with τ a fixed pure state. Its reflection sends every state to τ, so the law "
                        + "holds on every pure state, while the reflection does not preserve the norm of a mixed state. "
                        + "If E is an orthogonal projection for the pairing Tr XY, then 2E − id is a reflection in the usual sense, "
                        + "so E obeys the law. Discarding the outcome of a projective measurement is such a projection.")),
                    Paragraph(Text(
                        "The nearest published result found is Remark 7 of Aniello, A class of stochastic products on the convex set "
                        + "of quantum states, arXiv:1903.11369v1, which treats positive trace-preserving maps. "
                        + "The criterion for arbitrary real-linear maps was not found in the literature searched, which consisted of two web searches."))),
                DescribeRole.Theorem))));

    private static Formula X => F.Id("X");
    private static Formula E => F.Id("E");
    private static Formula Eta => F.Id("t");
    private static Formula Id => Seq(Operatorname, Grp(F.Id("id")));
    private static Formula Refl => Seq(Operatorname, Grp(F.Id("reflection")), Open, E, Close);

    private static DocumentBlock Define(string id, string declaration, string title, Formula formula, string text) =>
        Describe.Lean(
            DescribeId.Create(id),
            DeclarationHandle.Create(Prefix + declaration),
            H(title),
            StatementSource.FromAuthor(formula),
            AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(text))),
            DescribeRole.Definition);

    private static Formula Call(string name, params Formula[] args)
    {
        var items = new List<Formula> { Operatorname, Grp(F.Id(name)), Open };
        for (var i = 0; i < args.Length; i++)
        {
            if (i > 0) { items.Add(Comma); }
            items.Add(args[i]);
        }
        items.Add(Close);
        return Seq([.. items]);
    }

    private static Formula S(Formula x) => Seq(F.Id("S"), Open, x, Close);
    private static Formula Mix(Formula eta) => Call("mix", E, eta);
    private static Formula Entropy(Formula eta) => S(Seq(Mix(eta), X));
    private static Formula Herm => Seq(Sp, F.Id("H"), Open, F.Id("d"), Close);
    private static Formula Real => Seq(Mathbb, Grp(F.Id("R")));
    private static Formula ForallX => Seq(Forall, Sp, X, InMacro, Herm);
    private static Formula Isometry => Seq(ForallX, Comma, Sp, Call("hsSq", Seq(Refl, X)), Eq, Call("hsSq", X));

    private static Formula Statement() => Disp(new Formula.Aligned([
        Seq(Amp, Open, Forall, Sp, Eta, InMacro, Real, Comma, Sp, ForallX, Comma),
        Seq(Amp, Quad, Sp, Entropy(Eta), Minus, S(X), Minus, Eta, Open, D(2), Minus, Eta, Close,
            Open, S(Seq(E, X)), Minus, S(X), Close),
        Seq(Amp, Quad, Quad, Eq, Frac, Grp(D(1)), Grp(D(2)), Eta, Open, D(1), Minus, Eta, Close,
            Open, Call("hsSq", Seq(Refl, X)), Minus, Call("hsSq", X), Close, Close),
        Seq(Amp, Land, Sp, Open, Forall, Sp, Eta, InMacro, Real, Comma, Sp, Eta, Neq, D(0), Implies, Sp, Eta, Neq, D(1), Implies),
        Seq(Amp, Quad, Sp, Open, Open, Forall, Sp, Rho, InMacro, Herm, Comma, Sp, Call("IsDensity", Rho), Implies, Sp,
            Call("rank", Rho), Le, D(2), Implies, Sp, Call("CircleLaw", E, Eta, Rho), Close),
        Seq(Amp, Quad, Quad, Iff, Sp, Isometry, Close, Close),
        Seq(Amp, Land, Sp, Open, Open, Isometry, Close, Implies, Sp,
            Forall, Sp, Eta, InMacro, Real, Comma, Sp, ForallX, Comma, Sp, Call("CircleLaw", E, Eta, X), Close),
    ]));
}
