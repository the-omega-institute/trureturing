using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.QuantumBounds;

internal sealed class PlanarCHSHViolationArcsDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/QuantumBounds/PlanarCHSHViolationArcs.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The largest planar cosine CHSH score has an attained peak and an exact strict violation window.",
        H("Planar CHSH violation arcs"),
        Blocks(
            Paragraph(Text(
                "Alice chooses angles 0 and α. Bob chooses angles θ and θ + β. The scalar correlator "
                + "for settings a and b is η cos(a − b), with both openings in [0, π] and visibility v (denoted η in Lean) "
                + "in [0, 1]. Each single-minus score sums the four correlations after negating one "
                + "entry. The score M is the largest magnitude of these four sums. The fixed operator "
                + "construction in CHSHWitness gives the orthogonal Tsirelson benchmark. Wallman, "
                + "Liang and Bartlett treat orthogonal settings in equations (13) and (58) of "
                + "arXiv:1012.1737v2. For two parties, their local dephasing gives visibility (1 − ν)².")),
            Describe.Lean(
                DescribeId.Create("planar-chsh-score-envelope"),
                DeclarationHandle.Create(Module + "maxScore_eq_envelope"),
                H("Exact pointwise envelope"),
                StatementSource.FromAuthor(Disp(Seq(Score(Theta), Eq, D(2), F.Id("v"), Open,
                    Call("cos", Kappa), Absolute(Call("cos", F.Id("x"))), Plus,
                    Call("sin", SigmaLower), Absolute(Call("sin", F.Id("x"))), Close))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Center the rotation at κ = (α − β)/2, so x = θ − κ, and write σ = (α + β)/2. "
                    + "The two complementary pairs of scores involve cos κ and sin σ in the first "
                    + "pair and cos σ and sin κ in the second. Both differences of squared "
                    + "coefficients are sin α sin β. The first pair therefore gives the envelope "
                    + "2v(cos κ |cos x| + sin σ |sin x|) for every θ."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("planar-chsh-projective-period"),
                DeclarationHandle.Create(Module + "maxScore_periodic"),
                H("Half-turn invariance"),
                StatementSource.FromAuthor(Disp(Seq(Score(Seq(Theta, Plus, Pi)), Eq, Score(Theta)))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Adding π to θ negates all four scalar correlations and thus preserves the "
                    + "magnitudes of the four CHSH scores. This gives a projective period of length π."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("planar-chsh-attained-peak"),
                DeclarationHandle.Create(Module + "maxScore_peak"),
                H("Sharp peak and an attaining angle"),
                StatementSource.FromAuthor(Disp(Seq(Forall, Sp, Theta, Comma, Sp, Score(Theta), Leq, Peak, Sp, Land, Sp,
                    Score(Seq(Kappa, Plus, Psi)), Eq, Peak))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The coefficient vector (cos κ, sin σ) has length R = √(1 + sin α sin β). "
                    + "Its first-quadrant direction is ψ = arccos(cos κ/R). For nonnegative visibility, the envelope is at most "
                    + "2vR for every rotation and attains that bound at θ = κ + ψ."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("planar-chsh-at-or-below-threshold"),
                DeclarationHandle.Create(Module + "violationSet_eq_empty"),
                H("Empty strict violation set at or below threshold"),
                StatementSource.FromAuthor(Disp(Seq(F.Id("v"), F.Id("R"), Leq, D(1), Sp, Rightarrow, Sp, F.Id("V"), Eq, Emptyset))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Let V be the set of centered phases in [−π/2, π/2) with M > 2. When vR ≤ 1, including equality, there are "
                    + "no violating phases."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("planar-chsh-two-open-arcs"),
                DeclarationHandle.Create(Module + "violationSet_eq_arcs"),
                H("Two disjoint open arcs above threshold"),
                StatementSource.FromAuthor(Disp(Seq(D(1), Lt, F.Id("v"), F.Id("R"), Sp, Rightarrow, Sp,
                    F.Id("V"), Eq, PositiveArc, Sp, Cup, Sp, NegativeArc, Sp, Land, Sp,
                    Call("Disjoint", PositiveArc, NegativeArc)))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "When vR > 1, put δ = arccos(1/(vR)). For x in [−π/2, π/2), the envelope is "
                    + "2vR cos(|x| − ψ), so strict violation is equivalent to the distance from |x| "
                    + "to ψ being less than δ. The constraints δ ≤ ψ and δ ≤ π/2 − ψ give the "
                    + "two disjoint open intervals (ψ − δ, ψ + δ) and (−ψ − δ, −ψ + δ) inside "
                    + "this period. Their endpoints remain excluded at full visibility."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("planar-chsh-normalized-volume"),
                DeclarationHandle.Create(Module + "violationSet_normalized_volume"),
                H("Normalized length of the strict violation set"),
                StatementSource.FromAuthor(Disp(Seq(Length, Eq, D(0), Sp, Quad, Sp, Operatorname, Grp(F.Id("if")), Sp,
                    F.Id("v"), F.Id("R"), Leq, D(1), Comma, Sp, Quad, Sp,
                    Length, Eq, new Formula.Fraction(Seq(D(4), DeltaLower), Pi), Sp, Quad, Sp,
                    Operatorname, Grp(F.Id("if")), Sp, D(1), Lt, F.Id("v"), F.Id("R")))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For uniform projective rotation, divide the Lebesgue length by π. The fraction "
                    + "is zero at or below threshold and 4δ/π above threshold, since each of the "
                    + "two disjoint intervals has length 2δ."))),
                DescribeRole.Theorem))));

    private static Formula Score(Formula angle) => Call("M", angle);
    private static Formula Absolute(Formula value) => Seq(Lvert, value, Rvert);
    private static Formula Peak => Seq(D(2), F.Id("v"), F.Id("R"));
    private static Formula PositiveArc =>
        Seq(Open, Psi, Minus, DeltaLower, Comma, Psi, Plus, DeltaLower, Close);
    private static Formula NegativeArc =>
        Seq(Open, Minus, Psi, Minus, DeltaLower, Comma, Minus, Psi, Plus, DeltaLower, Close);
    private static Formula Length =>
        new Formula.Fraction(Call("vol", F.Id("V")), Pi);
}
