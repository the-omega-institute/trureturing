using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Dynamics.PathUniformMixing;

internal sealed class FivePrimePhaseMomentsDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The ambient space draws one independent eleventh root at each of m slots, where m is a natural number. The stretch bound allows real m.",
        H("Ambient density moments and the stretch bound"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("ambient-density-moments"),
                DeclarationHandle.Create("D5/S3/Quantum/Dynamics/PathUniformMixing/FivePrimePhaseMoments.ambient_density_moments"),
                H("Exact polynomial moments of the density"),
                StatementSource.FromAuthor(Disp(Moments())),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(StrataLint.Scribe.DefinitionDsl.Text("Let X be the squared norm of the sum of the m roots and f be (X² − 9mX + 15m²)². Splitting off one root gives the recurrence for E[Xᵏ] up to degree five. In the product of the two binomial expansions, averaging the independent root leaves equal powers from the two factors, with coefficient choose(k,j)² multiplying the old moment of degree j.")),
                    Paragraph(StrataLint.Scribe.DefinitionDsl.Text("The recurrence starts at the empty sum. Substitution of the six ambient moments into f and Xf gives F₀ and F₁."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("normalizer-and-stretch"),
                DeclarationHandle.Create("D5/S3/Quantum/Dynamics/PathUniformMixing/FivePrimePhaseMoments.normalizer_and_stretch"),
                H("Positivity and the uniform stretch inequality"),
                StatementSource.FromAuthor(Disp(StretchBound())),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(StrataLint.Scribe.DefinitionDsl.Text("The correction contributes the constant C = 576(m−2)(m−7) to the density mass. For m at least 32, Z = F₀+C is positive and smaller than 93m⁴.")),
                    Paragraph(StrataLint.Scribe.DefinitionDsl.Text("Expansion of (m+1)F₀−2F₁−(m−1)C gives 15m⁵ + (138m−1023)m³ + (6999m−14193)m + 8064. The terms beyond 15m⁵ are positive throughout the stated range. With denominator (m−1)Z smaller than 93m⁵, the stretch exceeds 1+15/93 = 36/31."))),
                DescribeRole.Theorem))));

    private static Formula V(string name) => F.Id(name);
    private static Formula Call(string name, params Formula[] args) =>
        new Formula.Apply(V(name), [.. args]);
    private static Formula And(Formula left, Formula right) => Seq(left, Sp, Land, Sp, right);
    private static Formula Parens(Formula value) => Seq(Open, value, Close);

    private static Formula Moments() =>
        And(Seq(Call("E", V("f")), Sp, Eq, Sp, Call("Fzero", V("m"))),
            Seq(Call("E", Seq(V("X"), Sp, V("f"))), Sp, Eq, Sp, Call("Fone", V("m"))));

    private static Formula StretchBound()
    {
        Formula z = Call("Z", V("m"));
        Formula upper = Seq(D(9, 3), Sp, new Formula.Power(V("m"), D(4)));
        Formula bound = Seq(new Formula.Fraction(D(3, 6), D(3, 1)), Sp, Lt, Sp,
            new Formula.Apply(LambdaLower, [V("m")]));
        return Seq(D(3, 2), Sp, Leq, Sp, V("m"), Sp, Rightarrow, Sp, Parens(
            And(Seq(D(0), Sp, Lt, Sp, z, Sp, Lt, Sp, upper), bound)));
    }
}
