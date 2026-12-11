using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Analysis.NullConeGravity;

internal sealed class PulseStieltjesDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The conformal pulse potential gives an explicit positive Stieltjes response and exact interval moments.",
        H("Conformal pulse Stieltjes integrals"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("pulse-stieltjes"),
                DeclarationHandle.Create("D5/S3/Quantum/Analysis/NullConeGravity/PulseStieltjes.pulse_stieltjes"),
                H("Strict post-pulse positivity and moment relations"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Let u be a real twice continuously differentiable function on an interval [a,b] with 0<a<b. Supply derivatives u' and u'' and assume u and u' vanish at both endpoints. Write V=u''+2u'/s. For eta>b and integer m≥1, integrating V(s)(eta−s)^(−m) gives the integral of u(s) against the exact adjoint kernel. With t=(eta−s)/s, the kernel is (eta−s)^(−m−2) times m(m+1)−2mt+2t².")),
                    Paragraph(Text("The proof differentiates u'K−uK'+2uK/s and integrates, using its zero endpoint values. The Stieltjes kernel bracket is 2(t−m/2)²+m(m+2)/2, so the integral is strictly positive for a nonnegative pulse that is positive at some point. The same integration against s^n gives the exact moment (n−1)(n−2) times the integral of u(s)s^(n−2) for all integer n. In particular the first and second moments of V vanish.")),
                    Paragraph(Text("The conformal pulse experiment uses these identities for the sign and leading-order moment of the retarded stress. The mode calculation supplies the Stieltjes representation and the physical prefactors. [Conformal pulse experiment](https://github.com/the-omega-institute/trureturing-experiments/issues/3060)"))),
                DescribeRole.Theorem)
        ), []));
}
