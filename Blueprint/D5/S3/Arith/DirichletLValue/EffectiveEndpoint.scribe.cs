using static StrataLint.Scribe.DefinitionDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.DirichletLValue;

internal sealed class EffectiveEndpointDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "An effective endpoint for nonprincipal Dirichlet L-functions",
        H("The conductor and the omitted Euler factors"),
        Blocks(
            Paragraph(Text("Let q be a positive natural number and χ a nonprincipal "
                + "complex Dirichlet character modulo q. Write f for its conductor and ψ "
                + "for its actual primitive inducing character. The extra primes are the "
                + "distinct prime divisors of q that do not divide f. Put C equal to their "
                + "sum of log(p)/(p−1). Repeated prime powers do not add terms to C.")),
            Describe.Lean(DescribeId.Create("nonprincipal-effective-lvalue"),
                DeclarationHandle.Create(
                    "D5/S3/Arith/DirichletLValue/EffectiveEndpoint.nonprincipal_effective_lvalue"),
                H("A positive effective bound at one"),
                StatementSource.FromAuthor(Claim()), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Every such χ satisfies "
                        + "exp(−1)/(log(f)+C+5) ≤ ‖L(1,χ)‖. The conclusion includes "
                        + "primitive and imprimitive, real and nonreal characters. "
                        + "Nonprincipality is the only restriction on χ.")),
                    Paragraph(Text("For its primitive nonprincipal parent ψ and real t≥1, set "
                        + "G(t)=log‖completion(ψ,t)‖ and D(t)=G′(t). The complete "
                        + "multiplicity-weighted resolvent from DirichletTrivialZeros, "
                        + "together with LFunction_eq_zero_re from D5/S3/Zeros/GRH, gives "
                        + "D(t)=Σρ mρ(t−1/2)/((t−1/2)²+(Im ρ)²). This uses ordinary "
                        + "Dirichlet GRH for ψ. It does not require Dedekind or Kummer GRH, "
                        + "a real character, paired ordinates or simple zeros.")),
                    Paragraph(Text("For 1≤σ≤5/4 and 7/6≤t≤19/6, put "
                        + "u=σ−1/2, b=t−1/2 and x=(Im ρ)². The kernel comparison "
                        + "u/(u²+x)≤2b²/(b²+x) follows because its cleared difference is "
                        + "ub²(2u−1)+(2b²−u)x≥0. Summation gives D(σ)≤(2t−1)D(t). "
                        + "The function G(t)−D(σ)log(2t−1)/2 is increasing, so "
                        + "D(σ)log(2)≤G(19/6)−G(7/6). Since log(2)≥2/3, "
                        + "D(σ)≤3(G(19/6)−G(7/6))/2.")),
                    Paragraph(Text("In the completion secant, the two Gamma arguments "
                        + "differ by one. The recurrence therefore gives the exact Gamma "
                        + "increment log((7+6a)/12), where a is the parity of ψ. The "
                        + "Euler-series majorants give ‖L(19/6,ψ)‖≤19/13 and "
                        + "‖1/L(7/6,ψ)‖≤7. Combining the resulting log(133/13)<12/5 "
                        + "with the short Gamma increment bounds yields "
                        + "log‖L(1+δ,ψ)‖−log‖L(1,ψ)‖≤δ(log(f)+4), "
                        + "for 0<δ≤1/4. The negative log(π) normalization is retained "
                        + "when checking both parity constants.")),
                    Paragraph(Text("The exact primitive-parent factorization adds at "
                        + "most δC to this logarithmic increment. The inverse Möbius "
                        + "series is anchored to the original character χ, giving "
                        + "‖L(1+δ,χ)‖≥δ/(1+δ). Choose δ=1/(log(f)+C+4). "
                        + "The increment is at most one and δ/(1+δ)=1/(log(f)+C+5), "
                        + "which proves the stated endpoint.")),
                    Paragraph(Text("This is an explicit endpoint estimate. It does not "
                        + "assert a lower bound with a log-log conductor denominator, "
                        + "nor a uniform improvement over all other effective bounds. "
                        + "The proof uses the classical completion, Gamma recurrence "
                        + "and inverse Dirichlet-series methods."))),
                DescribeRole.Theorem))));

    private static Formula Claim()
    {
        var q = F.Id("q");
        var chi = F.Id("chi");
        var p = F.Id("p");
        var conductor = At("conductor", chi);
        var extraPrimes = At("filter", At("primeFactors", q),
            Lambda("p", At("Naturals"), At("not", At("dvd", p, conductor))));
        var cost = At("finsetSum", extraPrimes, Lambda("p", At("Naturals"),
            At("div", At("log", At("natToReal", p)),
                At("sub", At("natToReal", p), F.D(1)))));
        var denominator = At("add", At("add",
            At("log", At("natToReal", conductor)), cost), F.D(5));
        var bound = At("div", At("realExp", At("neg", F.D(1))), denominator);
        return F.Disp(All("q", At("PositiveNaturals"),
            All("chi", At("ComplexDirichletCharacters", q),
                At("implies", At("ne", chi, F.D(1)),
                    At("le", bound, At("norm", At("LFunction", chi, F.D(1))))))));
    }

    private static Formula At(string name, params Formula[] args) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. args]);
    private static Formula Lambda(string name, Formula type, Formula body) => F.Seq(
        F.Open, F.Id("fun"), F.Sp, F.Open, F.Id(name), F.Colon, F.Sp, type, F.Close,
        F.Sp, F.Mapsto, F.Sp, body, F.Close);
    private static Formula All(string name, Formula domain, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), domain, body);
}
