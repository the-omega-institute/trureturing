using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Semigroups;

internal sealed class WuConjugateExponentEnergyDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Quantum/Semigroups/WuConjugateExponentEnergy.";
    private static readonly LibraryNoteRef Wu = LibraryNoteRef.Create("D5/L/SpinModels/wu2026sharp");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Conjugate-exponent invariance of the physical modular-jump generator trace.",
        H("Conjugate exponents for paired Gibbs jumps"),
        Blocks(
            Entry("gibbs-observable", "gibbsObservable", "Observable at fixed powered density",
                "For finite complex square matrices D and ρ, the observable at exponent s "
                + "is D^(−1/(2s)) ρ^(1/s) D^(−1/(2s)).", DescribeRole.Definition),
            Entry("powered-density", "gibbsObservable_poweredDensity", "Recovery of the powered density",
                "For positive definite D, positive semidefinite ρ and real s > 0, the s-th "
                + "power of the Gibbs sandwich of this observable by D^(1/(2s)) is ρ. "
                + "The identity holds for singular ρ.", DescribeRole.Theorem),
            Entry("observable-trace", "observableTrace", "Embedded generator trace",
                "For an observable X at exponent s, write G = D^(1/(2s)). The trace is "
                + "Re Tr((GXG)^(s−1) G L(X) G), where L is the sum of paired dissipators "
                + "with rates 2aₖ and 2bₖ for Jₖ and its adjoint.", DescribeRole.Definition),
            Entry("generator-trace", "generatorTrace", "Trace at fixed powered density",
                "Evaluate the embedded trace at D^(−1/(2s)) ρ^(1/s) D^(−1/(2s)).",
                DescribeRole.Definition),
            Entry("conjugate-trace", "generatorTrace_eq_conjugate", "Physical trace at conjugate exponents",
                "Let D be positive definite and ρ positive semidefinite. For a finite family "
                + "of jumps Jₖ, assume positive rates aₖ and bₖ and D Jₖ D⁻¹ = (aₖ/bₖ) Jₖ. "
                + "For every real s > 1 the embedded generator traces at s and s/(s−1) "
                + "agree with the same D, ρ, jumps and rates. "
                + "Both traces use the eigenframe of ρ in generatorTrace_eq_cosh. "
                + "Conjugation of s reverses the sign of 2/s−1 and leaves the cosh kernel "
                + "and the support crossings unchanged. This proves the trace equality "
                + "underlying the energy clause of the companion theory, Theorem 28.1.",
                DescribeRole.Theorem),
            Entry("generator-energy", "generatorEnergy", "Physical energy normalization",
                "The generator energy is ss′/4 times the embedded trace, with s′ = s/(s−1).",
                DescribeRole.Definition),
            Entry("conjugate-energy", "generatorEnergy_eq_conjugate", "Physical energy at conjugate exponents",
                "Under the hypotheses of the trace identity, the physical energies at "
                + "s and s′ agree because the trace and the factor ss′/4 are invariant.",
                DescribeRole.Theorem),
            Entry("unique-conjugate-observable", "existsUnique_conjugateObservable",
                "Unique positive observable at the conjugate exponent",
                "For any positive semidefinite input X and the same D, jumps, rates and s > 1 "
                + "as in the trace identity, put M = D^(1/(2s)) X D^(1/(2s)) and ρ = M^s. "
                + "There is a unique positive semidefinite observable Y at exponent s′ = s/(s−1) "
                + "with powered Gibbs density ρ and the same physical trace and normalized energy as X. "
                + "Its formula is D^(−1/(2s′)) ρ^(1/s′) D^(−1/(2s′)), the dual observable "
                + "of Theorem 28.1 since ρ^(1/s′) = M^(s−1). "
                + "Uniqueness follows by taking the positive 1/s′ power of the powered density "
                + "and undoing the Gibbs sandwich. The result applies in particular at 3 and 3/2.",
                DescribeRole.Theorem))));

    private static DocumentBlock Entry(string id, string declaration, string title, string prose,
        DescribeRole role) => Describe.Lean(
            DescribeId.Create(id), DeclarationHandle.Create(Owner + declaration), H(title),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Wu),
            Blocks(Paragraph(Text(prose))), role);
}
