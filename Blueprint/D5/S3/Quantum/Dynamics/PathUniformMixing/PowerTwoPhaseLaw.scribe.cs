using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Dynamics.PathUniformMixing;

internal sealed class PowerTwoPhaseLawDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/Dynamics/PathUniformMixing/PowerTwoPhaseLaw.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Cyclic Fourier orthogonality realizes the stretched path difference moments with positive weights.",
        H("Finite cyclic phase laws for power-of-two paths"),
        Blocks(
            Describe.Lean(DescribeId.Create("phase-sample-angle"),
                DeclarationHandle.Create(Prefix + "sampleAngle"),
                H("Sample angle"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("For a residue x modulo m, use the angle 2π times its canonical natural representative divided by m."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("phase-ramp-coefficient"),
                DeclarationHandle.Create(Prefix + "coefficient"),
                H("Phase ramp coefficient"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("For a zero-based mode index r, the integer slope is floor(q/2) − (r+1)."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("phase-ramp-sample"),
                DeclarationHandle.Create(Prefix + "phase"),
                H("Sampled phase ramp"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Multiply the integer ramp coefficient by the cyclic sample angle."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("phase-sample-weight"),
                DeclarationHandle.Create(Prefix + "weight"),
                H("Cyclic Fourier weights"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("With m positive, assign each residue x the weight [1 − 2c times the sum of cos(2jξ) over 1 ≤ j ≤ g] divided by m, where ξ is the angle of x."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("power-two-phase-law"),
                DeclarationHandle.Create(Prefix + "power_two_phase_law"),
                H("Stretched cosine moments at cyclic samples"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Take q = 2^a with a ≥ 2, N = q−1, g = (N−1)/2 and cyclic sample size m > 2(N−1). For a stretch λ with 1 < λ < N/(N−1), the weights with c = λ/N are positive and sum to one. The middle phase is zero and reflection negates the phase, so reflected complex phases are conjugates.")),
                    Paragraph(Text("The density is Kang’s equation (S10). The bound cos ≤ 1 makes the density at least 1 − 2gλ/N > 0, with equality at the zero sample. Uniform averaging on the cyclic roots kills every nontrivial character. Multiplying by the density adds the frequencies ±2j to the mode difference. Since the resulting absolute frequencies are at most 2(N−1) < m, reduction modulo m introduces no aliases. The zero gap has moment one, a nonzero even gap has moment −λ/N, and an odd gap has moment zero. [Kang, Arithmetic of Bohr Frequencies Governs Uniform Mixing, arXiv:2609.14463v1](https://arxiv.org/html/2609.14463v1#Thmtheorem22)")),
                    Paragraph(Text("Kang’s ramp gives phase differences with slope s−r. The identities for phase sums and differences give the cosine and sine product moments in S23. The difference readout here is their sum, by the cosine subtraction identity. In S24, Kang mixes the stretched moments with Haar means, uses density and relative interior to attain the target on the time orbit, and bounds the finite support by Carathéodory’s theorem. [Kang, Proposition S23](https://arxiv.org/html/2609.14463v1#Thmtheorem23) · [Kang, Theorem S24](https://arxiv.org/html/2609.14463v1#Thmtheorem24)"))),
                DescribeRole.Theorem))));
}
