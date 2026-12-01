using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Measurement.UniformCertification;

internal sealed class ProtocolDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Measurement/UniformCertification/Protocol";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/ProcessReconstruction/maowangguli2026uniformcertification");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A finite policy chooses a common unitary using the preceding labelled outcomes. Each transcript probability is a product of the actual Born probabilities. Randomized acceptance integrates deterministic acceptance over a probability law on policies.",
        H("Adaptive finite-copy certification"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("mao-uniform-protocol-density"),
                DeclarationHandle.Create(Module + ".Density"),
                H("Density"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("A finite complex square matrix on the n-bit labels is a density exactly when it is positive semidefinite and its complex trace is one."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("mao-uniform-protocol-pure"),
                DeclarationHandle.Create(Module + ".Pure"),
                H("Pure"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("A matrix is pure exactly when it is the outer product of some complex amplitude of total squared mass one."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("mao-uniform-protocol-pure-density"),
                DeclarationHandle.Create(Module + ".pure_density"),
                H("Pure density"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For every n, every pure matrix is a density matrix."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("mao-uniform-protocol-born-nonneg"),
                DeclarationHandle.Create(Module + ".born_nonneg"),
                H("Born nonneg"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For every n, single-qubit matrix U, density rho and labelled outcome, the Born coordinate is nonnegative."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("mao-uniform-protocol-born-sum"),
                DeclarationHandle.Create(Module + ".born_sum"),
                H("Born sum"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For every n, unitary U and density rho, the sum of all labelled Born coordinates is one."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("mao-uniform-protocol-transcript"),
                DeclarationHandle.Create(Module + ".transcript"),
                H("Transcript"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("A deterministic policy at each of T rounds selects any two-by-two unitary from the prior labelled outcomes. Its transcript law is the product of the corresponding Born coordinates."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("mao-uniform-protocol-acceptance"),
                DeclarationHandle.Create(Module + ".acceptance"),
                H("Acceptance"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For every policy and matrix the acceptance is the sum over all accepting labelled transcripts of their transcript probabilities."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("mao-uniform-protocol-randomizedacceptance"),
                DeclarationHandle.Create(Module + ".randomizedAcceptance"),
                H("Randomizedacceptance"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For every randomized policy and input matrix the acceptance is the integral of the deterministic acceptance over the policy probability measure."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("mao-uniform-protocol-adaptive-transcript"),
                DeclarationHandle.Create(Module + ".adaptive_transcript"),
                H("Adaptive transcript"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For every size n, copy count T, deterministic adaptive policy and pair of matrices, if every unitary and labelled outcome have equal Born probabilities, every complete labelled transcript has equal probability."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("mao-uniform-protocol-adaptive-acceptance"),
                DeclarationHandle.Create(Module + ".adaptive_acceptance"),
                H("Adaptive acceptance"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For every randomized policy, if two matrices have equal Born coordinates for all unitaries and labels, the randomized acceptance probabilities coincide."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("mao-uniform-protocol-deterministic-acceptance"),
                DeclarationHandle.Create(Module + ".deterministic_acceptance"),
                H("Deterministic acceptance"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For every deterministic policy and matrix, its Dirac randomization has the same acceptance."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("mao-uniform-protocol-certifies"),
                DeclarationHandle.Create(Module + ".Certifies"),
                H("Certifies"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For each target v, epsilon and state predicate, certification means existence of a finite copy count and randomized policy with acceptance at least 2/3 for all promised densities of fidelity strictly above 1-epsilon and at most 1/3 for all promised densities of fidelity strictly below 1-8 n sqrt(epsilon)."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("mao-uniform-protocol-claim"),
                DeclarationHandle.Create(Module + ".claim"),
                H("Claim"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The source states “If a state can be uniformly certified under the condition that the state is pure, the condition can be removed.” For every positive register size, normalized complex target, and positive epsilon below the numerical bound, finite-copy certification under the purity promise would imply finite-copy certification for all density matrices, using the same two fidelity thresholds and probability 2/3."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("mao-uniform-protocol-no-unpromised"),
                DeclarationHandle.Create(Module + ".no_unpromised"),
                H("No unpromised"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For every normalized target, valid density and positive epsilon, if the density has fidelity strictly below the linked soundness threshold and equal Born data at every uniform setting, there cannot be a certifier for all density matrices."))),
                DescribeRole.Theorem)),
        []));
}
