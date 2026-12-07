using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Measurement.UniformCertification;

internal sealed class RefutationDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Measurement/UniformCertification/Refutation";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/ProcessReconstruction/maowangguli2026uniformcertification");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Five singlet products give a pure target and a positive semidefinite mixed competitor with equal uniform laws. Computational and Hadamard data identify the target among pure states, giving a positive gap after zero padding. Choose a padded size N large enough that epsilon = 1/(6400 N²) gives a high-fidelity neighborhood inside a quarter of the gap. The low-fidelity threshold is 9/10. Finite sampling of the two first-six marginals and the ancilla-zero event gives completeness and soundness. The positive semidefinite mixed state with fidelity 19798/22201 has the same full uniform laws, hence every adaptive randomized protocol assigns it the same acceptance probability as the target.",
        H("Mao–Wang–Gu–Li Conjecture 2"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("mao-uniform-sixqubitdata-targetcoefficients"),
                DeclarationHandle.Create(Module + ".targetCoefficients"),
                H("Targetcoefficients"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The rational coefficient vector is (3,-4,-3,-8,-5)."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("mao-uniform-sixqubitdata-mixedcoefficients"),
                DeclarationHandle.Create(Module + ".mixedCoefficients"),
                H("Mixedcoefficients"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The symmetric five-by-five matrix Q has rows (15,-9,-6,-19,-12), (-9,16,8,27,16), (-6,8,9,19,14), (-19,27,19,54,35), and (-12,16,14,35,25)."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("mao-uniform-sixqubitdata-target-norm"),
                DeclarationHandle.Create(Module + ".target_norm"),
                H("Target norm"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The trace of the unnormalized rational target outer product is 596."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("mao-uniform-sixqubitdata-matching-diagonal"),
                DeclarationHandle.Create(Module + ".matching_diagonal"),
                H("Matching diagonal"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For every labelled six-bit word, the two rational numerator matrices have the same diagonal entry."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("mao-uniform-sixqubitdata-mixed-trace"),
                DeclarationHandle.Create(Module + ".mixed_trace"),
                H("Mixed trace"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The mixed numerator has trace 596, by equality of the diagonal entries."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("mao-uniform-sixqubitdata-mixed-positive"),
                DeclarationHandle.Create(Module + ".mixed_positive"),
                H("Mixed positive"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The complex embedding of the normalized rational mixed matrix is positive semidefinite. An exact LDL transpose factorization has positive pivots 15, 53/5, 253/53, 1438/759 and 1407/1438."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("mao-uniform-sixqubitdata-gram-fidelity-numerator"),
                DeclarationHandle.Create(Module + ".gram_fidelity_numerator"),
                H("Gram fidelity numerator"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The trace of the product of the two unnormalized rational numerators is 316768."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("mao-uniform-sixqubitdata-exact-fidelity"),
                DeclarationHandle.Create(Module + ".exact_fidelity"),
                H("Exact fidelity"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The rational trace product of the two normalized matrices is 19798/22201. Subtracting this fidelity from one gives an infidelity of 2403/22201."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("mao-uniform-singletsupport-singlet-span"),
                DeclarationHandle.Create(Module + ".singlet_span"),
                H("Singlet span"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For every complex six-qubit amplitude v supported on weight three whose Walsh transform also has weight-three support, there exists a complex five-vector z with Vz=v."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("mao-uniform-singletsupport-target-support"),
                DeclarationHandle.Create(Module + ".target_support"),
                H("Target support"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For every labelled word of weight different from three the unnormalized target amplitude vanishes."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("mao-uniform-exactidentification-target"),
                DeclarationHandle.Create(Module + ".target"),
                H("Target"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The target amplitude at each bitstring is the corresponding rational numerator entry, embedded in the complex numbers and divided by sqrt(596)."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("mao-uniform-exactidentification-competitor"),
                DeclarationHandle.Create(Module + ".competitor"),
                H("Competitor"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The mixed density is the complex embedding of the normalized rational mixed matrix V Q V transpose divided by 596."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("mao-uniform-exactidentification-hadamard-unitary"),
                DeclarationHandle.Create(Module + ".hadamard_unitary"),
                H("Hadamard unitary"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The two-by-two Hadamard matrix with entries plus or minus 1/sqrt(2) is unitary."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("mao-uniform-exactidentification-two-basis-unique"),
                DeclarationHandle.Create(Module + ".two_basis_unique"),
                H("Two basis unique"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For every complex six-qubit amplitude v, equality of all labelled computational outcomes and equality of all labelled Hadamard outcomes with the target imply equality of the Hermitian outer products."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("mao-uniform-exactidentification-six-qubit-exact"),
                DeclarationHandle.Create(Module + ".six_qubit_exact"),
                H("Six qubit exact"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The target has unit squared norm, and the mixed competitor is positive semidefinite with trace one. Any complex amplitude whose two labelled laws equal the target has the same outer product. All two-by-two complex unitaries give equal laws on the target and competitor. The squared fidelity is exactly 19798/22201."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("mao-uniform-compactgap-target-mass"),
                DeclarationHandle.Create(Module + ".target_mass"),
                H("Target mass"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The sum of squared moduli of the target amplitude is one."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("mao-uniform-refutation-result"),
                DeclarationHandle.Create(Module + ".result"),
                H("Result"),
                StatementSource.FromAuthor(Disp(new Formula.Not(F.Id("claim")))),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The general implication of supplementary Conjecture 2 of arXiv:2508.09259v2 is false. The linked numerical promises of Theorem 1 are used at a fixed padded size. The graph-state-specific question and Conjecture 1 are outside this result."))),
                DescribeRole.Theorem,
                    new OpenProblemResolutionClaim(ProblemSlugRef.Create("mao-wang-gu-li-2026-uniform-purity-certification"), ResolutionKind.Refuted))),
        []));
}
