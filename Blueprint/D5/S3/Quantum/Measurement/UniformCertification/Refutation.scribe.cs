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
        "Choose a positive uniform gap and a padded size N large enough that epsilon = 1/(6400 N²) gives a high-fidelity neighborhood inside a quarter of the gap. The low-fidelity threshold is 9/10. Finite sampling of the two first-six marginals and the ancilla-zero event gives completeness and soundness. The positive mixed state with fidelity 19798/22201 has the same full uniform laws, hence every adaptive randomized protocol assigns it the same acceptance probability as the target.",
        H("Mao–Wang–Gu–Li Conjecture 2"),
        Blocks(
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
