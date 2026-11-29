using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Partitions;

internal sealed class KPlancherelComplementDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Partitions/KPlancherelComplement";
    private static AssessedProvenance Provenance =>
        AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/AlgebraicCombinatorics/linussonozdemir2025kplancherel"));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "For every positive k, H is the factorial-normalized squarefree coefficient of the source raising polynomial. The real transition is the sum of the raw growth ratios in each reduced target fibre. The probability with mass H(λ)H(λᶜᵒᵐᵖ) divided by the total such mass is stationary and unique, and its value is invariant under complementation. For k≥2 this gives Linusson and Özdemir’s Conjecture 1. The positive-k statement also includes the singleton at k=1.", H("KPlancherelComplement"), Blocks(
            Paragraph(Text("For every positive k, H is the factorial-normalized squarefree coefficient of the source raising polynomial. The real transition is the sum of the raw growth ratios in each reduced target fibre. The probability with mass H(λ)H(λᶜᵒᵐᵖ) divided by the total such mass is stationary and unique, and its value is invariant under complementation. For k≥2 this gives Linusson and Özdemir’s Conjecture 1. The positive-k statement also includes the singleton at k=1.")),
            Describe.Lean(DescribeId.Create("kplancherelcomplement-real-stationary-law"),
                DeclarationHandle.Create(Module + ".real_stationary_law"), H("real_stationary_law"),
                StatementSource.WithoutFormula(), Provenance, Blocks(Paragraph(Text("Writing P for the real cast of sourceTransition and H for the real cast of sourceCoefficient on lifted reduced shapes, put w(λ)=H(λ)H(complement λ) and π(λ)=w(λ)/Σμ w(μ). For every k>0, π is a stationary probability for P, every stationary probability ν equals π, and π(complement λ)=π(λ) for all λ."))), DescribeRole.Theorem,
                new OpenProblemResolutionClaim(ProblemSlugRef.Create("linusson-ozdemir-2025-complement-symmetry"), ResolutionKind.Proved))), []));
}
