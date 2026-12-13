using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Analysis.Hankel;

internal sealed class CauchyCellEndpointProbeDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Quantum/Analysis/Hankel/CauchyCellEndpointProbe";

    private static readonly LibraryNoteRef BookProof =
        LibraryNoteRef.Create("D5/L/LinearAlgebra/loning2026cauchycellstrictdecrease");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Nonvanishing of the signed Cauchy phase field",
        H("Nonvanishing of the signed Cauchy phase field"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("cauchy-equal-cell-oscillation-ne-zero"),
                DeclarationHandle.Create(Owner + ".equalCellOscillation_ne_zero"),
                H("The signed phase field is nonzero at every phase"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(BookProof),
                Blocks(Paragraph(Text("A nonzero trace settles phases away from equal mass. At equal mass, " +
                        "normalized localized waves near the two endpoints recover the lag-one " +
                        "kernel values by dominated convergence. Their moduli differ."))),
                DescribeRole.Theorem))));
}
