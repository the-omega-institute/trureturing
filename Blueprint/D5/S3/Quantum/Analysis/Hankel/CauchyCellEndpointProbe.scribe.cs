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
                DescribeId.Create("cauchy-phase-density-measurable"),
                DeclarationHandle.Create(Owner + ".density_measurable"),
                H("The one-sided Cauchy density is measurable"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(BookProof),
                Blocks(Paragraph(Text("Each branch of the density is measurable. " +
                        "The endpoint probe and the phase integral both use this fact."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("cauchy-phase-density-nonnegative"),
                DeclarationHandle.Create(Owner + ".density_nonneg"),
                H("The one-sided Cauchy density is nonnegative for positive widths"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(BookProof),
                Blocks(Paragraph(Text("The density is zero at nonpositive frequencies. " +
                        "At positive frequencies it is the quotient of two positive quantities."))),
                DescribeRole.Theorem),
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
