using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Analysis.Hankel;

internal sealed class CauchyCellOscillationDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Quantum/Analysis/Hankel/CauchyCellOscillation";

    private static readonly LibraryNoteRef BookProof =
        LibraryNoteRef.Create("D5/L/LinearAlgebra/loning2026cauchycellstrictdecrease");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The signed Cauchy phase field",
        H("The signed Cauchy phase field"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("cauchy-canonical-density-integrable"),
                DeclarationHandle.Create(Owner + ".canonicalDensity_integrable"),
                H("The one-sided phase density is integrable"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(BookProof),
                Blocks(Paragraph(Text("Identify the existing causal exponential density at rate b⁻¹, " +
                        "including its zero value at the seam."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("cauchy-canonical-density-mass-one"),
                DeclarationHandle.Create(Owner + ".integral_canonicalDensity_eq_one"),
                H("The reference density has mass one"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(BookProof),
                Blocks(Paragraph(Text("Evaluate the Fourier transform of the density at zero. " +
                        "The same normalization enters the signed trace and the phase mean."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("cauchy-alias-density-summable"),
                DeclarationHandle.Create(Owner + ".aliasDensity_summable"),
                H("The sampled Cauchy weights are summable"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(BookProof),
                Blocks(Paragraph(Text("For positive period and positive scale, the positive-index tail is " +
                        "bounded by a geometric series and only finitely many negative indices " +
                        "can contribute."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("cauchy-unit-cell-projection-pairing"),
                DeclarationHandle.Create(Owner + ".unitCellProjection_pairing"),
                H("A bounded test operator pairs with a wave expectation"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(BookProof),
                Blocks(Paragraph(Text("The trace pairing with a normalized rank-one wave projection equals the " +
                        "quadratic form of the test operator on that wave."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("cauchy-unit-cell-projection-trace"),
                DeclarationHandle.Create(Owner + ".unitCellProjection_trace"),
                H("The wave projection has trace one"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(BookProof),
                Blocks(Paragraph(Text("Taking the identity as test operator reduces the trace to the squared " +
                        "norm of the plane wave."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("cauchy-map-equal-cell-oscillation"),
                DeclarationHandle.Create(Owner + ".map_equalCellOscillation"),
                H("A bounded real-linear map acts on both phase components"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(BookProof),
                Blocks(Paragraph(Text("The normalized wave projections give absolute summability of the " +
                        "alias series and Bochner integrability of the continuous component. " +
                        "A bounded real-linear map commutes with both operations. The endpoint probe, " +
                        "signed trace and self-adjointness use this identity."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("cauchy-pairing-equal-cell-oscillation-eq"),
                DeclarationHandle.Create(Owner + ".pairing_equalCellOscillation_eq"),
                H("A constant wave expectation reads the alias imbalance"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(BookProof),
                Blocks(Paragraph(Text("A constant expectation can be factored out of both the trace-class alias " +
                        "sum and the Bochner integral. The continuous density has mass one."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("cauchy-trace-equal-cell-oscillation-eq"),
                DeclarationHandle.Create(Owner + ".trace_equalCellOscillation_eq"),
                H("The trace is the alias-mass imbalance"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(BookProof),
                Blocks(Paragraph(Text("The identity has expectation one on each plane wave, leaving the alias " +
                        "mass minus one."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("cauchy-equal-cell-oscillation-self-adjoint"),
                DeclarationHandle.Create(Owner + ".equalCellOscillation_selfAdjoint"),
                H("The signed phase field is self-adjoint"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(BookProof),
                Blocks(Paragraph(Text("The adjoint is continuous on trace class and fixes each wave projection. " +
                        "It commutes with the real weighted sum and integral."))),
                DescribeRole.Theorem))));
}
