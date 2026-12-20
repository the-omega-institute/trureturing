using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Recovery.ProjectiveTwist;

internal sealed class PhysicalLatitudeCompleteDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Original two-spinor rank obstruction on the narrow latitude shoulder.",
        H("Original two-spinor rank obstruction on the narrow latitude shoulder"),
        Blocks(
            Describe.Lean(DescribeId.Create("dual-readout"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeComplete.actual_dual_readout"),
                H("Exact measured dual slack"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For a unit-diagonal companion with nonnegative first Fourier readout and positive scalar scale, the scaled excess above the existing quotient threshold equals the weighted nonpreferred diagonal readouts of the calibrated matrix plus a nonnegative companion debt. All readouts are taken on the original matrices."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("original-transform-error"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeComplete.original_transform_error"),
                H("Fourier transform of the actual entrywise residual"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For arbitrary t and nonzero scalar scale, the three-mode reference calibrated at the quotient threshold is supported in mode 1. The two-sided Fourier transform of the Schur-weighted original-companion error is the actual transformed calibrated Gram with the reference mode and threshold correction subtracted on their respective diagonals."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("actual-three-mode-gap"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeComplete.actual_three_mode_frobenius"),
                H("Every actual two-row Gram has a three-mode Frobenius gap"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("When the three reference eigenvalues are at least m>0, the squared Frobenius distance from that reference to the Gram of any two complex rows is at least m². A vector in the kernel of the two rows is constructed in the three retained Fourier modes, and the frozen quadratic Frobenius inequality bounds its measured error."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("original-residual-exclusion"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeComplete.original_residual_excludes_strip"),
                H("Exact residual bounds rule out subquarter thresholds"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("On [419/2000,3/14], the stated dual identity with nonnegative companion debt, diagonal positivity, pairwise PSD bounds, trace and actual Fourier residual relation control the squared Frobenius distance from the entrywise Schur relation for the original-companion error. The lemma assumes the squared distance has lower bound (12/25)², contradicting the resulting upper bound whenever t≤1/4."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("physical-two-spinor-strip"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeComplete.physical_two_spinor_excludes_strip"),
                H("Strict exclusion of every physical normalized two-spinor companion on the narrow shoulder"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For b in [419/2000,3/14], assume the two complex rows give a unit-diagonal companion and the actual calibrated Gram has nonnegative quadratic form on every complex vector. Then t>1/4. The dual identity, Schur correction, PSD bounds and rank obstruction are all obtained from these same rows and matrices."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("extended-lower-strip"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeComplete.physical_two_spinor_excludes_extended_strip"),
                H("The actual lower shoulder reaches one quarter"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For an actual feasible companion with b in [419/2000,1/4], the narrow rank obstruction and the existing physical Fourier threshold together imply t>1/4."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("full-reflected-strip"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeComplete.physical_reflected_extended_strip"),
                H("Strict subquarter exclusion across the full reflected latitude band"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The same actual normalized two-spinor feasibility predicate implies t>1/4 throughout b in [419/2000,1581/2000]. The certified lower shoulder, central antipodal bound, and exact physical reflection form one proof on the original Gram model."))), DescribeRole.Theorem))));
}
