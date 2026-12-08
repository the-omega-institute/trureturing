using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.HilbertOperators;

internal sealed class WeightedFiniteReturnDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A preserved subspace of dimension k constrains every opposing pair of low-index defect eigenvalues.",
        H("Finite return with ordered weights"), Blocks(
            Describe.Lean(DescribeId.Create("ordered-weight-return-bound"),
                DeclarationHandle.Create("D5/S3/HilbertOperators/WeightedFiniteReturn.weighted_return_lower_bound"),
                H("Weighted return bound"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(), Blocks(
                    Paragraph(Text("Let qin and qout be positive nondecreasing real weights on d complex coordinates, indexed from zero. Let F be a linear map preserving the sum of squared coordinate magnitudes on a subspace of dimension at least k. Suppose the qout-weighted squared magnitude of F x is at most C times the inverse-qin-weighted squared magnitude of x for every x. For any indices i and j with i + j < k, the theorem proves qin(i) qout(j) ≤ C.")),
                    Paragraph(Text("Impose zero values on the first i input coordinates and the first j coordinates of F x on the preserved subspace. This gives a linear map into i + j complex coordinates. The map cannot be injective because its domain has dimension at least k. A nonzero kernel vector has input weights at least qin(i) and output weights at least qout(j) on its surviving coordinates. Preservation of the unweighted squared magnitude and positivity of the inverse-weighted sum yield the inequality by cancellation.")),
                    Paragraph(Text("For positive input and output defect matrices, represent their spectra in independent orthonormal eigenbases. In a finite passive unitary model, the normalized second-step return map is a contraction that preserves magnitude on a subspace of dimension at least k = max(0, 2d - r), where r is the record-sector dimension. The squared operator norm of the unnormalized return then supplies C. When the spectra coincide, the theorem yields the lower bound given by the largest product q(i) q(k - 1 - i), with k positive. This application requires the calibrated first-step contraction, a fixed unitary and preserved excitation number. The formal theorem addresses the weighted inequality and the preserved-subspace hypothesis. The normalized return construction and its attaining examples are investigated in the independent finite-radiation recurrence experiment."))),
                DescribeRole.Theorem))));
}
